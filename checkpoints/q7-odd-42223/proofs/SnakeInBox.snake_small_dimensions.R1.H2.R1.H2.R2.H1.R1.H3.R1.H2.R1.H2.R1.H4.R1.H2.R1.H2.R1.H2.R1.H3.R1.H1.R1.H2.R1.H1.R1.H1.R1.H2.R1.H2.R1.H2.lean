import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert013446
namespace Q7.Orbit013446
open Cert013446
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2134030 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 98531217785703672605851654) (lf 140203773386943) (lf 13893058618)) (node (lf 47830836387863) (lf 12544200349672429617172) (lf 3391789) (lf 131955757547606)) (node (lf 55528894341157) (lf 139103322218709) (lf 3514795) (lf 55528894341157)) (node (lf 12617998490) (lf 62129722712165) (lf 10469310492) (lf 12617998490))) (node (node (lf 40134926082057) (lf 12175328519692063703106) (lf 3187075) (lf 819264)) (node (lf 32437539397651) (lf 118761685827734) (lf 3375425) (lf 139654083887216)) (node (lf 1417261) (lf 105785658228184424664121374) (lf 3211631) (lf 1417261)) (node (lf 33538661785629) (lf 62129856929895) (lf 11543085096) (lf 33538661785629))) (node (node (lf 1695889) (lf 1695823) (lf 3244303) (lf 116561655005256)) (node (lf 121508719730843) (lf 123709622493385) (lf 3408201) (lf 121508719730843)) (node (lf 1450033) (lf 1013431976714764496) (lf 3244417) (lf 1450033)) (node (lf 11732696719070832476190) (lf 1085497268139327664) (lf 11543150636) (lf 11732696719070832476190))) (node (node (lf 82814444134824463330082835) (lf 132505178579145) (lf 3195163) (lf 16107044943)) (node (lf 35736342749209) (lf 68725718605909) (lf 3490133) (lf 35736342749209)) (node (lf 3959857203) (lf 57731273498697) (lf 11543085080) (lf 3959857203)) (node (lf 680003) (lf 8255135803) (lf 548916) (lf 680003)))) (node (node (node (lf 4630618117) (lf 1646665) (lf 8523849841) (lf 12483067962)) (node (lf 18143619768341) (lf 120960776315028) (lf 3309873) (lf 15033221216)) (node (lf 22542605918217) (lf 139103322218653) (lf 3457381) (lf 22542605918217)) (node (lf 35738222026797) (lf 62129722662989) (lf 10469507100) (lf 35738222026797))) (node (node (lf 24740957921293) (lf 1679437) (lf 3285391) (lf 17046683712)) (node (lf 50029859659795) (lf 48934106603545) (lf 3522881) (lf 50029859659795)) (node (lf 129754989961356) (lf 140202833862815) (lf 3457393) (lf 129754989961356)) (node (lf 139100906021037) (lf 140203907735727) (lf 548904) (lf 139100906021037))) (node (node (lf 1187857) (lf 909391) (lf 3358995) (lf 13422608456)) (node (lf 4228128799) (lf 1008925627905638600) (lf 3539273) (lf 4228128799)) (node (lf 35737416605737) (lf 1013430876934635680) (lf 524295) (lf 35737416605737)) (node (lf 140200551866543) (lf 1007699) (lf 11543371820) (lf 140200551866543))) (node (node (lf 15944596496389) (lf 132505178546321) (lf 3490077) (lf 17046683727)) (node (lf 35736342700049) (lf 53332555767837) (lf 3473751) (lf 35736342700049)) (node (lf 1387141674136125460) (lf 57731273269289) (lf 548888) (lf 1387141674136125460)) (node (lf 55531042054213) (lf 14020088513050138345532) (lf 14227767348) (lf 55531042054213)))) (node (node (node (lf 319495) (lf 99135754527527676485877768) (lf 8523751489) (lf 139650460008506)) (node (lf 10330320810210796666888) (lf 103367511432038939215151174) (lf 3473717) (lf 835684)) (node (lf 10920940892388331929636) (lf 139103053652125) (lf 3408231) (lf 10920940892388331929636)) (node (lf 33539064504349) (lf 59930162339885) (lf 116558702215196) (lf 33539064504349))) (node (node (lf 9887797121270329483268) (lf 7315497029) (lf 3482023) (lf 14362001475)) (node (lf 102815008792731) (lf 53332287332377) (lf 3227973) (lf 102815008792731)) (node (lf 3154468903) (lf 8265145767599913156766) (lf 3449251) (lf 3154468903)) (node (lf 1564735) (lf 111225344864161882050265136) (lf 14227767336) (lf 1564735))) (node (node (lf 5436088337) (lf 1958095) (lf 3227927) (lf 14227767375)) (node (lf 6375596055) (lf 104576584825608357357961242) (lf 3260747) (lf 6375596055)) (node (lf 62126769446953) (lf 1603338648727093284) (lf 14362001415) (lf 62126769446953)) (node (lf 4362592317) (lf 8523800679) (lf 123156845821996) (lf 4362592317))) (node (node (lf 46730922074117) (lf 5704933395) (lf 3309863) (lf 14227898452)) (node (lf 123705863938193) (lf 105181121531399715726917660) (lf 3359067) (lf 123705863938193)) (node (lf 1564823) (lf 62129453998121) (lf 14227767320) (lf 1564823)) (node (lf 97926090784102505085681668) (lf 139104060407996) (lf 835636) (lf 97926090784102505085681668)))) (node (node (node (lf 40133852209157) (lf 7969930299079227113608) (lf 8389402689) (lf 1695808)) (node (lf 10330573015638421438472) (lf 122610110881943) (lf 3211583) (lf 16107044966)) (node (lf 32438747504683) (lf 53332690034775) (lf 3506539) (lf 32438747504683)) (node (lf 68723839311925) (lf 132507057627309) (lf 10469818396) (lf 68723839311925))) (node (node (lf 112711552966797) (lf 14832738501) (lf 3178765) (lf 16912449603)) (node (lf 85835946946058649289785356) (lf 123709622509781) (lf 3211591) (lf 85835946946058649289785356)) (node (lf 7449468967) (lf 6510321697) (lf 3441021) (lf 7449468967)) (node (lf 69823350956079) (lf 1085498367919587536) (lf 835624) (lf 69823350956079))) (node (node (lf 14027202705) (lf 53331750363153) (lf 3424537) (lf 15033172047)) (node (lf 14966579355) (lf 122060556427418) (lf 3260753) (lf 14966579355)) (node (lf 91882494649641645491191824) (lf 13208364209916567142438) (lf 16912449543) (lf 91882494649641645491191824)) (node (lf 4362477601) (lf 1900760) (lf 138550008840236) (lf 4362477601))) (node (node (lf 1736853) (lf 1744981) (lf 3457321) (lf 139652204838996)) (node (lf 29139809902597) (lf 139103053766869) (lf 3318163) (lf 29139809902597)) (node (lf 94905178124558541550665754) (lf 7315742763) (lf 835608) (lf 94905178124558541550665754)) (node (lf 14228750533) (lf 8523735103) (lf 12482773050) (lf 14228750533))))) (node (node (node (node (lf 872488965) (lf 117661570236615) (lf 17114710238) (lf 116560715481146)) (node (lf 10256777031044682629126) (lf 121510330671253) (lf 3440941) (lf 138552827412566)) (node (lf 55528894275589) (lf 123709890928797) (lf 3375461) (lf 55528894275589)) (node (lf 12752216218) (lf 68726792478821) (lf 94568469331996) (lf 12752216218))) (node (node (lf 79791760605864921497911300) (lf 1794253) (lf 3195139) (lf 835648)) (node (lf 50029725442067) (lf 1777753) (lf 3408193) (lf 139654889193596)) (node (lf 90673421238059478307651620) (lf 123710025195735) (lf 3244399) (lf 90673421238059478307651620)) (node (lf 68723570810925) (lf 62129856929839) (lf 426024) (lf 68723570810925))) (node (node (lf 1433759) (lf 663631) (lf 3260687) (lf 117661166649416)) (node (lf 103914654638229) (lf 15101272277) (lf 3424585) (lf 103914654638229)) (node (lf 35737416622125) (lf 1013431976714764448) (lf 327687) (lf 35737416622125)) (node (lf 12819325103) (lf 1007735) (lf 102266124582956) (lf 12819325103))) (node (node (lf 1220629) (lf 132506252353741) (lf 3244315) (lf 16107823216)) (node (lf 35736342732825) (lf 51133398294557) (lf 3539285) (lf 35736342732825)) (node (lf 3557187603) (lf 57731273498665) (lf 426008) (lf 3557187603)) (node (lf 1613893) (lf 2072701) (lf 13422362676) (lf 1613893)))) (node (node (node (lf 4630814725) (lf 40136939708425) (lf 8523849825) (lf 12483084346)) (node (lf 13745439023113) (lf 118761551593620) (lf 3375413) (lf 131956428636256)) (node (lf 26940786647049) (lf 139103053717709) (lf 3506533) (lf 26940786647049)) (node (lf 35738222026781) (lf 62129722662957) (lf 109961632350236) (lf 35738222026781))) (node (node (lf 24740957888517) (lf 5436448837) (lf 3326211) (lf 13422362691)) (node (lf 50031738740763) (lf 53332287348761) (lf 3547567) (lf 50031738740763)) (node (lf 3288719403) (lf 140202699612375) (lf 3482023) (lf 3288719403)) (node (lf 139100906021021) (lf 131957436039342) (lf 13422362664) (lf 139100906021021))) (node (node (lf 1140957193) (lf 1712335) (lf 3490067) (lf 131954818023496)) (node (lf 2080595991) (lf 6376104027) (lf 3162443) (lf 2080595991)) (node (lf 26941055115281) (lf 1603340847951945796) (lf 13422362631) (lf 26941055115281)) (node (lf 140200551866527) (lf 1007667) (lf 13892943916) (lf 140200551866527))) (node (node (lf 29139004497941) (lf 132506252353681) (lf 3522845) (lf 17047347326)) (node (lf 53328528744465) (lf 68725987057741) (lf 3490135) (lf 53328528744465)) (node (lf 1387137825643986964) (lf 62129454227529) (lf 13422362648) (lf 1387137825643986964)) (node (lf 55530236715013) (lf 16980476124) (lf 14362001460) (lf 55530236715013)))) (node (node (node (lf 581639) (lf 99135754527527676485861384) (lf 8523620417) (lf 548928)) (node (lf 10330573015638421454868) (lf 103367511432038939215151126) (lf 3506485) (lf 16107044964)) (node (lf 10920940888539839889416) (lf 8265136760400524181660) (lf 3457383) (lf 10920940888539839889416)) (node (lf 68723570860085) (lf 110016824881924623630434348) (lf 117658213859356) (lf 68723570860085))) (node (node (lf 95118293082253) (lf 5167947789) (lf 3514795) (lf 15033172035)) (node (lf 120409073885339) (lf 48933972287513) (lf 3293509) (lf 120409073885339)) (node (lf 4228243499) (lf 9371954918371161129118) (lf 3187075) (lf 4228243499)) (node (lf 35738356244527) (lf 132507192107241) (lf 14362001448) (lf 35738356244527))) (node (node (lf 10805715081) (lf 1712209) (lf 3277079) (lf 14228774996)) (node (lf 6375858207) (lf 14967087323) (lf 3293515) (lf 6375858207)) (node (lf 62125695639569) (lf 13134568226422339960868) (lf 15033171975) (lf 62125695639569)) (node (lf 4362592305) (lf 8523800663) (lf 11543543852) (lf 4362592305))) (node (node (lf 46732801155093) (lf 6107619411) (lf 3375401) (lf 14227914836)) (node (lf 88521290514576) (lf 123709890978005) (lf 3277149) (lf 88521290514576)) (node (lf 1556630) (lf 16175145161) (lf 14362001432) (lf 1556630)) (node (lf 97926681079912863791333380) (lf 139104060407996) (lf 16107044916) (lf 97926681079912863791333380)))) (node (node (node (lf 22541666230281) (lf 8560226109437932765320) (lf 7584096321) (lf 14227767360)) (node (lf 1269787) (lf 122060287959238) (lf 3244351) (lf 16912449638)) (node (lf 58827831877675) (lf 53332690001951) (lf 3309933) (lf 58827831877675)) (node (lf 35738221912093) (lf 139104127393965) (lf 131951865233436) (lf 35738221912093))) (node (node (lf 385041) (lf 15906480325) (lf 3195149) (lf 17046683715)) (node (lf 85837127663781805736280084) (lf 14564384981) (lf 3227975) (lf 85837127663781805736280084)) (node (lf 7449600047) (lf 106389051217826615441096736) (lf 3473789) (lf 7449600047)) (node (lf 69823350956063) (lf 1085498367919587504) (lf 16107044904) (lf 69823350956063))) (node (node (lf 7674638256168252833928) (lf 101553901283135817486237712) (lf 3473689) (lf 819279)) (node (lf 14966841503) (lf 1810525) (lf 3375445) (lf 14966841503)) (node (lf 132503030849709) (lf 13208400238713586106406) (lf 17046683655) (lf 132503030849709)) (node (lf 11806208975238779502624) (lf 8389615675) (lf 139649520484396) (lf 11806208975238779502624))) (node (node (lf 1237015) (lf 51133264076869) (lf 3506473) (lf 123159664394326)) (node (lf 55528894308389) (lf 121510733455517) (lf 3342687) (lf 55528894308389)) (node (lf 94905178124558541550600218) (lf 7449960491) (lf 16107044888) (lf 94905178124558541550600218)) (node (lf 1630279) (lf 8523604031) (lf 12482797626) (lf 1630279))))) (node (node (node (node (lf 2483101701) (lf 13826064583) (lf 17114710206) (lf 117660227125306)) (node (lf 14429708439) (lf 120960776315076) (lf 3457325) (lf 139652339056726)) (node (lf 56628003282983) (lf 139103322218701) (lf 3391845) (lf 56628003282983)) (node (lf 1548349) (lf 59930565189677) (lf 10469408796) (lf 1548349))) (node (node (lf 1179785) (lf 1794255) (lf 3227907) (lf 16107044928)) (node (lf 50031738724379) (lf 53332287348821) (lf 3440961) (lf 50031738724379)) (node (lf 90673421238059478307602444) (lf 140202833862875) (lf 3285391) (lf 90673421238059478307602444)) (node (lf 68723570810909) (lf 61030076833839) (lf 12482723880) (lf 68723570810909))) (node (node (lf 1695919) (lf 647239) (lf 3293455) (lf 123158724870216)) (node (lf 8117414155484147122316) (lf 14564368585) (lf 3457353) (lf 8117414155484147122316)) (node (lf 35737416622121) (lf 1013431976714698912) (lf 425991) (lf 35737416622121)) (node (lf 12819325087) (lf 974931) (lf 11543248940) (lf 12819325087))) (node (node (lf 29138736029715) (lf 132505178579089) (lf 3277083) (lf 16912449615)) (node (lf 53328528777241) (lf 53332555767885) (lf 3359063) (lf 53328528777241)) (node (lf 11363464594523139899412) (lf 62129454243913) (lf 12482723864) (lf 11363464594523139899412)) (node (lf 46734412161093) (lf 8389501021) (lf 647220) (lf 46734412161093)))) (node (node (node (lf 73735) (lf 57729259970569) (lf 8523849793) (lf 131953878499386)) (node (lf 18143619768329) (lf 990910679573102740) (lf 3391797) (lf 138553498501216)) (node (lf 57727649128457) (lf 121510330736797) (lf 3539301) (lf 57727649128457)) (node (lf 68723839311931) (lf 68726792429645) (lf 10469629980) (lf 68723839311931))) (node (node (lf 42334217805837) (lf 7315529805) (lf 3350935) (lf 1695811)) (node (lf 10404368998033204142098) (lf 48934106505241) (lf 3178821) (lf 10404368998033204142098)) (node (lf 3288719399) (lf 140202699612319) (lf 3359091) (lf 3288719399)) (node (lf 139100905906333) (lf 1974385) (lf 647208) (lf 139100905906333))) (node (node (lf 3288473609) (lf 1695943) (lf 3162391) (lf 138551887888456)) (node (lf 4228112411) (lf 6241869851) (lf 3195211) (lf 4228112411)) (node (lf 62126769446957) (lf 1603340847951945764) (lf 1695751) (lf 62126769446957)) (node (lf 17114325167) (lf 679987) (lf 116559775957036) (lf 17114325167))) (node (node (lf 46731190542357) (lf 5839167571) (lf 3440927) (lf 117661971955796)) (node (lf 53330676293657) (lf 51132995575837) (lf 3539287) (lf 53330676293657)) (node (lf 11363464594523139899412) (lf 62129454227497) (lf 647192) (lf 11363464594523139899412)) (node (lf 55531042086981) (lf 16980476092) (lf 15033172020) (lf 55531042086981)))) (node (node (node (lf 1122313) (lf 128107132035271) (lf 8389533793) (lf 13422362688)) (node (lf 10330573011789929414664) (lf 103367511405016791359471638) (lf 3522869) (lf 16912449636)) (node (lf 10920940892388331929608) (lf 9298167940976811278492) (lf 3506535) (lf 10920940892388331929608)) (node (lf 35738221977645) (lf 139104396091597) (lf 123155772080156) (lf 35738221977645))) (node (node (lf 112710479126669) (lf 14832771277) (lf 3547567) (lf 835651)) (node (lf 119857371906203) (lf 53332287234073) (lf 3342661) (lf 119857371906203)) (node (lf 7449468971) (lf 1843297) (lf 3219847) (lf 7449468971)) (node (lf 35738356244511) (lf 132507192107217) (lf 15033172008) (lf 35738356244511))) (node (node (lf 11879456905) (lf 53331750395977) (lf 3375385) (lf 14362001487)) (node (lf 86441664369572614550798358) (lf 14832853147) (lf 3342667) (lf 86441664369572614550798358)) (node (lf 62126769446929) (lf 13208400242012188368966) (lf 819207) (lf 62126769446929)) (node (lf 4362592289) (lf 7986798679) (lf 11543560236) (lf 4362592289))) (node (node (lf 46732801187861) (lf 5839151123) (lf 3408169) (lf 131955623329876)) (node (lf 29140078370853) (lf 139103322218715) (lf 3342685) (lf 29140078370853)) (node (lf 1531963) (lf 16108036296) (lf 15033171992) (lf 1531963)) (node (lf 117111747322053) (lf 2089087) (lf 16912449588) (lf 117111747322053)))) (node (node (node (lf 40133852274697) (lf 8560262142083443769480) (lf 1729451534465237088) (lf 14362001472)) (node (lf 32437673631771) (lf 999917878962077846) (lf 3277119) (lf 17046683750)) (node (lf 1342104577880981547) (lf 69825364451415) (lf 3342701) (lf 1342104577880981547)) (node (lf 68723839311917) (lf 131957301805228) (lf 138548935098396) (lf 68723839311917))) (node (node (lf 9961593105864873607174) (lf 15906611405) (lf 3162383) (lf 13422420040)) (node (lf 85837127663781805736230924) (lf 15101272279) (lf 3342663) (lf 85837127663781805736230924)) (node (lf 12819243183) (lf 123710025212113) (lf 3359103) (lf 12819243183)) (node (lf 69823216705583) (lf 1085498367919390896) (lf 16912449576) (lf 69823216705583))) (node (node (lf 1812127763) (lf 101553901350691461298487312) (lf 3490073) (lf 1695844)) (node (lf 1318945) (lf 53332555817045) (lf 3391829) (lf 1318945)) (node (lf 132503030833297) (lf 1908841) (lf 10469212184) (lf 132503030833297)) (node (lf 565315) (lf 8523833403) (lf 12482723892) (lf 565315))) (node (node (lf 17044108140563) (lf 12544200349672429731860) (lf 3522857) (lf 14362116182)) (node (lf 55528088969221) (lf 139103053766813) (lf 3408225) (lf 55528088969221)) (node (lf 12752224443) (lf 13355992209000642732074) (lf 16912449560) (lf 12752224443)) (node (lf 56630687899719) (lf 69826438225983) (lf 109963645616186) (lf 56630687899719))))) (node (node (node (node (lf 4630585349) (lf 14362984647) (lf 17114579134) (lf 123157785346106)) (node (lf 14362591383) (lf 990910679573102740) (lf 3178801) (lf 15033204832)) (node (lf 1324114368627269638) (lf 123709890863261) (lf 3424613) (lf 1324114368627269638)) (node (lf 35738222026805) (lf 68727060930661) (lf 102265050841116) (lf 35738222026805))) (node (node (lf 1638537) (lf 14631420108) (lf 3252619) (lf 16912449600)) (node (lf 32437673615379) (lf 48934106603593) (lf 3473729) (lf 32437673615379)) (node (lf 1062952877965025420) (lf 140202833862871) (lf 3309935) (lf 1062952877965025420)) (node (lf 103916399599773) (lf 110621361578709332567638062) (lf 524328) (lf 103916399599773))) (node (node (lf 113261375897744) (lf 778319) (lf 3326223) (lf 13422592072)) (node (lf 2214846487) (lf 15101272265) (lf 3490121) (lf 2214846487)) (node (lf 62126769446959) (lf 1013431976446263456) (lf 12482723847) (lf 62126769446959)) (node (lf 17114325179) (lf 974899) (lf 109962706092076) (lf 17114325179))) (node (node (lf 46732801122323) (lf 132506252353737) (lf 3326235) (lf 16913129596)) (node (lf 53330676293661) (lf 68725987057749) (lf 3408215) (lf 53330676293661)) (node (lf 1387141674136125476) (lf 62129454243881) (lf 524312) (lf 1387141674136125476)) (node (lf 55530505183301) (lf 8389369917) (lf 1695796) (lf 55530505183301)))) (node (node (node (lf 188423) (lf 99135754527523827993837576) (lf 8523751521) (lf 138550948364346)) (node (lf 48930482233353) (lf 1761367) (lf 3424565) (lf 139653010145376)) (node (lf 10920688686960707141640) (lf 139103053717661) (lf 3359079) (lf 10920688686960707141640)) (node (lf 33539064504365) (lf 68726792429613) (lf 13892812828) (lf 33539064504365))) (node (node (lf 9887797112474236461060) (lf 6241755205) (lf 3449251) (lf 14227767363)) (node (lf 10404369013426501148690) (lf 53332287332425) (lf 3195205) (lf 10404369013426501148690)) (node (lf 7449485359) (lf 140202699579551) (lf 3252619) (lf 7449485359)) (node (lf 103916332482716) (lf 7584211053) (lf 1695784) (lf 103916332482716))) (node (node (lf 5435957257) (lf 1827023) (lf 3211543) (lf 139651399532616)) (node (lf 4228112407) (lf 6107586587) (lf 3244363) (lf 4228112407)) (node (lf 35737416572945) (lf 13134568226422339960868) (lf 14227767303) (lf 35737416572945)) (node (lf 17114325151) (lf 1666398940255895602) (lf 117659287601196) (lf 17114325151))) (node (node (lf 29138736029701) (lf 6107603027) (lf 3227943) (lf 123159530176596)) (node (lf 123705863954589) (lf 68725718556701) (lf 3211609) (lf 123705863954589)) (node (lf 1387141674136010772) (lf 57731139051561) (lf 1695768) (lf 1387141674136010772)) (node (lf 55531042021381) (lf 16980345020) (lf 819252) (lf 55531042021381)))) (node (node (node (lf 22541666164741) (lf 128107132035269) (lf 8389533761) (lf 647232)) (node (lf 10330573015638421454856) (lf 103367511432038939215052822) (lf 3359035) (lf 17046683748)) (node (lf 10920940892388331913224) (lf 1826911) (lf 3539303) (lf 10920940892388331913224)) (node (lf 35738221977629) (lf 139104396091565) (lf 10469802012) (lf 35738221977629))) (node (node (lf 112711552868493) (lf 15906513101) (lf 3178761) (lf 16107044931)) (node (lf 1286173) (lf 12691792317210438565960) (lf 3162439) (lf 1286173)) (node (lf 4228243495) (lf 6510338141) (lf 3416479) (lf 4228243495)) (node (lf 69823350956091) (lf 132507057856721) (lf 819240) (lf 69823350956091))) (node (node (lf 14027071633) (lf 62128917192777) (lf 3408153) (lf 14362992726)) (node (lf 10671579287) (lf 14967070875) (lf 3178833) (lf 10671579287)) (node (lf 91882494582086001678942224) (lf 13208400242012188368934) (lf 16107044871) (lf 91882494582086001678942224)) (node (lf 4362575905) (lf 1908953) (lf 131952938975276) (lf 4362575905))) (node (node (lf 1278101) (lf 6107586579) (lf 3424553) (lf 138552693194836)) (node (lf 55528357437477) (lf 123709890977949) (lf 3244383) (lf 55528357437477)) (node (lf 94905178124558541550665770) (lf 7449976939) (lf 819224) (lf 94905178124558541550665770)) (node (lf 13691846853) (lf 8523800639) (lf 17046683700) (lf 13691846853)))) (node (node (node (lf 40134926016521) (lf 8560262142083443753096) (lf 3162371) (lf 15033172032)) (node (lf 50029859676187) (lf 122060287959190) (lf 3350935) (lf 138554572243056)) (node (lf 1342130966160048171) (lf 52232909938719) (lf 3162479) (lf 1342130966160048171)) (node (lf 68723839311901) (lf 1957999) (lf 139648446742556) (lf 68723839311901))) (node (node (lf 1302673) (lf 8707854109071898083468) (lf 3211535) (lf 13893173320)) (node (lf 103914654638235) (lf 14564384969) (lf 3375433) (lf 103914654638235)) (node (lf 16040583343) (lf 123710025179345) (lf 3383707) (lf 16040583343)) (node (lf 69823216705567) (lf 1085498367650955440) (lf 17046683688) (lf 69823216705567))) (node (node (lf 5570256915) (lf 123709085556937) (lf 3522841) (lf 1695846)) (node (lf 18144022470681) (lf 68725987057755) (lf 3473749) (lf 18144022470681)) (node (lf 97318457409680) (lf 62129454243941) (lf 327704) (lf 97318457409680)) (node (lf 581699) (lf 8255266875) (lf 524340) (lf 581699))) (node (node (lf 47830433718291) (lf 12544182333624451366932) (lf 3244331) (lf 14362132566)) (node (lf 29140078338053) (lf 123709890928845) (lf 3490145) (lf 29140078338053)) (node (lf 104466222637210) (lf 1941613) (lf 17046683672) (lf 104466222637210)) (node (lf 98530627489893313900199942) (lf 115457101795695841518534718) (lf 12482895930) (lf 98530627489893313900199942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9617e8311044d 0x11a353c3a90809 0x49a354c0f101de 0x14cc24346ab834e) (w 0x14dc2464487887a 0x10be217848e8d5b 0x133a357c30107d5 0x411084250a5e)) (q (w 0x89a359c1ed0d63 0x137235ac2f5060a 0x71c0d746b78a6e 0xbe418582268d73) (w 0x12a621a84a88d77 0x124435ec52b0a11 0x1092360c34d0d7f 0x109e0008425884e))) (q (q (w 0x1b0e0b081c70bf9 0xf42118535087d 0x14c425246c58002 0x1b2629f850e8d8f) (w 0x89a365c26b0689 0x5a2366c2f305fe 0x10cc27046cf82c2 0x1b4607a816689c3)) (q (w 0x10b601e842d088d 0x14cc21b4447897a 0x8e01e8023087a 0x124a1e7c52d079d) (w 0x14dc22b443789c2 0x254246c48d097b 0x125621a84948a5b 0x1b4e18382f7044d)))) (q (q (q (w 0x13fa29ec53f0a79 0xc0414444ff8a02 0x1b5e18783ee8dab 0xa2236cc2c30da9) (w 0x78c14546db8606 0x10fc29a84cc8dbb 0x2d236fc03d0442 0x14cc22640b581b2)) (q (w 0x141e2988506889b 0x128a370c19703b5 0x1b840b286e38d5a 0x14c424146e1832e) (w 0x14dc2404483891e 0x118629a84608903 0x9b413f444f889e 0x1b9625181da891f))) (q (q (w 0x1412373c39707d9 0x14ac24245058a6e 0x11ae21a846a890b 0x137a374c4310921) (w 0xd4226fc5090a56 0x1bb60b586eb8d7e 0xfaa29dc52b0a75 0x7e4377c23b0472)) (q (w 0xdfc16d83ea83f3 0x6540cc85d88de3 0x1bd621b827e8de7 0x1bde0ca81870b85) (w 0xfba12fc25f0691 0xdcc1ec46f98612 0x1bf60d583ee8df7 0x11a37fc327080d))))) (q (q (q (q (w 0x5f20e4c1c90396 0x2cc0c041cb830a 0x10ce21984688e03 0x494234c37f07d5) (w 0x11c0e1817c8e07 0x8820c0c1810162 0x7140bf41c3899a 0x1afc0b340b18162)) (q (w 0x5da266c351038b 0xf3413f470587ba 0x1c1e03982b302d2 0xd2a384c26d0525) (w 0x61c0b3470b86ee 0x132c110470d82c2 0xe5411344218842 0xc8e191829a8997))) (q (q (w 0x70422185250939 0x14fc272449d807a 0x1c3e039816e89cb 0xa3618082c30519) (w 0x1c461b882570421 0x1c4e0c781610da1 0x117238ac6c708b1 0x10a4268445d8a02)) (q (w 0x1cc13f44298442 0x1c5e010809889a3 0x39438b47198566 0x1c6e0f482808e2f) (w 0x1c6a38ec1e9091d 0xe2c1a6471b855e 0x1c86174871a8e3f 0x1c8e15880ed0125)))) (q (q (q (w 0xd4a392c015022d 0xd32393c1e906d6 0x141423a472986ba 0x12f625e84dc8e57) (w 0x1cb623c852b08b5 0x11da267c4cf0441 0x1b438b46c78d8e 0x11de29884768e5f)) (q (w 0x83a218c43108f1 0x7f41aa473183c6 0x1cd624680988e67 0x5960b080fb02ca) (w 0x117a21fc43f0079 0x14c422c4435886a 0x117e15a871688b3 0xf2284c53b0a11))) (q (q (w 0x7f41ad4487890e 0x11e637484788a77 0x5ac374c3cd04f9 0x1cde0f4834a8e2f) (w 0x137410785370981 0x14de0c986ce89bb 0x9f2367c3c904f9 0xe84358473985ce)) (q (w 0x9fc26f834a8e77 0x1cf613682a703d2 0xf2c1f485090699 0x1cfe0d881728a13) (w 0x5a212cc2590421 0x5a23a0c161030e 0x1d1604c8743891a 0xdcc3a3c2c707b1)))))) (q (q (q (q (q (w 0x3ec1b681168e93 0xac403987448e97 0x1d3e24680908e9b 0x1354110475182d2) (w 0x1d4e035874489ab 0x9f23aac1990c51 0x11ca3abc169086e 0xaf414f47598d92)) (q (w 0x1d7627284be8eb7 0x2258c52f0961 0x87a20fc533083e 0x71c203475f83c6) (w 0xf1c1e287568ec3 0x1d9608086868ec7 0xefa3b3c26d0529 0x11a3b4c2510496))) (q (q (w 0x15723b5c1cd039e 0x1b4c2c0476d80ea 0x1dbe193829a8da7 0x1dc608080f50b6d) (w 0xa4a3b9c6c102cd 0x8f4113477580f6 0x9b413e47778782 0xb5616a817e8ef3)) (q (w 0x110a3bdc0fb0ba5 0x108425644438a4a 0x1dfe0e3817c8efb 0xcc3554781834e) (w 0x6060d381808d57 0x18223c1c0fb0d25 0x3ec2bb478581f6 0x143c1aa47878abe)))) (q (q (q (w 0x1ba40b4450f8a7e 0x1e2616984068dd3 0x2b4000842508c5 0x5740ad8046884b) (w 0xf3e29f83ce82b7 0x1e2e29b84638916 0x125a3c6c325080d 0x1af41a944978a7e)) (q (w 0x108e21180008f1f 0x165a221c4430079 0xc9c1a1479181f6 0xcc612783308f27) (w 0xeaa199c24f0665 0x3c04143ab84a2 0x976121825c8107 0x8020ffc01303fd))) (q (q (w 0x7740f842018026 0xc86123832083e3 0x96a0f9c1dd03e5 0x9241d3425b8486) (w 0x41e0088106874f 0x8a369c5af0da5 0xabc3974023801a 0x1cbe3b48776855f)) (q (w 0xf2000c42b0001 0x10f401e442b8882 0xf6222803c887b 0x182220c44b00c1) (w 0x11b406a40618892 0x886269822081ab 0xdf2168c4f105a1 0x14fc030437d8a32))))) (q (q (q (q (w 0xb4629f82d080c3 0x144a222c52b0989 0x14ac29444498a56 0x11b628084c68897) (w 0x1102262c50109d5 0x14c426144418a02 0x11f6255847c8987 0x147a255c533096d)) (q (w 0x14cc21e44b78a66 0x10ee29a843a887b 0x108a257c535095d 0x14d40e144238a6a) (w 0x12ee29784ba8387 0x11ba228c52f08a1 0x149426c446f8a5e 0x12ce27c84b2898f))) (q (q (w 0x88201ec4f90079 0x127c233422189f2 0x624f800088cf 0x8020ffc1df03fd) (w 0x9140ff420183be 0x806122820083ff 0x80a102c24d0409 0x9341034203849a)) (q (w 0x127e3c88580840f 0x60a269c163084d 0x10b427d44d9838e 0x16b42d486c489d7) (w 0x13e607b811689e3 0x1c7a280c37f0699 0x3dc1a6451381ee 0x8415a87108a33)))) (q (q (q (w 0x149639581168a3f 0xf62294c44508b5 0x1cc0b4452b857e 0x132623e84c88a5f) (w 0x175a298c18507dd 0x492299c5cb0996 0x18229ac14b0052 0xdc408b453f84ee)) (q (w 0x3ac04c47118042 0xe5c1f8471f8036 0x1dde0f483508ed3 0x12ec100479186de) (w 0xb9426a42018856 0x11a41a6479585ba 0x1e660f183508f2f 0x9f23cdc0210c29))) (q (q (w 0x1e76158806d05d2 0xcce04283330535 0xa4c3cfc4e508a9 0x1e8613682b10e46) (w 0x1e8e25186b70f39 0x1e9607680e30b29 0x1c6a3d3c5e7044d 0x130238dc4570d6e)) (q (w 0x1ea610783510a0a 0x1b4174871b055d 0x11d42828350855f 0x1eae1b1834c8e37) (w 0x1eb60dc81bb0855 0x5ac1aa84490921 0x12ee25d84d303fe 0xfba199c3330541))))))) (q (q (q (q (q (q (w 0x11e408b47af835a 0x3c00680948f63 0x124c27084d08f67 0x6b41cb859a8f6b) (w 0x1dee07a877a8f6f 0x1b123dcc431022d 0x1c62362c08100fe 0x17f23ddc70f091a)) (q (w 0x89a3dec60d06e6 0x1f422047bf8c32 0x109c21682710142 0x46408d84cf09aa) (w 0x5ca050c07302c2 0x1af43c844d580f6 0x108421c47c18922 0x494091802f0236))) (q (q (w 0xb401580a08843 0x124c29a81250246 0x3d43878491090a 0x5ac1e684d08057) (w 0x1434285849509c2 0x1af43cb402d86a2 0xdb428c40a18922 0x1f0e03e80928a6b)) (q (w 0xb7613782dd04f9 0xd323e2c07b0125 0x11bc08347c78702 0x1f2e28287908f93) (w 0xd423c8c0fb0f21 0xe2426747cd8206 0x1f462d782268f9f 0x7ca3e9c1e1079d)))) (q (q (q (w 0x9c413e827f045e 0x10f421f84ad0846 0x1f5e03987408fab 0xb2e13782cb04f9) (w 0x34607080d10125 0x1f660f081dd04fd 0x29417182cb05a1 0x9b41e742d184de)) (q (w 0x10a427982f08fb7 0x9f4117827e8853 0x1f7625881f2845f 0x1f7e007800d012d) (w 0x109c21f83a3099d 0x8bc21443a38846 0x6c07480988853 0x1f8e0b0852e8fc3))) (q (q (w 0x132a3f2c3970d25 0x89a265c6930cba 0x1f9e1cb839b0cc6 0x18923f4c2630689) (w 0x45a3f5c7bf072a 0x3ec387414b8296 0x194e32982268fdb 0xe4a333c667044d)) (q (w 0xdec08f47ef83da 0x5c07e8116823f 0x1fce26a80968fe3 0xd523fac0e90855) (w 0x1f6436f43a18742 0x8410747f78f66 0x886110851a8ff3 0x56601e848902b1))))) (q (q (q (q (w 0x12260c681930bbd 0x146e0f780fd06a1 0x1fee09c812f0221 0x1ce20acc12d02b1) (w 0x37c05d47fd8562 0xaa43bc40df813a 0x178426e84d08fff 0xacc0ef81e103ba)) (q (w 0x123e154848e89bb 0x1c623c9c2bd0f25 0xd22400c06d01c6 0xf62401c267058e) (w 0xe3c28c4805857a 0x20261cf8354900f 0x10aa3aec75d0421 0x109c18fc4cf063e))) (q (q (w 0x202e14a829704ea 0x203613982750d61 0x262407c3850a31 0xd0a034c01700d2) (w 0xd22408c2f3064a 0x205617f881384c6 0x7fa40bc1f70509 0x1cec1aa4447888e)) (q (w 0x7fc21184b88e77 0x41422344b98e76 0xb2223c35706aa 0x1b42fa802d81f6) (w 0x193434a81e90566 0x1cee1ae83730b7a 0x65c1a886bf0e1d 0x206631385f501f6)))) (q (q (q (w 0x10ee018843b087d 0x33605d80bd019a 0xb8c04980cf0fed 0x4141c580cd04f6) (w 0x1f1c1a681db0036 0x1af4252874b0222 0x117421984e10862 0x1c3c2498491085e)) (q (w 0x3ec0718151032e 0x19942ac85f50c4e 0x20640f681ef00da 0x9ee39d869f06ba) (w 0x1a6a37ac6f502d5 0x1c1a13dc69504f6 0x1dba39dc6ad0d6e 0x1cec22b4819857a))) (q (q (w 0x1b407181970126 0x9ec2de481b8566 0xf641b9820484f7 0x1400386f4903b) (w 0x5ac00584d08deb 0x26422b86ad0d6e 0xa6a005c06f0dea 0x12242fc46f58576)) (q (w 0x207e0c385f48913 0x17723a6c0ed0e99 0x452410c199031a 0x202420146c78d8e) (w 0x208e37781f69013 0x7de144823903ed 0x25a412c1510e21 0xfba396c1170e5a)))))) (q (q (q (q (q (w 0x12940ed48278602 0x20ae26285149053 0x24a35dc6010d75 0x1c3a416c2930f3e) (w 0x10dc38747b58f6a 0x170c08087b4905f 0x1ed60c281ad0bba 0x138c21a88010b49)) (q (w 0x1ed42c3806d091e 0x159415381e904da 0x24a3dac8050c0a 0x20c6071827d097a) (w 0xfb43da87470bf9 0x1fb42ee47b58c12 0x1b43ff84e3092a 0xb6c18485870aca))) (q (q (w 0xfb40c285a507d6 0x6c437f86108fdb 0x161c07181db0822 0xd341c585c3035a) (w 0x124421786bd094a 0x3ec0c2807302de 0x1592419c56502a2 0x142c24a84e10e0e)) (q (w 0x17f40f483510a1a 0x3ec419860d06e6 0x1c1e2d2835d030a 0xfb2016c0730059) (w 0x17743f686050e0e 0x1c1e30485f90f6a 0x1c1e38386af0c05 0x8dc14680c30691)))) (q (q (q (w 0x1b6211dc3010476 0xedc1ce47b58186 0x6bc11d87b50692 0x8ee18083d70e0e) (w 0x5bc0f1878f0921 0x6b42c3806b050a 0x1c1c1bf81850476 0x3ec18083d706ba)) (q (w 0xfbc2d286090bba 0x1ad211dc5650602 0x169235ac3ef0c02 0x1e3e2e1835d0a32) (w 0x1774080870f0ac9 0x170c3c7850d092a 0x180c304870706fe 0x1e3e35a81850476))) (q (q (w 0x3ec0b786bf0e51 0x17742c380750b4a 0x1ad40c2878f035a 0xdfc304823b0c06) (w 0x22c2b2423b8e0e 0x13942368295041e 0x1cf41a585030a16 0x7f41ea826d03d2)) (q (w 0x8ec1ec408b854e 0x1ca609f83aa8d6b 0x17f430483610115 0x1c1c1bf86b5058e) (w 0x182c11d88050c0a 0x1ad616183d88117 0x22e11d808b0c06 0x139a11dc2fd044d))))) (q (q (q (q (w 0x9f4383c2910d6e 0x4241ad473d84da 0x11142248351041e 0x42627384e90a0a) (w 0x181a3c7c2db07dd 0x1ed62fc808b0836 0x18041f7839b0475 0x7cc00084b48477)) (q (w 0x161c11d83ec8003 0x17e40c281970dee 0x4261b0810883e7 0xdfc11dc0fb0f55) (w 0x181a25ac3eb0c12 0x1eae2fc808b0826 0x1ac301830f0b0d 0x1fb63c2816f0e1e))) (q (q (w 0x1eea419c3730a55 0x5240ed47bb80e6 0xe5c28685c30952 0xcc417c83eb096a) (w 0x101420181b101b6 0x159407687b50c1a 0x7cc2fc808b0c0e 0x12a6287850281b7)) (q (w 0x36c1cf86bb096a 0x181416483d503fa 0xb261b482090116 0xaec30187850f75) (w 0x159407683d90592 0x7cc2fc808b0c0e 0xecc35d83ea8593 0xa840b88405096b)))) (q (q (q (w 0x1eec30183d7040a 0x182c164860901f6 0x18343d586110412 0x16942ee81f30f6a) (w 0x17e4045860701da 0x12d406d450f8aca 0x3ec3dd86030a1e 0x183430582c90c12)) (q (w 0x181c2b280ed0f6a 0x7cc2d285f90116 0x36e3d586110bba 0x1ffc27184950fd9) (w 0x1272164c07305b6 0x48c0ed80810266 0x121425287230fc2 0x124c248842f08ba))) (q (q (w 0x3ec2e1870f0292 0xfac304837f072e 0xb1430180730592 0x14ac1ec86050546) (w 0x1eac06d85fd06e6 0x17fc2d285dd03e6 0x3b43da860d0a8e 0x17e404586070aca)) (q (w 0x36e0d881da8117 0xa220f9c1fb06a9 0xe043e742c985f2 0x143e0f48608896b) (w 0xba35dc26d0521 0x812017c43d0872 0xa123c2c207057e 0x1ed618087ab9046)))))))) (q (q (q (q (q (q (q (w 0xa823e7c6ad02dd 0x7f410847ed840a 0x1cc39c436586ca 0x3ec088473984da) (w 0xe1c3de482386da 0x124435e834d0f22 0x22c30780fb0e1e 0x20842d2860906ba)) (q (w 0x1594045860f0bf2 0x10642fc479187b2 0x22c30782c70c0e 0x4e436247bd8f22) (w 0xda407c835506b6 0x7f43b385a503fa 0xa8c2a385fb0bfe 0xaf430286c909ca))) (q (q (w 0x1dac30580490f22 0x182a41ac601080e 0x20d418b829103fa 0xf1c1e682bd0c0a) (w 0x5bc29786070c22 0x183c2fc8419081a 0x1cc3c882a30116 0x136c27287bd0bfa)) (q (w 0xb226dc4e3092a 0xaf4303483583d2 0x123c140860505ce 0x143c151808b0c1e) (w 0x17f4039879109b6 0x20842fc42e78f7a 0xb9c26dc08b0c1e 0x105c30742e78aca)))) (q (q (q (w 0x89a287c5f90116 0x180416188151022 0x1e4616286fa8c03 0x17e404584190c1d) (w 0xf6416187bd8c0e 0x5ba41bc2e70c06 0x1ac07187358e6a 0x1fec0a786c49073)) (q (w 0x10c41aa8097022e 0x124c24886c908ba 0x83a41dc3d50916 0xe9a41ec46d0dba) (w 0xd541a683770ff6 0x20f428a847b0a16 0x20ec0b384d30a46 0x17fc39a806300de))) (q (q (w 0x7f41fa85470bf6 0x8407d82ad07aa 0x3b430086068a8f 0x17f42fc84db0a8e) (w 0xb9c30185650f22 0x20dc304860b06ba 0xc9c3de45fb8c1a 0x17ec30286018536)) (q (w 0x1e4441b83d7040a 0x169417386030c1a 0x151c30445fb8a1e 0xd741eb85fd0c16) (w 0x136c30688370f22 0xb9c30185650bf2 0x143c2fd80dd0b4a 0x1e44102860089b7))))) (q (q (q (q (w 0x181415d850f0c1a 0xb9e173860309b6 0x184226dc74f02dd 0x183c2fc82e7081a) (w 0xc5c404408b8116 0x22e04585dc85cf 0xc6618d83190dbd 0x200c1a382d30e5d)) (q (w 0x874012805300aa 0xa22012c2c704ce 0xe541f9421d8576 0x3ec1a9431b8622) (w 0x4bc096835686a7 0x2f416680ae825f 0xe5c35740af8172 0x11be237842a8173))) (q (q (w 0x18c0f186eb02dd 0xc04287c289050a 0xd3411881f08a8f 0x12b40f845a586a2) (w 0x1940b545fb883e 0x2622fec0fb02c6 0x89a300c021056a 0x65c313458f8b1e)) (q (w 0x1ac2b84605834a 0x106c34f472f80ea 0xdbc41a474f8832 0xbbc3ff47bd8566) (w 0x20d615c86d49013 0x6603780190131 0x180206bc0d7010d 0xf7c0bc483781da)))) (q (q (q (w 0x110c23286df015a 0x15d415285729077 0xaa433d483d8ae2 0xaac336483f8562) (w 0x20f641e883f0cde 0x1dd2420c35f0699 0x5342e64775862e 0x5342e748438c36)) (q (w 0x210434348458c3a 0x21260f48620908f 0xa2a425c0d709b1 0x20ac1aa41f783ee) (w 0x1ca4201482b8522 0x213620d868c8e53 0x5b408081ad0b89 0x5b60c285df0b12))) (q (q (w 0x213e20a84170c3d 0xfa2428c1c70809 0x139429c8297066e 0x1ac21f4c5030a0e) (w 0x14ea283c1e703d6 0xf442bc453986c2 0xd841ad453b8afe 0x88c169881690a7)) (q (w 0xaec10286f50666 0x4041c588408667 0x215e1b0834c90ab 0x24a42cc66b044d) (w 0x1f323a1c2ad0e86 0x18c36e41eb83d6 0x14a404b46dd86a2 0x11e623c81668a53)))))) (q (q (q (q (q (w 0x4423e6c2ef1061 0x12e2418c36702a2 0x89a25cc26f04e2 0x1f942e9485b8b96) (w 0x14ce3f385328fcb 0x122240fc18d103d 0xd8439b44899042 0x961b980248e6f)) (q (w 0x13c239cc2b10e71 0x78440644f18a86 0x20e60cb8838901b 0xb422fdc1dd0bf5) (w 0x91c18f42d187c2 0x1b1600786c4863f 0x141a18cc2470631 0x9241d1450783ba))) (q (q (w 0xae0d0802a8747 0x1f323eac7d90fa9 0xbe41f547cd80da 0xb6605982d890bb) (w 0x1d413682a50ead 0x2cc062485f85d2 0x21861cc8666818b 0x1c92431c6fb0fd9)) (q (w 0x78c1e0821f0282 0x1af411d835106fe 0x87e1b180fb0862 0x8404881d702dd) (w 0x199a0ebc49108b6 0xa2c144823905a6 0x1da392c29b00c6 0xa141698667061a)))) (q (q (q (w 0x1af41a881e30516 0xa6c07d872503ae 0x1a542be87bd0cee 0x19341ae886300f6) (w 0xf642de8373040a 0x13e20ebc5f50c4e 0x1cac39342d386de 0x1c9623b882889f3)) (q (w 0x20a393c6fb0ce9 0x1c5a395c44308a6 0xf429348298d6e 0x3fe07f84d2807b) (w 0x1c0213ec07304f9 0x7c12c44d3834e 0xfb411e83ee8a4f 0x1c063628092847b))) (q (q (w 0x218e349836f0c95 0x218c1b683710c8d 0x218e35f816e86e3 0x16dc2dd835f0b71) (w 0xd8c1b6869890cb 0x1a441b3869290cf 0x89a432c86510ce 0xe411348678736)) (q (w 0x20dc2bf403989a6 0x1a2a434c64f0b7e 0x168a435c5b502a2 0x862436c5f302a2) (w 0x104434f4219840e 0x16ec3c185f290df 0x69c01c81288f07 0x4a4433886090e3))))) (q (q (q (q (w 0x6c25d87ac8253 0x1eb61e881170fe2 0x69c3bf84110d45 0x21c443386270d3e) (w 0x134c0d3812909a6 0x102431441298072 0x3ec2f84871882e 0x134c11348738d22)) (q (w 0x21d6438862489a7 0x21c443a840d0d41 0x69c3bf812910e3 0x56c1cc81268253) (w 0x21d620c868a824f 0x134c05881270251 0x15da01cc1a70072 0x24a058c67100e6))) (q (q (w 0xaf41014127819e 0x100c3354129858e 0xb620d3c251049e 0x103c30f420385fa) (w 0x3ec0e2823a85b3 0x8ec35f870c838b 0x1f8438044d381f6 0x52407a81228cd7)) (q (w 0x69c20686188e03 0x198c11287e710c2 0x9440af83be844b 0x10602280410496) (w 0x52408b80210add 0x8ec286847d0c32 0x18fc32f80f70bce 0x172c020835d06e6)))) (q (q (q (w 0x16bc1bf8663044a 0xae414d40418cba 0x8960828114808b 0xa6a23ec0f502dd) (w 0xa5a126c24d049e 0xf5c126424f80f6 0xa4418e83a6849b 0x8b440685070a46)) (q (w 0x844082842706ee 0x17f411d835103d6 0x1414236835b06aa 0x11ec27286c90d5a) (w 0x3ec08b847308ea 0xf540fe82ad0bce 0x18fc010824d0cae 0xdcc0a085af0cbe))) (q (q (w 0x9441dc83bd06ba 0x18b42a682410496 0x15bc32e80410cc6 0x9060d683f28083) (w 0xa42125c46f020d 0x1f1414e424d83fa 0x69c208861884a3 0x7a426840418082)) (q (w 0x1a0c10e8676834f 0xbe4185858e863b 0xbec333446f861e 0x148e33b859d061a) (w 0x5aa2a6c7e507d9 0x5c0378099091a 0x874339448d878e 0x1f9c1f6456f8cfe))))))) (q (q (q (q (q (q (w 0xf4434445af8b9a 0x45a2f3c4130b97 0x1d8a23cc3c708f2 0x166403982b3032e) (w 0x1ef433a46198ce6 0x19243a486988c5b 0xc0418484110c32 0x1a7a30cc2db07a2)) (q (w 0x195e208863f83ae 0xf442f386190d35 0x18c039856e8bcf 0x3ec050816a8adf) (w 0x19fc402835d078e 0xf4c2b784130d12 0x179c1e8869107a2 0x18c039831c8143))) (q (q (w 0xf44050869a863b 0x15be07187528143 0x20a050c40d0141 0x113e02e80ad089e) (w 0xd3229ac38b0a69 0x18b432545e786da 0x1ef433e46198d26 0x1ff2316c6430cda)) (q (w 0x1934322849309c2 0xf1c03987bd02d6 0x188a32ec0fb078a 0x1a52050c0a107a2) (w 0x78c376465f8cba 0xf1c10e828500c6 0x31c0ac46638576 0x26408b8113100e)))) (q (q (q (w 0x10c435e871f012a 0x5ac249849108ba 0x31e1b78021078e 0x5661e282b304f9) (w 0x1bb615882b30c89 0x2861e880a10b71 0x1b5a3a9c4e1034d 0x1cc39147638356)) (q (w 0x1f160f182868e47 0x72e0c381cb0115 0x1ff602080390b3d 0x1ff2430c2fd10b1) (w 0x22c0cb81cb038e 0x176a0e5c0a1030e 0x61c04581cb0efe 0x72e0c280a1032a))) (q (q (w 0x71c2c481910115 0xfbc3df878905fa 0x1ff60c28629047a 0x1be443bc2f50b1d) (w 0x1ff243cc3ef047a 0x1a8a0e5c0a10396 0x6642c447558eaa 0x1dfa302c6050b3a)) (q (w 0x72c0508755030a 0x12240c386268ffb 0x68c2e244898116 0x12220d1c6f30c4e) (w 0x188a0e5c1cb0ffa 0x21ee34d87fd8332 0x1a8407d836d0ee5 0xfb41bf83970d2e))))) (q (q (q (q (w 0x21a4347487d878e 0x1a8243fc8050a56 0x21a41b988818836 0x2162434c06b0142) (w 0xdfc1f5830505ea 0x21a43478697038a 0x5a4249845d10fe 0x21f40d6859f00d6)) (q (w 0xf1c34e83d50d0a 0x28431485bf0396 0xe6020803890b3 0x11a354c0410d51) (w 0x1040c040478082 0x56e020815a8303 0x1daa0e4c0410391 0x104113476b8082))) (q (q (w 0x1b3602086cc844f 0x1a92433c04110cd 0x106434740418082 0x3ec33146a58142) (w 0x21a61ae83030d2e 0x1ef435087490c9d 0x19e434b841710fb 0xf54342880510d2)) (q (w 0x28431486a50d3a 0x1d4403d82a08d4b 0x1d2440e864f0042 0xf5434282bd10e2) (w 0x38c20c868f0d3a 0x1a8c352859f00d6 0x16fc0e583c710b2 0x18a2352c0a10c52)))) (q (q (q (w 0x193c01082d30292 0x1a5c29a86a10f22 0x1b4424886bd0862 0x28435285db0b7e) (w 0x108242cc3c70396 0x22c0a480ed091a 0xfac0d5837f0c52 0x1c7c16d859f07de)) (q (w 0x1d5c11782dd0f3a 0x216433c80730562 0x124422e84e1090a 0x16fc07a86d10926) (w 0x18ec0e583c5078e 0x28435285db0cd2 0x1a8c20c8628891b 0x1a5a246c0a1091a))) (q (q (w 0xdfc1ec835d0a32 0x21f23cec6af0586 0x19e434b80a10a6a 0x1b4424886bd0f3a) (w 0x1a942ed81cb078e 0x1e76050848d0d1e 0x1a7242cc8070d2d 0x2014434c68507aa)) (q (w 0x1a8c35e885906ba 0x16fc368879d0922 0x1a942ed848d0d1e 0x2860e580a1078e) (w 0x12363b8877b0b41 0x2092352c1ad0dad 0x16d4322868701f6 0x1e923cec2c3058a)))))) (q (q (q (q (q (w 0x21661f586af061e 0x21f624686a5093d 0x89a43fc3d50d35 0xfac42e88838616) (w 0x221e1ec83b3110b 0x5a40b3806b10f9 0x16ac42b85b890fb 0x21fe43f86829113)) (q (w 0xaec43f41d783ae 0x1aba445c69f03ae 0x1a4c3c185018a02 0xf54344488d8d16) (w 0xf1c43e488f8cf6 0x1404323487d8396 0x14042db48918c8a 0x140644888250b6a))) (q (q (w 0x224633e83d50d21 0x224e2dc83d50b65 0x1abc1bf834d01f6 0xf641ae8891111e) (w 0x225643e84910d7a 0xc042da80fb0d0d 0x1d6a280c5010f56 0x1d6e19386ff02e2)) (q (w 0x17ec2ca80650199 0xd4400d82db061e 0x11e408881050cc6 0x1fc432c855304f2) (w 0xe2442c81db01f6 0x1a1c42a81c506fe 0x1d6c2da886b0d12 0x129444a85010412)))) (q (q (q (w 0x10bc21984310d7a 0xf1c43e84930922 0xd741d680a10396 0x3843e1450187b2) (w 0xadc20f843d00ca 0x1a6c27783d5020a 0x169408884ad095e 0x5c22e84310d7a)) (q (w 0x124c24880210036 0x1a5407d816708f2 0x18e433285bd02a2 0xf641ae85010ab2) (w 0x106c13c81cb078e 0x1244218879c856f 0xadc161868d10fa 0xf5434042b78836))) (q (q (w 0xbe43d5441f8d32 0x100c0e7833109df 0x107c3c88887080a 0x78c03b828a8a03) (w 0x198c35e830f06a2 0x21f434987830922 0xf641ae888b06e6 0xa840b884048f3b)) (q (w 0x216610287c3910e 0xcd4280879d06ea 0xf6405082b71116 0x21f435f888c8a03) (w 0xd2435486b88d7f 0x1abc1f783b7072e 0x734150888f0602 0x221c102840502e2))))) (q (q (q (q (w 0xd7428086bf0f22 0x28415b888b07b2 0xdbc1b18648876f 0x16ac1b085b88a03) (w 0x1ac30045018a02 0x1e7632485990d7f 0xf5432186bf0b25 0xdfc1f5830f0f3a)) (q (w 0x124422e86bd069a 0xf1c07d81670926 0x1404449888f01da 0xaec16182c51122) (w 0x72c15b888b076e 0x1924156867e856f 0x1afe20b82b6876f 0x1e7632483d50c85))) (q (q (w 0x107c443c75b0d15 0x164c1ea8598911b 0x20c2268438912b 0x32c02e82ad0062) (w 0x2ec41c80bd0ea2 0xa14181889500d6 0x7ac1f2838d03c6 0x10cc35e834d06a2)) (q (w 0x12440ec814f0292 0x840b384790926 0x22443ce888f01f6 0xc620c83c71126) (w 0x117435e86dd0121 0x11e4249849103b2 0x191407d802102ce 0x1ec19385b50d0e)))) (q (q (q (w 0x81401882a10536 0xf1c20c888d0f22 0x1afc15b80a10396 0x223a018c3d906ba) (w 0xb0c15d82b70832 0xf5431140318062 0xc2c3df42b78c3a 0x2943be85a48873)) (q (w 0x39405e80bb0012 0x1624045835100d6 0xc3c0d484330d7a 0x12442e2861f05b6) (w 0x151c33183ed0926 0xdfc1c483810716 0x189c0e280fb10fa 0x188c30b86130c42))) (q (q (w 0xd7413c81cb078e 0xdd41048031056e 0x7121c0c3d9075a 0xf1c3108623070e) (w 0xc40e58381089b 0x18943c888588703 0xc405082b71116 0xa2c35e87988cc7)) (q (w 0x31c0b380630922 0x152431082b501f6 0xa6c193861f0c2e 0x18943c882050c2a) (w 0x72c1e383810cc6 0xadc1ec835d0142 0x31e01885a70062 0xc406382bb056d))))))))) (q (q (q (q (q (q (q (q (w 0xb6c3d785968063 0x19c43a2875701c6 0x3ec24686950162 0x1912063c3c5078e) (w 0xf1c2b743818ede 0x1ac06f842a8cc7 0x164404581050962 0x6b40d488230b4a)) (q (w 0x10cc21886bd05b6 0x12441f583ed0b9a 0x59c1bf838b0926 0x19c433980fb038a) (w 0x341e386770ca2 0x21fa2d2c0170036 0x3ec1a6837f07d6 0x85412846bf9122))) (q (q (w 0xc9c3c9834101ba 0x1a240e2868684a3 0xf1c1f5837f0836 0x1afc128884d0dbb) (w 0x2841e2875705b6 0xf641d6837506ba 0x1af4249845d00e6 0xf1c0e5852f0922)) (q (w 0xcf40f1821884a3 0x1afc41e80fb06a2 0x3342ca433d9122 0x174409b83ed035a) (w 0x2154411837f0712 0x1a1c32c82db038a 0xcf437f86dd0d12 0x124c21983c7080e)))) (q (q (q (w 0x6c424886bd0862 0x10bc252815103b6 0x1a0c37f868c867b 0x76c0d8833d0dbb) (w 0x94415882a9011e 0x1cc297842f094a 0x5400d80170b4a 0x2840e583c7001a)) (q (w 0x8240a8835d0062 0x9461ec83ad06ea 0xa7406e8215068d 0x1bfc0d8817103b6) (w 0x10bc34384a5064e 0x19c444881690562 0x11e407d80c70162 0xeb40a8837504a2))) (q (q (w 0xc405081cb078e 0x10ea058c3d906ba 0x1ac07180bd01be 0xd442c8808b0462) (w 0xb6c0d681a903d6 0xfb421986bd0b9a 0x53c0a4814507d6 0x11e41bf84930922)) (q (w 0x3ec01081c502ce 0x1c9c33886410ce6 0xf1c33b86510a9e 0xf641ae80310396) (w 0xc9c39486fe818f 0x9f4158888684a3 0x7141bf83eb05b6 0x107c34c869f0d26))))) (q (q (q (q (w 0x14bc24984e1078a 0xd34265433d878e 0xe5c201848d0656 0x1afc1f5837f0766) (w 0xac41c0443b86ba 0x1ffc13e81590c5a 0x75c102843b05b6 0x138435e833d06e6)) (q (w 0x1cc29784930922 0xf141e380b1018e 0xf6401880a10396 0xf543b7866c8163) (w 0x81420c86730cde 0x107a063c67506e6 0x5661b9887504a2 0x75e3ce87bd1121))) (q (q (w 0x1dbc1c0c65d0d0d 0x10640ac820503ae 0x2c41f18417018e 0x2c61ec80310142) (w 0x224a063c2b3034d 0x16ec20d85b504a2 0x16dc06385ab06e6 0x16c4297849309c2)) (q (w 0x72c1e283c70162 0x2c61ec80310142 0xd6405281310dbd 0xe7c0bc81770092) (w 0x100c0fd81b10ed6 0x187c193876f0dfe 0x162404582b101be 0xb6c0d681a904fa)))) (q (q (q (w 0x189c2e283eb07da 0x189422685350f8e 0xdfc0f682b70c46 0x18541a6835106e6) (w 0x1af431087bd01f6 0x125c364843309c2 0x14bc24584930922 0x184c2a485a700e6)) (q (w 0xf1c058861b0c2e 0x2840e583c50786 0x2c61ec835d0062 0x56615f82c7111d) (w 0x69e33983d50cd9 0x7ee07a814908f1 0x1a3407d836d0f2d 0x6b42e642518d0e))) (q (q (w 0x8433181fb0b22 0x14ac1bf864107da 0x69c33b8363038a 0x72c1e386710ce6) (w 0x7ee1eb82a30062 0x106c35f880504a1 0xb6c1eb83ad10ca 0xf1403982a30eae)) (q (w 0x7ec29784910d7a 0x9461e381cb0162 0xfac0d883b50809 0xd8c086869b03b6) (w 0xafc10d88910d7e 0x712086c0150f0a 0x192432f864708d2 0x3b43a68837021a)))))) (q (q (q (q (q (w 0x1d5c16d83d70142 0x124435e845d00e6 0x13440f1842f094a 0x72c297849309c2) (w 0xf140fd82a3078e 0x1a1c3de8644821b 0x4360fd810d02b2 0x43415e82c703ad)) (q (w 0x72c0fd8251067a 0x19ba050c0b10142 0xc40d388050832 0x75c4028380821b) (w 0xf8c086841902b2 0x28605883d70142 0x188429587bd0c29 0xc4050861b056e))) (q (q (w 0x16aa050c0b107ae 0x14bc29584930ea6 0x2842d888930b6e 0xc40e583c5078e) (w 0xc605883d70546 0x1712050c4170d15 0x1b9c2e340b18072 0x194a0acc64d021b)) (q (w 0x69e11e83ef05fa 0x16440e5c5cd035a 0x1a3c184859e83af 0x19bc184859083f7) (w 0xade21b80c684a3 0x16fc34b87bd0cf1 0x1cdc26f80c6867b 0x1a543de867686b3)))) (q (q (q (w 0xcf619e864e8703 0x11a1e1c3810c99 0x1014197841f8752 0x1882197c76b080e) (w 0xc9c022443781f6 0xd0c0618076808b 0xae4180883507de 0x6ac0bf40c3864e)) (q (w 0x11360e381728877 0x5e4227c0cb089d 0x186c0c3860288d3 0x186c0cc867688f3) (w 0x14d620b869889bf 0x19fa29dc0310a75 0x169643483d107a6 0x15742b080390ac9))) (q (q (w 0x180e0cb8195030e 0x1332329c0390345 0x1f040b344cd878e 0x1e1c301856b0ae2) (w 0xf6415d855f0aee 0x197601883c70a56 0xc42b983d50af1 0x15c415d87c28cbf)) (q (w 0xdcc102856b03d2 0xd8c266841b0af6 0x180c2bb87870cba 0xc42af85750af2) (w 0x10642be44cd8cbe 0x133401885750cbb 0x133629d80310ace 0x59c331c6e303b5))))) (q (q (q (q (w 0xd1c0a8878701ba 0x207410282150af6 0x159c301876f0362 0xf1c40286ff0abe) (w 0x197c15e83270062 0xd2a018c53b099a 0xbf411343c78de2 0xfb417e8866899b)) (q (w 0xeea29dc1ad07de 0x1f9a02cc3b900b2 0x6a41f643b985fa 0x1a841e986808777) (w 0xd1c10a820487a7 0x92e008824a842b 0xd1e1cb81ad07d9 0x17d2301c19702dd))) (q (q (w 0x170232fc8210912 0x62637b85dd0312 0x1bcc2fa819d0b81 0x4c3b385508d7f) (w 0x91410046f3801e 0xba403a87788403 0x1c9e0cb85828def 0x1c023a9c3950f4d)) (q (w 0x4c14b4701832a 0x5841e74767801e 0x1adc374476f87ba 0x8f443046e98d5a) (w 0x1df60d5877987de 0x4223cbc4190d45 0x4262f485ef03d2 0x13361f7823d0999)))) (q (q (q (w 0x104434547998356 0x118e231870c8f3b 0x16123d7c40d0d19 0x176a0c5c18b030e) (w 0x16423e0c6a110aa 0xe42c2446f88de 0x9023e1c19f0d7e 0x65423e4835861e)) (q (w 0x201e1b18806906f 0x10e2426c0390c0d 0x102c313443985f2 0x1dce1e587728817) (w 0x1842231c16108c5 0xf6c23148598072 0x174c0f485c690cf 0x21f60f7835090d3))) (q (q (w 0x220a43fc3470ba1 0x8841c9488385f2 0xe4e13887568443 0xfbc443c2fd0f4d) (w 0x6b42e0488b8636 0x170437385f2911b 0x6b43b4488f911a 0xfb417e87ea8ed3)) (q (w 0xbf40d085889123 0x8861168220912b 0xe4a116c1950da1 0xa74336406780ce) (w 0x2b423387948727 0x18bc268856888cf 0x19a0f0c1e103ba 0x1ec39f456982c6))))))) (q (q (q (q (q (q (w 0x6c01087d48da3 0x16002807301f6 0x19ba39fc4130d19 0x1ab441447958826) (w 0xfce1cd83f28fab 0xc4a0abc48702ad 0xc6c42d42d585aa 0xe421d85d70166)) (q (w 0x14bc07f870e8167 0xc4e43f859481ff 0xbc218dc197032a 0x1ffc166c22f059a) (w 0x14ac27a867b04da 0x19140708373085a 0x5243de87e103b6 0x11742a9865907c6))) (q (q (w 0x10bc252849309c2 0xc6c039810102de 0x1914419883c85e3 0x4642da87bd05e2) (w 0x122c24b81790e0a 0x1cc343810102de 0x5841ee85750636 0x2dc3cc8607036e)) (q (w 0x5242da42f18d16 0x5bc21784a503b6 0x10ee03986870202 0x8f416a44878636) (w 0x6c40db808b07de 0x15d417887a5090e 0x1b9c2e842d58d16 0x104c208868b05aa)))) (q (q (q (w 0x9bc13880ac85ab 0x76c371816e815b 0x19aa243c14901ea 0x117441e867b00d2) (w 0x191424983730a56 0x16d407a87bb02de 0x16543d2843b0372 0x18cc32c85d105e2)) (q (w 0x1044345818500e6 0x1a436242f18aea 0x14ac41e867b0126 0x53c38c864506e6) (w 0x117403986330cb2 0x4ac2ba87d70926 0x129438281db0b6a 0x584245842f092e))) (q (q (w 0x1e9430387d7036e 0xbc41a381a90b2a 0xb540c284110d16 0x69a034c4130aea) (w 0x1a43ca41a78356 0xb56209857480d3 0x1aaa178c0170131 0x1eba0c0c18102ba)) (q (w 0x1a6034843b8826 0xfb42e288950fd5 0x61431283ef0dce 0x20cc424861489eb) (w 0x1cc14087ff0c3a 0x1384312861f0562 0x159c27a870f0926 0x32c02e84668cd7))))) (q (q (q (q (w 0x1c140bc83ff06f6 0x1bf42fc83dd02c2 0xba419b80930b12 0xb7433582db0672) (w 0x125c29e845d09c2 0x13d4387848b0926 0x1cc3098617081e 0x186c2b3861f0562)) (q (w 0x1a416c433780d2 0xdee21b85a685b3 0x1bf219bc069066e 0xb6403481ab1122) (w 0x124c27087fe87ff 0x13d4419870f0c3a 0x1f5422b845f0c2a 0x1894158807305d2))) (q (q (w 0x254419879a88bf 0x19c3ff80830c3a 0x1f6c30e406780e6 0xce430086151066) (w 0x10ac22884f500ce 0x124c22e84e10e3e 0x6f40df816b0916 0xffc2fc83dd02c2)) (q (w 0x152430b845f0b12 0x186c2b382b100e6 0xb6431283370c3e 0x1bf42c4406780d2) (w 0x1a403385a6837b 0x6fe1cd87be80cf 0x19a16cc13706ad 0x1222033c06906f6)))) (q (q (q (w 0x187a19bc6050ca6 0x19e03480670816 0x17b2034c41b0af5 0x17ca19cc0670826) (w 0x52416943578836 0xe001802e86f7 0x1912017c4290d9d 0x1c417843ff8042)) (q (w 0x3e007872a80e3 0x10fa178c2790671 0xd8c28c440b81d2 0x9b4153824c8853) (w 0x117e18283ea88a3 0x2092233c40d10dd 0x1c6c41244f989f2 0x180607087f48a7b))) (q (q (w 0x11fc0bd8135023d 0x17d208fc427084a 0x7643dc4135881a 0x8438787bb0922) (w 0x16f413c83c282f7 0x4d4206857d0787 0x109617884670e92 0x1bf2329c2f50f4d)) (q (w 0x8f4329466b8612 0x19ac2ae465387de 0x1b8e208857a8d57 0x1c6e0c2819710f1) (w 0x89a120c3090481 0x1c7e1f7823d05ea 0x1c3439786ab0115 0x7a4375871b02de)))))) (q (q (q (q (q (w 0x9e42bb878706de 0x158c2b582f1084a 0x194e0c286528d57 0xfca375c4110be5) (w 0xf1c14043f3860a 0x200422b86b70a0a 0xacc335858500da 0x5da1e3c1e906de)) (q (w 0x84c1e6822106f2 0x111413f82d10696 0x48424b86b70a0a 0x6bc22a845708b6) (w 0xacc05b806d1002 0x84e0f4836f0042 0x3dc16987cb08e9 0x1b9a110c0210292))) (q (q (w 0x223c2e085850426 0x17841d683e30442 0x22c0db83dd0bca 0x222a109c2f1078e) (w 0x22c109818b030a 0xbc421285ef078e 0x84e35586eb0bc6 0x88613c84110c31)) (q (w 0x165c0d4848d1071 0x180213fc66b0e3e 0x43c08c83690f92 0x155424685d302f6) (w 0x5dc24884310cb6 0x6dc3f1848b092e 0x5843a281d907ba 0xacc3de827f0116)))) (q (q (q (w 0x84c38d80730042 0x1da435582f1084a 0x1d1407185970612 0x88413f808b02c2) (w 0x1cc15987bd0042 0x1094109871b0d56 0x1b14149410f85e2 0x1eb400d826d0552)) (q (w 0x192428087f1022e 0x152c315863d00e6 0xfec1fc81b901f6 0x13940398149090e) (w 0x1c3c24884310916 0x84c32380fb0e36 0x43c17884250d56 0x5640d485c682f7))) (q (q (w 0x19ac2c580e302f6 0x1aac208864b07c6 0x56608782f1084a 0x134c1a883790fdd) (w 0x147407d86490a02 0x1b840a2814f085a 0xf8c071809d02f6 0x1af42a5863d00e6)) (q (w 0x5dc0bc84110922 0x22c1ee81b702c2 0x1c3c245849702b2 0x1aac087864701f6) (w 0xbc421282130e36 0x11940568462813b 0x46407080e90886 0x152c31e8073090e))))) (q (q (q (q (w 0x6dc0b0817702f2 0x1c3c245849707ba 0xbc438d864701f6 0x171c0d6810c82f7) (w 0x22c04e858b02f6 0x1aac208864b02b2 0x27608784250426 0xbc404e87490dc5)) (q (w 0x43e2088692821b 0x2740acc7490dd5 0xfe43d6417b85e2 0x175c3ff8149090e) (w 0xdfc1f583bb05b6 0x138421886bd0476 0x1c3c07184930922 0x1a4c34c87830b36))) (q (q (w 0x10442ab86610c6e 0x1d2443282090cd6 0x1c6c0868073013a 0x84e178842502f6) (w 0xd4413782710d65 0x7141bc84630a36 0x1c142ab86610d32 0x125c3e986bd0822)) (q (w 0x43c245849101f6 0xf740db81610fc6 0x5ec38d82130116 0x1094086874910ca) (w 0x1f4204ec2f1013a 0x6a41f983ef05ea 0x43e04e855e821b 0x12320bdc4110b75)))) (q (q (q (w 0x1f5c387808b021a 0x6b42c042138e36 0xdfc246881b07e2 0xa841a5835100f6) (w 0xaf4402881d06ba 0x1c7414085b305b6 0x1d242d582b303d2 0x138435e84110b76)) (q (w 0x1cc10984930922 0x10942db810f0b46 0x1c7204ec09d05e2 0x384205410f854e) (w 0x9c633585928443 0xba13fc3970775 0xb2c3fb402f8792 0x1b404942f181a2))) (q (q (w 0x26c0bf43f181c6 0xfce18288768137 0x14e2094c1291039 0x4c10043f987aa) (w 0x102e1ea84508403 0x69a212c40d0cad 0x12c00141a78ec6 0x2ce0d580b28007)) (q (w 0x118a228c5af0ced 0x654243445b8062 0x16006800488c7 0x12e2243c0310975) (w 0xa9437b43c5878a 0xe0068002854b 0xf12006c03110cd 0x6a42c143c584da)))))))) (q (q (q (q (q (q (q (w 0xe241a544b98356 0x3dc27c44bb83da 0x147616d87fe89f3 0x14e601883d10be1) (w 0x174007454b813a 0x441ad405d8196 0xb0c16a40118026 0x158c018809d0ae2)) (q (w 0xc3417d82268027 0x15dc3c3850e8197 0x2742b883010e36 0xb541ec835d0062) (w 0x158c009840d0afa 0xd4403187c48027 0xa3437787d085ab 0xf7422d428d8592))) (q (q (w 0x9061cb82408593 0xf4a17dc1870a1d 0x19da186c3f50822 0x1a6a1adc09d081a) (w 0xd6e1ad83d1081a 0x19ea04bc6c5012d 0x1d9a1e8c2b5055a 0xf021e9c7df0f3e)) (q (w 0xb540b7445b8732 0xb4c23a86ad0a0a 0x3ec2ec86bf0292 0x197c28742d586de) (w 0xb5401c82c301f6 0xab441c859d0606 0xdbc009802101f6 0x109434142d58586)))) (q (q (q (w 0xd6c39f82c305aa 0x4d420686950c9a 0x19a09ac40d0b7a 0x104c2da42d58062) (w 0xf44155864286b7 0x5ca206c3d10c8a 0x1b241aa83fd049e 0x93e0d881fd09ca)) (q (w 0x97621e84d704b9 0x79c12e80e90fe5 0x115425f820f0422 0xab4010836f049e) (w 0x6e40dd81b103fa 0x6ee03d87ec8373 0x5ca127c2c30f69 0x209a06bc17f01ae))) (q (q (w 0xff62e7867b0352 0x1682212c24f0b29 0x35a086c5b5021a 0x17c206bc1b1030a) (w 0x17942a285eb0372 0x164226bc5a30bde 0x84156866b1072 0x19e2d8866d00ce)) (q (w 0x155603587cf08e9 0x8433e859305a6 0x16340dc85988b5f 0xf4c39a806b0b2e) (w 0x6e601085af055a 0x6e41e9c24f0b69 0xfec3b880670ec6 0x135c04e81d303aa))))) (q (q (q (q (w 0x35c209841107ee 0x19c407d80668373 0x1dec0d4854c80cf 0xab4035873501f6) (w 0x8403383fd084a 0x135c0dc810d0166 0x75420884130362 0x2ce06b83f7013a)) (q (w 0x2cc320824f0c89 0x2ce20983f7013a 0x35e15d87b50665 0x19ac08b85550b21) (w 0x19bc07d836f0042 0x2742f486710b62 0xfdc0e881d301ae 0x43605983f50826))) (q (q (w 0xc404e80d70c81 0xfd4059810d0bc6 0x4d400981b70116 0x17a403386408167) (w 0xfd42d2809d0b62 0x35e209879c80cf 0x1cd2086c067049e 0x8407d81b780d6)) (q (w 0x17b434385950636 0x1e9420684130b6a 0x93c0868279034e 0x104c322410d80ce) (w 0x19e033824f021a 0x436186809d0ce9 0x69e0a4872505a5 0x6e61fa85a50671)))) (q (q (q (w 0xbea086c4110219 0x10442f986930f06 0xdc408682c30602 0xbea086c0d702f6) (w 0x19f42f580fb06de 0x93e447858482f7 0x25a17dc0fb0e19 0x4ac0a781d90032)) (q (w 0x11742188177022e 0x122c2498491092e 0x3ec1b782fb055a 0x1944317847902c2) (w 0x842f486710cda 0x223405c81ae8033 0x17bc29883ef034e 0x1bbc11340978602))) (q (q (w 0x1b6403187448173 0x8404b818702c2 0xb0c180817b055a 0xfd42d2809d0032) (w 0x1ec417d409787ba 0x205a095c0fb06de 0xc0404b80dd102a 0xf7403380190586)) (q (w 0x4341fa85a5013a 0x20e40a483128033 0x17b434380fb0256 0x8400c840d0826) (w 0xcd41e94019821a 0x27400c85b106b6 0x143a00cc3f50b4a 0x191416183010a02)))))) (q (q (q (q (q (w 0x19040c380fb0826 0x642d585e30c8e 0x19c04585a5013a 0x2cc09a801307ea) (w 0x19e38d86528033 0x35c00c83751009 0x1904018809c812f 0xf1c2f4410d8bc6)) (q (w 0x6a4228417b8bde 0x164407181a70b9a 0x5ec018809d0ce2 0x841f1866b00ce) (w 0x17c167850680cf 0x1c140bc835106f2 0x122c24884970d7a 0x11e40b084d30592))) (q (q (w 0x194433980fb05f6 0xf7433885e90a9e 0x4d408680670116 0x2743da80130166) (w 0x4a41ae83230a72 0xeb400c82bd100a 0x272009c135012e 0x17e209866f0b96)) (q (w 0x1ef42f640678026 0x19a04bc6870cde 0x641fa80130666 0x2743da85b08027) (w 0xd6c15e85a30062 0x4e00981350032 0x1f5a00cc6c51015 0x1b12033c26d056e)))) (q (q (q (w 0x56400940b3803a 0x4c3a48466821b 0x19d42a38692826b 0x6143a488650f06) (w 0x4d40868031013a 0x2762088013058e 0x6e2086c4190bd9 0xdcc06b4159813a)) (q (w 0xb141ec809d0026 0x1e720acc01302b2 0x4c0ac852b06e6 0x208204ec413013a) (w 0x10ea0acc1990f86 0x3ec0b74135826a 0x69e0fa822682f7 0x104433a41b9850a))) (q (q (w 0x4c3a488270a96 0x17c04ec135013a 0x17c3c880d680bf 0xfba009c09d0026) (w 0x1d4301405f9106 0x2760cb85f480eb 0x27206bc1610f15 0x404304409d833e)) (q (w 0x1774120870f0b86 0x173a09ac60d0b0e 0x1c220cfc5d10dfe 0x7d603d8407062e) (w 0x2d60c182d70169 0xca420f4241880e 0x195215bc407080a 0xada164c2450d76))))) (q (q (q (q (w 0x18b42d942cf8092 0x33c416430d8bd6 0xda43fc43138192 0x9ac11f85a303c6) (w 0x1e9c2c28035060e 0x17ac0fe82b70f1a 0x17ba01ac5f10dfe 0x111401a837f0e6e)) (q (w 0x102c27384e90a0a 0x17c201ac8030bc6 0x1ec226431b87aa 0xcce1b685ee8647) (w 0x2dc18380f10069 0x1bfc2f582a9056e 0x7f401285e2806b 0x161403682ef0e7a))) (q (q (w 0x81c3d383d5006a 0x17ac18b82a90be2 0xd63c686ff080e 0x4260fe83d50211) (w 0xd620b80350be5 0x9418643398362 0x1bfc1adc20704f2 0x326064812686e3)) (q (w 0x1eca069c0d30625 0xaa414786f30f3e 0x77c38381e0824f 0x91c16441df8062) (w 0x1bfc1b88680848f 0xde6226808a86e3 0xde406bc3db01ad 0xaa4136882d00f6)))) (q (q (q (w 0xc5c018807303aa 0xce420b8371080e 0x1d2432443398362 0xde62dc86990e32) (w 0x1c3a1e3c3390219 0xf7607a87010906 0xfde1b980970c89 0x996132815d08b5)) (q (w 0x1a1a1fdc0c90939 0x1c3c24886bd100e 0xfdc132819f01ea 0x1a2419582270b6a) (w 0x9e443a8407065e 0x106433d81990362 0x99620b8339078e 0xc5c0ea83231059))) (q (q (w 0xaa413681b1080e 0x181c039803104ca 0x35c19c83c70832 0x9b41e3803100e6) (w 0x87c34e426584ca 0x5ec13383730922 0x9e434b85bf067a 0x87e15e80730026)) (q (w 0x1d5410f84170d41 0x17dc20c868f07c6 0x4c342801304ca 0x1d7c268432f84ca) (w 0x124c39a84e1002a 0x3ec163826706e6 0x75434b833d02f6 0xf8c3aa82790b7e))))))) (q (q (q (q (q (w 0x17dc20c868f00e6 0x4c13282a904da 0x996132832f10e2 0x99e2c282af0bdd) (w 0x80a157c2e90175 0x9942fa42038656 0x1674183868c865f 0x168c18882668673)) (q (w 0xe5441983eb0bc6 0x17cc203832b0f4e 0x106c0d886ff0bda 0xcbc0d886ff0bda) (w 0x89c1ca845e84cf 0x99c2f543c78f1a 0xc5c26a882c84cf 0x21c0b943fd880e))) (q (q (w 0x104611e8226881b 0x102a209c3ef0f12 0x17c42f185a30212 0x42615482790e92) (w 0x17c400a85251081 0x3dc2f182c70432 0x8dc2d1833309f2 0x5342f7839d0dde)) (q (w 0xfac0d6888d06fe 0xcce2f983090df2 0x1b4368831b1059 0xccc2c280e30637) (w 0xaa4136828f0212 0xcbc0d88407062e 0xc441f5410984ce 0x1414214441f872a)))) (q (q (q (w 0xfac273837f0bde 0x1e9c1ea82fd0e12 0x17cc447841f0be2 0xc5c15486d10836) (w 0x168c2f681b1080e 0xbf6133832f0212 0x3b417e831b0b09 0x101c18b81090bda)) (q (w 0x99c154826d0362 0xac415486dc8213 0x18fc14c817284cf 0x1a0c36e841b080e) (w 0x1a5214cc2650362 0x7541fe42fd82f6 0x1cc018829904da 0x6c413282670212))) (q (q (w 0xa660d5877e84cf 0x19fa043c0870899 0x9c218dc67d10aa 0x6ac20842718dfe) (w 0x9c43d2867b0406 0x862101c0e301da 0x1cd411b82c7002a 0x1bbc07a83eb061a)) (q (w 0x61411385b3060a 0x9c637f878d0826 0x8dc07980530431 0xa8c1f5830d04be) (w 0x89c13883050dde 0x1bfc3c68329033e 0x6a40d58407066a 0x3d43dd40538826))))) (q (q (q (q (w 0x20cc2da864504bf 0x1a1c42a868884e3 0x1c3c197c4910d7a 0x67c138868b0eca) (w 0x14c20981a9030a 0x9e408480730406 0x1c8a138c1b104ce 0xb6c37484570646)) (q (w 0x1cc113839507d6 0x101c1958413030a 0x97c12d43fd8562 0x13c22984c70b76) (w 0x1c8c04c833b0106 0x1ba422b84fd0192 0x1cc2cd82e90ad2 0x6141018407062e))) (q (q (w 0xff415884130356 0x6c4084826704e2 0x175a041c2710836 0x89a064c1a90836) (w 0xff406480830452 0x104c203832b04e2 0x20e0d8810904ce 0x1ba422b84d50e45)) (q (w 0x20f433d859305d2 0x6140d580530106 0x6c413c82030826 0x14e133810900e6) (w 0x20e41983ff0b69 0x8a418880030e05 0x5340d780c9816e 0x22c0c381210eca)))) (q (q (q (w 0x12c00742038cb2 0xfac16d8569017a 0x67c0d6839b0b2a 0x20c34582270406) (w 0x61c03980930132 0x1214249843308ba 0x196404587d70922 0x1bfc203832b0822)) (q (w 0x1d2c00d84468107 0x21ac343868b0d12 0x19141ae88330b6a 0x20c15182b307b2) (w 0xc437f85530cb2 0x122c3648405073e 0x22c3eb84910862 0xc141cd83ea8107))) (w 0x89c18d85cf033f 0x20c33d83710f1a 0x22c3eb84910d7a 0x107)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,247610980104290664207699984388),(1,23576857594766550171230217),(2,462798642244627895361276308359814018441225),(5,217903139613398485610763853829),(6,4612055349334920044580),(7,25994783020972103023345680),(8,1612353544764841991),(9,1040449),(12,255925562459825029370375648262215037293706035597459460),(17,193140408490553001469529890820),(18,132506252288198),(21,9866139701226494640779349021149481066978768789510),(22,257522056795314166893839196185),(23,3791295484243229327861710183860627337149382676),(24,974901),(26,631417429123223007786288185369),(28,12550774941),(30,13540261456164526620678),(32,16980353181),(34,1148541614467752134),(35,11678236816),(41,77075920470072478820458521),(44,1085498367919587473),(46,3173191286739557343248),(47,16980287676),(48,124824616366432827151122451),(51,250090185208498724755682533401),(52,131947905425432),(56,84628054382809525573066757),(58,11363577191111095255069),(65,23295503647874384740838136145376394168534432989209),(67,140202095370398),(69,1523770),(75,8265096160924339085337),(77,104466222637083),(78,138542827675677),(80,1080987064260624449),(86,10404346509172259651611),(87,47193313638443078578501493526236381196),(88,102814873813036),(89,1764762776229155231570335522430980),(90,122608298713244),(92,16980328645),(97,1148557008301646037),(98,66499000599488434212601996),(99,102762421292397422382063641),(100,3345456179599569384388407018324754535750549513),(101,14832803997),(102,212522434585259103273066868442397856799337966311882756),(104,84628312650750550461325332),(105,292180448849484065349640069140),(106,126940679326662691903455254),(107,4612217488267354218516),(109,11806776430441095626784),(111,703177749821822150881258446868),(127,8052879209406021859830113964859398),(131,161635054764071),(132,9408222319298554003481),(134,123153691451444),(135,12544240881519320178708),(143,234973840418213119626451051676680377708972954439696388),(147,4353823461293957480455),(148,16175079623),(149,250085953230197253612597747720),(151,13208400238713585934383),(154,51180409844478221840900545905105797145),(165,89464347776934416151093256),(171,2271823009066154195719340926566406),(172,138546854240317),(173,132503030833310),(178,16783288447400322568032357254172934152),(182,762647535731209033245463379988),(189,11363649245956354154516),(192,1085497265119142045),(196,102266124640317),(197,85766269542459),(207,139103322087597),(209,138550008324149),(211,119861063262405),(219,217895582757038166813796671496),(220,990911779286196425),(221,118761685843991),(222,1139531664553672732),(223,1139541012483776576),(225,14499618272979467206722),(226,32644797613770723155132457),(228,140200551866512),(229,1139527264494059564),(235,1139527259594784796),(239,64076536823825805123018805),(240,1531340427444641845),(245,13134550210372683866117),(248,11953868503918762827780),(249,13208765037980454551655),(250,846828062902643397071343378517),(251,118761551626388),(252,16980279493),(253,9372085521654668328988),(255,179226167279687),(256,3763460089245669244944),(258,1638599),(259,1753287),(265,762647537059302549508470407193),(266,8597196170325097242784),(268,7969957324525483360392),(270,120960709206164),(271,5152328794436469677091395870302233),(272,118477608307068424572575750),(274,89464348038147043567673352),(275,1786060),(278,11363487112521276825641),(279,12544182333624451440660),(285,13134568225872584024105),(286,16980222140),(288,140200484757660),(291,12618536781614682906703),(293,3763487097099068358672),(294,846786653983331405525146026057),(295,1139472281865912348),(296,9335047913369357680668),(300,812120101421584147896101642248),(302,2271867584580155762065474714730502),(306,562996687028084761),(307,9408974431431575461913),(317,9298208420038216753177),(318,102762089264516544363667481),(319,139104395681965),(326,9335065929974742679592),(332,140204712616093),(338,12544222867120810532893),(343,703179261901438377002587602964),(347,1148550411231674512),(356,103371053314990781107970127),(357,12544213862120780636180),(358,473729549459023703516738106775474431811604),(359,1148550411231674385),(360,1022641234502095135462077472788),(361,89464237222574612355031048),(362,123159530430517),(364,108203214782563847118512175),(366,12544222869320035377172),(371,108208269226468840554881094),(376,31060032041904991241058490585123943496039901855760),(381,11363649248705535975465),(382,93096585827818938766270484),(390,963886881912307737),(393,2393557092557860895837930133856276),(396,2150175607069896720337866078683142),(398,76170443761607706560110613),(399,8032096675049588280127517135863814),(400,12913288357932669026334),(401,17114292247),(407,11401096705997883744301),(408,1008928926708973726),(409,5132043908952702866688920024154137),(411,16911933493),(412,9298154421375527026716),(414,9371900862525073694745),(419,139104395567261),(425,107598382910851808959569961),(427,131947905425460),(428,267426182052122370021991555097),(429,8892344071097678471193),(434,812122821726039217393512292360),(444,693314428209696363238910009364),(445,89464237222583958203867144),(446,15790962426730303545386),(448,76170148613695380381835289),(457,67103352936923744443220052),(464,108203214796076295335501894),(465,18777597010780121137229795922674761732),(467,13503584177088541573166),(469,16108085422),(475,963880278265896985),(476,9335119975916365914224),(477,139104060137645),(481,9298059801250513723417),(482,3991987215448883050388356253235813164773326852),(483,1148557009375469758),(487,1860053724232826930),(488,1008923970248450073),(489,1139527817135652904),(494,2190710706648317337175127306346521),(500,485943991625280423275564397174210769158166),(504,84628054382822719511273494),(505,1139534415615197212),(507,72846377823442627633422361),(508,13208332683068834390054),(509,381137188077429874314175000337310095114246),(517,12618036868861838139465),(518,14362853534),(521,140204712640700),(527,139104395829405),(528,224496517633718386492145986908729745885438107503951876),(529,1769950938648330244),(531,1787965337157812228),(532,13134568225872583958569),(533,14610172612439680614406),(534,15089787958356128956422),(535,3449141),(536,3481897),(537,3514653),(538,3547417),(539,35187929194533),(540,139103053717568),(542,14351918195407746891782),(543,14462598659850004201478),(544,129660319644891343849947155),(545,14794640053176776130566),(547,3991994022093162792972664185696610467493052422),(548,3481959),(549,3481969),(550,17114292374),(551,405371247342608407),(556,3449113),(558,3514649),(560,3219739),(561,19647332203718386087362580),(564,52174673511384794779422826246334283799),(565,3547421),(566,3514697),(567,1139532212229275676),(571,3449129),(574,11363464594522804396052),(576,3416365),(578,3481901),(579,4426847663431827152859296288798526997734146052),(580,138550947848245),(582,11543158821),(583,12544177830023884120084),(586,3547445),(587,3383611),(590,311984466277949301900057903110),(591,85765464039452),(596,13171506753864769265734),(597,3187015),(599,3219781),(600,3252549),(601,3318085),(602,119687825596956837415600194),(603,3187055),(604,1139514622123278364),(605,13134590744420476952653),(606,2793753),(609,3449161),(610,3514711),(612,2695465),(613,1139541012483276900),(614,16980082845),(615,14610298737421724516418),(616,102761941677051505598177305),(617,32644797613773472336879657),(618,1556503),(620,17114292378),(621,148568824309665229064995241992),(622,3837305613436584140808),(623,1135023659967553589),(624,3514709),(626,3383639),(629,12949965645805820968966),(631,1139531116745236680),(632,1697280615260256075780),(634,1139472282671358005),(639,3514721),(640,13422633061),(642,3416421),(644,309517654655852345188011106340),(647,544758907138607916221928480804),(649,13134590744420476624937),(652,13134568226422339772457),(653,13134550210373489074181),(654,12544781313474604245012),(655,99136086609449551411879961),(657,1135028610454421532),(659,812120101421584147896101838865),(660,12138353934861957513224),(661,15571017929),(662,11400484168065083408392),(663,11363577188362316300313),(665,1139541012483276844),(666,131949784776769),(667,1387177408666705940),(669,16979959965),(670,2292169807268880593187878209880089),(671,124824948407826153923051539),(692,3394597273063037247507),(695,217897094172643673221468725256),(711,119860458913820),(722,17047404663),(755,13134590746619499847716),(765,25390246441303524050518020),(766,11363649242107258019859),(770,138548934582325),(799,1135025867782586480),(814,138544975192088),(815,138550947881021),(817,11400380605617169367072),(819,138553096503420),(821,139103321940125),(850,139102516519069),(851,140203907334319),(852,123706736386205),(854,3416373),(855,139104060448981),(856,262470492037476332790507159556),(858,15571099861),(859,3416405),(860,1148522921024913564),(861,103367511432038939215175750),(862,3481957),(863,138550008356925),(864,1391671665465532452),(865,9408740302525538148403),(866,215425143324316050159313223684),(867,11843278096073809510408),(868,3383655),(869,8892344075504718184593),(870,15101305045),(871,12544339963460102823956),(873,123709889511452),(874,1139534415280119956),(875,139102516641949),(877,1013428677709635732),(879,2150158270771006118235229424582662),(882,15347983837391013412896),(883,139104395690157),(884,126033911292098154500366356),(886,1008916273667153945),(887,16980222149),(888,16979435613),(889,12618536781614682906631),(890,122060220833990),(892,139103321948317),(893,16175005897),(894,139102986395805),(895,140202833797310),(896,90673421260580225223573545),(900,103367511432038939215175702),(901,13134581738870691110980),(903,11363577188362316185625),(904,89464679944432381115793433),(905,1387141124380270633),(906,2629913),(907,841892317396766186440424194068),(908,84627943648301887787311124),(909,1139534405145436213),(912,102762421346442267177754644),(913,84628386424216047893815318),(915,6346382558636177530924),(916,140203840487615),(918,2109588490735310581555671108599816),(919,116551789551637),(920,99139185693987378546917384),(921,108203214782563847118708809),(922,217895582757038166813528195080),(923,13134568225872584286281),(924,102763306790158905553362969),(925,126033652970117782307250201),(926,292182262422707962826025648148),(928,1387144423317872660),(929,1764750392899273866692372199555092),(930,217895582757101217208311382024),(931,15571099849),(932,16175079625),(933,89464680070535919931039752),(934,240186059693377558900690329608),(935,138554572021825),(936,148568824826174063128862687240),(937,1139543212782469172),(939,227807566732857313112256561172),(940,2941225),(941,17114603735),(942,103669226351082535891025928),(944,17114579131),(945,139102516633757),(946,1008859096646262821),(949,17114325136),(950,702608274670944277),(951,15237582626913455136821),(952,3557138469),(953,37178453918299658996064292),(954,103371385505016089722675282),(955,13134550210373489336356),(956,1144053406190772350),(957,94561557094437),(958,1144053406123663486),(959,17114300603),(960,140200283316381),(961,16107044901),(962,1777863),(963,3557072920),(964,140202565394622),(966,140202833830078),(967,16980082781),(968,16174981321),(969,1148541614803312800),(971,1144052852273717313),(976,2393564522011485351053421281722388),(977,11843246591220134420505),(978,1008892082800304153),(979,14631403572),(980,257522056795260124798828969992),(981,1139531666501050568),(985,1261056275853246471),(986,1139534415280120008),(987,9335119958324179501084),(989,210471871788570615883090886681),(990,3726625148993387438105),(992,881490083615948128473408380981),(995,13134590746069945851940),(996,218259903594535),(998,309511609325692414002767011862),(1000,14631403560),(1003,11363577191111498047513),(1004,1531272257522393108),(1006,14647165196274395291652),(1008,84628054292737532555853841),(1009,11363577188362718978073),(1010,1139541005369638956),(1011,1139541012483776624),(1012,8892344075504718553248),(1016,89464348029139843910148101),(1021,10920972448372451778596),(1022,68726322339893),(1023,12544200349122673451028),(1024,84627943648315082530856985),(1026,15571099863),(1027,13134644787066249257001),(1028,102763306745121806009704468),(1030,32039744327098153717252100),(1031,13134563722822712401961),(1032,9408852907919050186912),(1033,8892344074404938490016),(1036,140202833797318),(1039,138542827675707),(1041,89464680070535919931039782),(1042,89464679944441726964629529),(1045,2393596711475411656332545492664390),(1046,2393557092557860895820887300947988),(1047,12581062297227146592281),(1048,89464680079549715785760804),(1049,16174997705),(1050,1139540462392418461),(1051,11363487112520941248532),(1052,26598766346961997491544072),(1053,1924881752448672614255098183005977527084704378400391954438),(1055,1008923970248548377),(1056,13134590746619634556964),(1057,954857686586523697),(1058,963864885841281073),(1059,107602662596013156861739044),(1061,140202095370391),(1062,1008901434823671866),(1063,15033409649),(1064,17114710203),(1065,108203214751036998446268454),(1066,13134590743870720876589),(1067,13134568225872584187940),(1068,1144009423645032506),(1069,119860459044908),(1070,139104060399829),(1071,29319661241962540181110813),(1072,9372085521659903320190),(1073,1607818055877165076),(1074,1966185),(1076,900814489178906668),(1077,1080987062314213425),(1078,131945757835313),(1080,17047617661),(1081,6845440037),(1085,138545310703669),(1086,13134550210373489033221),(1088,1144046255203950657),(1089,16980353237),(1090,16980476117),(1091,1139532215451099188),(1092,13134982559787081072676),(1094,1139514620110077996),(1097,14362271784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2134030,get4 s2134030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2134030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132c08081d30191 0x107c188866107d6 0x6cc0c38121035e 0x13c00740c9836a) (w 0x13e2b4833b0486 0xcac11380c90a65 0x52409240c98116 0x195400185b30ee2)) (q (w 0x106c3db80c90b9e 0xb941f783eb06fe 0x1c8c02782db05d2 0xc5c04182b10e9a) (w 0x61c0d88267080e 0x11740b081b50366 0x1244242849309fe 0x424029808b0fae))) (q (q (w 0x10cc057404f83aa 0xa407f84610926 0x70424e849b0932 0x524011402980e6) (w 0x4040004023809a 0x2dc0018023024a 0x60c38121035e 0x171c11b82c70431)) (q (w 0x67c113402390b6 0x1a2a011c78d0046 0x1f841cb8201108e 0x8c2da85d1000a) (w 0x78c105837f0002 0x123c11783ef07d6 0xb6c00a82910592 0x117427084850d7a)))) (q (q (q (w 0x1d5c005874509ca 0x58424584930922 0x22c0c381b30fae 0x20b403d807f089a) (w 0xc41898127051e 0xc5c13681df00e6 0xaa40d88267080e 0x8e13c8109009e)) (q (w 0x8a029c84b0899 0x1edc2d0402383aa 0x4362801b0836 0xfbc1f5820b06fe) (w 0xb9414882c9091e 0x1394270848505b6 0x1d5c005874510be 0x58424584930922))) (q (q (w 0x22c0c381b30fae 0x3b43d0807f00a6 0x49c18981df0046 0x13c147826d0552) (w 0x1cc1338407062e 0x6c413c81090062 0x2f4025805c8047 0x10d423583f10176)) (q (w 0x10d404c806d01c6 0x5f4308404f80da 0x332041c185030e 0x215425d804b026e) (w 0x2f43a587f11046 0x124421984310d7a 0x1a5c34e817b0926 0x156c16d81fb01c6))))) (q (q (q (q (w 0x20141ae80730cd2 0x87c35085bf02a2 0x1a142fb80830d1e 0x4c0d882650d46) (w 0x11741fd40af8046 0x20e409984930036 0x3d401583dd0e1e 0x8c31d86690ab6)) (q (w 0x1a72015c0730026 0x326308869709a6 0x16fc13286a30352 0x3fe1bf80130046) (w 0x1af434b88550d39 0x176c07a870f0922 0x2bc1f783eb01fe 0x1a3c10f86a10b7e))) (q (q (w 0x1a8c34285f70106 0x4c0d8802304ca 0x2be419833c8107 0x9e42fb80831102) (w 0x20e01180130d0a 0x3fe071806d0175 0x1d5a084c31110c1 0x1844039819f82c2)) (q (w 0xfac0d582db0bee 0x99401186a307da 0x20c154826d0026 0x1fc05980008383) (w 0x7543a2800b0126 0x138424284d1045e 0x584249849108ba 0x18442ed81b30fae)))) (q (q (q (w 0x34c3bc81ab035a 0x156c2fb85a500e6 0x994351863b0cd2 0x20c154826d051e) (w 0x4c2cf81c106fe 0x3d42df40018046 0x184438783bb0bb6 0x1d5c2718161092a)) (q (w 0xfac16d85f704fa 0x9b413280230d46 0x1b400980830552 0x26c07f400b8002) (w 0x138c0b0846b0c22 0xfbc16d827d0eae 0x9b413286a30362 0x403680830552))) (q (q (w 0x26e01180130bee 0x4cc17185690051 0x19a42ad83dd0056 0xaa400980230c76) (w 0x74c2df808301c6 0x1a8c30881a90bb6 0x34c005837f04ca 0x9b4154828f0b4a)) (q (w 0x20c00085f700da 0xa604d80130046 0x1a842df80050bcd 0xe5c27086bd0d2e) (w 0x6bc24984910e8a 0x5d40d987d702c2 0x1694069809b0052 0x19a4005837f0bee)))))) (q (q (q (q (q (w 0x4c13280230d46 0x20c154826d051e 0x403680e3016e 0xc1c3f4400183a2) (w 0x1b2c17b8227000b 0x14a4107400b8d52 0xa620c80a08047 0x101c1d4800b0391)) (q (w 0xb6c1a2400b8806 0xc5c04482530ffe 0x7f420582950422 0xae06e826d07aa) (w 0x144a041c6c703b5 0x83404c409b86ce 0x10d439d844906aa 0x13b427384e9073e))) (q (q (w 0xc5c19f86bb077e 0x1cc3eb808b0016 0x2861ec81fd0566 0x834190812f09d5) (w 0x26424782cb003a 0x1b2422e84e10816 0x1cc245849309ca 0x34420540d38566)) (q (w 0x124c06984e508ba 0x98c11340d18916 0x34e1a18349064a 0x97207fc0f10ed5) (w 0x4ce107821103ca 0xd6a0e0c2790619 0x13720e8c1291032 0x18d42d483690042)))) (q (q (q (w 0x101c3ba817283a7 0x79604581df838e 0x1704019802700b5 0x9e2d181410292) (w 0x130408a81050265 0xb2a02dc36908ea 0x102c14a83210112 0x10b425f84fb09ca)) (q (w 0x7f413682b30266 0x11b4015408987aa 0x454239847b09ca 0x16c35b8089020a) (w 0xacc19a801301c2 0x16e0fe83690042 0x130c14a80810265 0x1284252810509ca))) (q (q (w 0x9c02d81db0106 0x1dac354804904d6 0xda40fe83d5039a 0xd4159802104da) (w 0x178c2d185eb0be2 0x42c285e50a8a 0x602013c3ad066a 0x71c24684050766)) (q (w 0x1c3c3eb80a10116 0x76c0a080d10062 0xaa419a80010026 0xd60188073024e) (w 0x1f44365876b0f19 0x162c080050da6 0x1cf41f283590b6d 0xd406e8005062e))))) (q (q (q (q (w 0x16b42dc858103fa 0xaa413680730062 0x10141cf837c800b 0xf940e3811d099e) (w 0x11fc123822f05c2 0x139435b86e90116 0xf2c0b08163084e 0x3e422a845708ba)) (q (w 0x1c642318745028a 0xc400081db0f76 0x91a01ac02100e6 0x7f402d82430eba) (w 0x3a401082a906d2 0x1ef401a81d90d22 0x9b41d681d3000a 0x1cc0e081270552))) (q (q (w 0x4a440c80270062 0x1c436240058e92 0x53c03982a90126 0x5ec3234035828a) (w 0xd422b80498d5a 0x18ac039800103b6 0x2c045405b8c7a 0x1f7427b400b8fae)) (q (w 0xb2c1f283210476 0x1af4268827d045e 0x2c249849109c2 0x23400b8709062e) (w 0x1cc01883350026 0x2e07082a904da 0x5e29786c302e5 0x9f41f2823b0c8d)))) (q (q (q (w 0x124c24884e10d7a 0x2c04a807b002e 0x9b403984e708ae 0x1d242d586490552) (w 0x162c2d5805b0092 0x9c0e08073000a 0x163a481291032 0x22c0e381f502e5)) (q (w 0x128c27286ad0fae 0x70415480050942 0x1d2440c80270062 0x105c2f940058252) (w 0xc9c10a88188017 0x1bfa013c2bd100a 0x1a0401380f10ed6 0x1af411d83e50ffe))) (q (q (w 0x5ec249849109c2 0x166c34c85bb0d26 0x140058073082e 0x9e420c8096800b) (w 0x1ab40bd86868093 0x22c27281de80b7 0x5ec07d800d0916 0xafc33d826d0d0e)) (q (w 0x1cc01880490c8a 0x9e41fb83d90546 0x3608684190b6a 0xa2024c05b0945) (w 0x16f2002c005001a 0xf0a006c2790702 0x138401540298e92 0x122c24984e508da))))))) (q (q (q (q (q (q (w 0x16e13c83808057 0x2341e28293088d 0x4141d782f101c2 0x1d2c1a687c703b6) (w 0x1af425287e10222 0x1b2422e84e10862 0x10bc0f681ef09ca 0xb424584930922)) (q (w 0x219434d817b01f6 0x1564000800d0d2a 0x54401886390cca 0xa434f80730b7a) (w 0x374331817a801b 0xaa434180270d2a 0x1a7c2de8151001a 0x17d403980010052))) (q (q (w 0x9e03982fc801b 0x1c40ed81450d89 0x117425287230fc2 0x1a0c0138493085e) (w 0x16f402d864d1066 0x1cc31c86650002 0x1a343a782b101da 0x1600285f5001a)) (q (w 0xd12006c41b0b35 0x100c1d483b50d52 0xfac20f87a7064a 0x26c2f840278612) (w 0x128c28285a30bde 0x1be444680270be6 0x3743c983328053 0xc24000802903b6)))) (q (q (q (w 0x223401385f3029a 0x9e2c280050df2 0xdfc2f784290be1 0x76c251850507d6) (w 0x221c2d180010292 0x142f9841f049e 0x9c2f680ed0b0a 0x9e01385ed0836)) (q (w 0x1b2a014c7d70269 0xf1c3b5832501e2 0xb6184841f044e 0xbe1ef83e1005d) (w 0x3fc3c9405b879e 0x16a041c3090dfe 0xaa402d4089848e 0x18dc330868104da))) (q (q (w 0x22c0b08083005a 0xa4245849309c2 0x9c039803107c6 0xa6002866b066a) (w 0x13cc05682cd0ead 0x5e408c844308ca 0xb60b0802f02ee 0xd742d9848d022d)) (q (w 0xb4151808f07b2 0x21140ed80e101d2 0x154432a86310b9e 0x1cc00283e30002) (w 0x13842458497066a 0x129424884310926 0xbe01387d7085e 0x9b415481e10111))))) (q (q (q (q (w 0x13942708083005e 0x1f5c0b0848b0926 0x19ac0d680290116 0x141f182790df2) (w 0xcd401380730062 0x162c3de85968053 0x9c2cd87490b02 0x15c1a0402f8052)) (q (w 0xc9c15e87930ed6 0x1ca43c6405b8dfe 0x6bc1cd858f064a 0xfbc1f5805b00a6) (w 0xa401783ad07e6 0x1ef42da4029800a 0x16aa017c6870c8a 0x21a423185b7018e))) (q (q (w 0x113c0bc83c909a2 0xbc076872305ba 0xa3c03980011066 0x1174245849702c2) (w 0x16e3eb849309c2 0x1a2c07684630b75 0x1cc000805b0bae 0x1bb4419868a80b7)) (q (w 0x16c04540838562 0x20c1f786fd035a 0x2260e3841280b7 0x174407080e90059) (w 0x24c32c868b068e 0x9bc0bc844f0e46 0x78416d87570d9e 0xa3c041805b0f66)))) (q (q (q (w 0x1cc1f1800104f2 0x1174245849702c2 0x16e3eb849309c2 0x1f8423180e10059) (w 0x1cc00085d10b6a 0x78422e848b092e 0x9e43eb849309c2 0x173c23185b28107)) (q (w 0x50c0a285a0811b 0x1fc040822f1076 0x76c026808d04da 0x3b4391874d05ba) (w 0x58403980010106 0x10bc252845d092e 0x139401882470de6 0x138441f81e10916))) (q (q (w 0x20e13c87d70926 0x6b41f683b907dd 0xf8c045805b0106 0x1414c8029004e) (w 0xd7408b85b480b7 0xb4151808f07b2 0x5340ed80e101d2 0x122c24b80730eca)) (q (w 0x1244218849309c2 0x106c2a986590c66 0x43eb842f094a 0xb429d85d0805b) (w 0xa6402d808b0836 0xa4013800507c6 0x125c2348722805b 0x115c1e4826f04da)))))) (q (q (q (q (q (w 0x58437487570916 0xfac2c382db0fae 0x160c37383970972 0xac4039858108c6) (w 0x16543d2800d0002 0x9c0028029005a 0x9e20c85b4800b 0xa60ed87151001)) (q (w 0xada016c1f90435 0x105c2de405b8ed6 0x54401440838b76 0x198a014c0e30002) (w 0x1a0433e817b02a2 0x2363ad85eb0b66 0x1b4071800103a2 0x139c0f2408f800a))) (q (q (w 0x16f417786e9033e 0x202204bc26d0b46 0x5c2f1409b80da 0xde41ea80971002) (w 0x1ec2718495086a 0x1b407187cd0136 0xeb4047826d000a 0xe042fa40178e92)) (q (w 0x9e400b85bd0c9a 0x19c2db40178e92 0x43c2f740678b46 0x115c35686b70fae) (w 0x19e03680671002 0x25e26986f1033d 0x19242d586470bc6 0x5c029808b00ce)))) (q (q (q (w 0xa3c002806d0e92 0x10fa00bc08f04da 0x70c0408155028e 0x12941ef83f103b6) (w 0x124c21783cf08ba 0x58417182ed0916 0x115c35b809a8143 0xa601488010d3e)) (q (w 0xa432584170c99 0x198c3eb40298106 0x26c3c1882e8107 0x23c002800b082e) (w 0x9ec3a3400b802e 0x5c04780050052 0x25c349400b8016 0xa62f986990b76))) (q (q (w 0x224c10980a1033d 0x150c2d685a90b46 0xa3c03680e30002 0xe8c1d8409784da) (w 0xfac10c837f04a6 0x20403f8015058e 0x1c42f182db03c6 0x1ecc1f880990fc2)) (q (w 0x1ffc247822f05a2 0x116422587d70fb2 0x129425386ad0d6e 0x5440ed84a10946) (w 0x22c0338029012e 0x5c432800b00a6 0x4047828f04da 0x2e002806d01c6))))) (q (q (q (q (w 0x4a43a488190c85 0x1b40718001011a 0x2c15482b3000a 0x4bc02784e28017) (w 0xa601785ec802f 0x16dc3908501002d 0x16b42d185b90062 0xa3c03680e31002)) (q (w 0x115c28882e91066 0x124c21982ae802f 0x514387802f80ba 0x178c2d5863d0216) (w 0xfc404c804d002e 0xa3c03680e308ae 0x7a42f740179066 0x1adc37482810bc6))) (q (q (w 0xba4419806d002e 0x178c40085a2802f 0x128c25286e908b2 0xa4174801703b6) (w 0x38c00088330dda 0x5e005800500da 0x16d4435804903b5 0x1b407180010bda)) (q (w 0xa600b800b000a 0x12625186e906ad 0x514387802f07e1 0x16ec3c18457029e) (w 0x21b420d86e90cc2 0x1b4071800103b6 0x1b402482e90562 0xa417482b1051e)))) (q (q (q (w 0xd200bc005002e 0xa6071809b097a 0x22c017c2db033d 0xd61cb805307d6) (w 0xbbc01486e90dc9 0x118c2e880350d1a 0x17b433d85b504da 0x38c00086330cb2)) (q (w 0x5c41f800500da 0x19c2f140298016 0x14c136808b033e 0xba441f806d061a) (w 0x2c13c8017000a 0x1e9c3b58788806b 0xfac1e0823504d2 0x5040a485c1072e))) (q (q (w 0x1243d181da8093 0x17ac2d185f504da 0x106400280e30002 0xd601a8373002e) (w 0x10cc0a280df001d 0x1f5c13684930b66 0x134029808b033e 0x76c12383f10132)) (q (w 0x15a425184e708ae 0xba401a80310dd2 0x1403680e30002 0xa40058017107e) (w 0x17b44358082801f 0x22c1ab80298002 0x2c007801700a6 0x1a0201ac00501c6)))))))) (q (q (q (q (q (q (q (w 0xd40b0841b10be 0x3c029808b0052 0x14071800b002e 0x2e20d85b4800b) (w 0x3e02381c90d4d 0x5e08a81050d89 0x17dc13c87490679 0x17da014c0050026)) (q (w 0x4c0028279015e 0xfac0178610806b 0x1a8c2ed83970776 0x17dc039841908c6) (w 0xd42df868504da 0xa434780ed0562 0xa600280130002 0xcf2017c00510e1))) (q (q (w 0xd6009800504f2 0x6c1d780e1088d 0x12943a5823b03b6 0x10bc36484310d7a) (w 0x1a740bd848b0922 0xd7401a82090d2e 0x1cc2df8151100a 0x414785f70062)) (q (w 0xa435086690ab6 0x8ea000c0050026 0x138435e827d0de2 0x1a740bd84930922) (w 0x16fc01786a30d2e 0x9b415485f700e6 0x4c01480010d0a 0x106c3474001800a)))) (q (q (q (w 0x4c01486a10002 0x1e042ce4001800a 0x140ac8000800b 0x432f86bf013a) (w 0x40c284cc800b 0x6140444029800a 0x22a002c0050002 0x1401480010316)) (q (w 0x66c0ca8584800b 0xa439385c08053 0x167c42c85da8053 0x17dc0cb8195030e) (w 0x600980050002 0xd7418182c30a1d 0x67400085b10d6a 0x123401385a30b6e))) (q (q (w 0x162d085bd0b46 0x16e2017c7911111 0x1af401785bb10aa 0x16dc24681670922) (w 0xc3c0b083eb06fe 0x6242d885a10b46 0x400282990116 0x19bc15d867a800b)) (q (w 0x21402b80f2806b 0xc9c1a0829f0686 0x42d840498572 0xe3c431802e809b) (w 0x13e2d085b7091a 0x13c02ec4170b75 0x16042d1806b0052 0x1f42014c005009a))))) (q (q (q (q (w 0x1e443d5830b05f2 0x106c2dd404f8576 0x16f406185b5009e 0x1352027c04d0052) (w 0xaac1f680930d72 0x1e4401783d306fe 0x12342c0806b0b66 0x16e2017c5a30b6e)) (q (w 0xbc2dd838b1082 0x124c248845d0d7a 0x1ac2db848d02de 0x66c01485bd0b46) (w 0x13c2c085a101c6 0x312002c04d000a 0x1bfc01340298f12 0xd52017c1c70b7a))) (q (q (w 0xc8c14b404f8a2e 0x7f41aa8515098a 0xe7c15685b90a02 0x101c20285ab062e) (w 0xc402e81c70f22 0xbc2d985b70b46 0x9a017c5bd009a 0x1344198205008a)) (q (w 0x1162de805d0b7a 0x17603282cf09e1 0x1743a180b30e89 0x16ac28782ad0206) (w 0x105c0ea85bb0f22 0x16b40d881b3036a 0x1142d9818d0b52 0x22c2d181610b7a)))) (q (q (q (w 0xf641ae8303005e 0x1762db804d0586 0x13a032c8130fa1 0x9cc0408497023e) (w 0x1d0c245849504ea 0xc41ed853701ae 0x1b6a033c1fd02c2 0x204403240718586)) (q (w 0x1c4031806701ba 0x1e442d5850f0206 0x17420b85bb0b72 0xf64181835d0b6e) (w 0x13400281210586 0x22c0c685430b52 0x1142d985bd005e 0x16f401380b70b46))) (q (q (w 0x55c06d8172804f 0x16dc1fc83550272 0x16d416183d906ba 0x106403d808103fa) (w 0x1d1404985b9003a 0x16ec3c885ab055a 0x16b402680050242 0x1142d9818d0a86)) (q (w 0x1b2407181610062 0x1294249845d0916 0x16040358537085e 0x16f4017808b004e) (w 0x9e2de84170b46 0xeec1f782f90fcd 0xc2c3e8402f8352 0x1161cb83eb10ba)))))) (q (q (q (q (q (w 0x1a9416180770519 0x16c402285bb0016 0x2e0008005004e 0x9e124803d074d) (w 0xa1201ec0fb022d 0x88c1ce40458576 0x17635a884e809b 0x1ac30d830f0b11)) (q (w 0x42bf406580e6 0x1cd2033c0130cf2 0x8ec2d340838042 0x124435e83eb06fe) (w 0x18842ef816102da 0x59a042c5f90c46 0x2260b08101031e 0x1cd2046c2d50c51))) (q (q (w 0x185407d8021056a 0x23e31287910b4e 0xa9c0b7802b0f75 0x68a015c3690042) (w 0x1fec12e409389ea 0x84404081e700a2 0x10c41aa8095041e 0x1244364845d08da)) (q (w 0x1cd40b7848b0926 0x8407d803106c2 0x24a028c1fd055a 0x13d424486050072) (w 0x143c1818076812f 0x177c2d380fb012e 0x1884161862306c2 0x7ac362409b80f2)))) (q (q (q (w 0x25401e8113025a 0x124422e84310d7a 0x23c0b780eb0926 0x18742ef809701f6) (w 0xad403186170c26 0x841b7809b0c3e 0x5ba047c5670b4e 0x25c07d807b0a5a)) (q (w 0xaec10285df0542 0x169c15a8021011e 0x187c10480630ace 0x23e31080790136) (w 0x14dc3f184f50c4d 0x138c24a87610bf2 0x18543c88078812b 0x8ea03cc625011e))) (q (q (w 0x23e01883630952 0x3c20380d902fd 0x2141f7400f8392 0xa9431382db00a6) (w 0x124c27087390ffe 0x187430f808d0e1e 0x21630d856700e6 0xcc40148401077d)) (q (w 0x5740198269012a 0x189c0078739007e 0x13d424486050126 0x18740398085030a) (w 0x186c04685670c3e 0x189416282c7057e 0x1882007c3d900f2 0xaec30d85670f7a))))) (q (q (q (q (w 0x41400c40298c3a 0xe34429852703d6 0x1b2423686bd0706 0x124c24886c109ca) (w 0x7f41b480310916 0xe3c05885888067 0x584284806b0bf2 0x184c019816702de)) (q (w 0xda415185490c2e 0xce2b3861f0c2a 0x1ac03281bd0bf1 0x1960b3816f02c2) (w 0x4141bb82550031 0x149c108885703d6 0x11b435e885306aa 0x124c24884e50d92))) (q (q (w 0x7f41b480310916 0x149c36240198042 0x142c1f483a508da 0x1ac41c1823b011e) (w 0x189c01982eb05be 0x5bc03283cb00de 0x188400c85fd02ce 0x152430b86130ace)) (q (w 0xa40fe80310546 0x18541ec8369012e 0xaa00cc61f001e 0xb0c2b3861b00e6) (w 0x185404b80290032 0x177c21b83d9001e 0x1d64089400f8c46 0x3a00cc36907f2)))) (q (q (q (w 0x7dc30d400f87ae 0xdcc31086150f7a 0x169c03c862507b2 0x177c2d3800f0ace) (w 0x17e40d58588801f 0x59c0b7816100d6 0x840954029830a 0x6d405380d48057)) (q (w 0x10f411086c5063e 0xe9c1aa824503fe 0x12bc25884ab096e 0x4142fd81f1095a) (w 0x44411881dd0036 0x4401e880f0fe2 0xd8c0e2885506a2 0x63c08081610062))) (q (q (w 0x10c424586c9085e 0x404484910d7a 0x11c2008c1490056 0xce08381f10966) (w 0xe440928233069d 0xe74352807680df 0x6e411187490d5e 0x171203bc2c10602)) (q (w 0x1dc1444079837e 0x1dba03bc2c10602 0xa642c440858062 0x19631480650342) (w 0x103c03284150c4d 0x143424a87130bf2 0xdb42b380f50a32 0x1dfc34e40658716))))))) (q (q (q (q (q (q (w 0x4c005869c8113 0x24e20c869a811b 0x21ec0ca86e70ba9 0x22204ac5f1030a) (w 0x136434e40898026 0x22604480c10026 0x22604486fd0125 0x1a42049c6a50125)) (q (w 0x22430585790056 0x5242f887910c92 0x2262dc80930baa 0x19cc049c0010af1) (w 0x840db40898112 0x3ec2bc8097856a 0x2242cc80e70be2 0x19cc2dc87910c92))) (q (q (w 0x188c34880950126 0x5840c981668113 0x22420d86988127 0x209434c40898c46) (w 0x124406e843101a6 0x1a242f8816f0e6a 0x2562bc80210112 0x21cc04a80630da9)) (q (w 0xc040618649076e 0x19cc34e80770586 0x404680130e36 0x22434485f10c46) (w 0x1c42cc408d8af2 0x18c044868900d6 0x15e42f880730ce6 0x1a6c069853480e3)))) (q (q (q (w 0x4c161869d011a 0x433980890d12 0x1a6a04ac5790c46 0x20a04dc08d082e) (w 0x9432483b710e6 0x124103809b0d32 0x4c34e80710be2 0x15e431180010ce6)) (q (w 0x25406e80890d12 0x124078805a8093 0x1a740448689012a 0x1a6c29a86230026) (w 0x19cc3668623011a 0x22434486230002 0x1a6c2f887fd0af2 0x11f2024c5b9011a))) (q (q (w 0x7412c405b8342 0x1c63c8868a803b 0xdbc24884310079 0x1a1c0a4805b0042) (w 0xbc03885d10c8a 0x2c3b1859500d6 0x16a017c68f0aea 0x17a041c06b065e)) (q (w 0x20c00240898352 0x16542ba861f005e 0x1a3c04485d10ec6 0x1240088686805f) (w 0x15d42e8861f000a 0x1a3c346802f0116 0x41402580cc800b 0x2f40ed81170fe2))))) (q (q (q (q (w 0x187c3d2886b1062 0x10cc21884a505b6 0x124c248842f07d6 0x3ec0b4837f0712) (w 0xd7434385b5038a 0x1c43c8804907b2 0x5842a98659058a 0x6442ba806b0242)) (q (w 0xbc04586a50b2a 0xa8c0dd83d080e3 0x840b081650ea2 0x2c3d286870c8a) (w 0x1ac0c880710c3e 0x22c00286a50b2a 0x1a343478575005e 0xbe009861e800b))) (q (q (w 0x42ba4005800a 0x14038c66f0c3e 0x101402c876a800b 0x20e426859480b3) (w 0x2260b0819102cd 0x213c002c0050bd9 0x11d42828806811b 0x5241698049012b)) (q (w 0x1a1c00280210c3e 0x26e2ba85b50c8a 0x1e4433780010c3d 0x1a2a04dc5750136) (w 0x26e2e8809b011a 0x27614582390629 0xd92050c0390135 0x64c04140a7855a)))) (q (q (q (w 0x1e440384083834a 0x12056c08d0d16 0x1e92041c09b0106 0xa8403d80910196) (w 0x187c33d8035008a 0x78c2ba802100a2 0x124422e86bd06a2 0x3ec041816f0926)) (q (w 0x1c413c86590aa6 0x1a1c2da8363011a 0x18c05682050c8a 0xbc34740838bda) (w 0x203401a828a805f 0x1af40f5835103c6 0x12441c68383079e 0x58404981c50916))) (q (q (w 0x19642a983db0326 0x1c41b1800504f2 0x16d42f680fb0062 0x874195809c8123) (w 0x1ac028867b006a 0x71c2ca8407034a 0xbc04886070142 0xf8c32c85530aea)) (q (w 0x23413c85b5000a 0x20c05686450d0e 0x1602485ed00e2 0x16f2017c8430ce9) (w 0xd634a860f05f6 0x146122824906a9 0x175c2e687910b8d 0x20e009861680e3)))))) (q (q (q (q (q (w 0x1de16180770f69 0x84425f86c900a1 0x914121802106d2 0x246018856d011b) (w 0x1e44330841b0c2d 0x1dc00280910c7a 0x15b203bc6650b5a 0x1dc32886170002)) (q (w 0x163404485fe80ef 0x172424a88350776 0x1441bf838b0a2e 0x196c330808f01f6) (w 0x14ac41985ad06ba 0xac415586510caa 0x9241228031000a 0x1942044c0770cca))) (q (q (w 0x584357816b00e6 0x172424a83bb0bfe 0x1441bf838b0a2e 0x198432d808f01f6) (w 0xc41ae83730b5a 0x2241ec8249048a 0x1dc15186650ada 0x30c041866880a3)) (q (w 0xab400286510caa 0x18f42b682b50566 0x146332807700a2 0x9601284170cc1) (w 0x9431e82ad0119 0x2c3ad8655040e 0xc430b80130cd2 0x185a012c56d00a2)))) (q (q (q (w 0x14401280050832 0x1d8c04540258092 0x1de163800480a3 0x12041c2c30009) (w 0xc040024089857a 0x2461848004811b 0x1204dc0f10009 0xc14002409d8606)) (q (w 0x2b617f80048143 0x12057c2630009 0xc9400240b1864e 0x2de19480048167) (w 0x12060c26b0009 0xbcc00240c38572 0x31e17a8004818b 0x12065c0ef0009))) (q (q (w 0xd0400240cd8692 0x161a1800481a3 0x942069c3350661 0xf5412640d5811a) (w 0x7615a801c81af 0x89a027c3d5009d 0x36e05080d9818e 0x36206ec08d07dd)) (q (w 0x34206cc3ef047a 0x89a002c00500ae 0x34202bc0ad018a 0x179206fc0af015a) (w 0x42e24025804a 0xcac2b940e78ac2 0x3ae012849c81d3 0x133a077c0250855))))) (q (q (q (q (w 0x9421e40f1804a 0x3e6012842081e7 0x1b1207fc0250dbd 0x944064103804a) (w 0x42e01283c4820f 0x972001c0250005 0x9400b410d804a 0x43e01284b4802f)) (q (w 0x3c2012c0250495 0x147a078c1f10962 0x75a08ac7110992 0x186c26f8195032e) (w 0x3e40558178823b 0x464001804b036a 0x4941a9806f000e 0x121435e803d0246))) (q (q (w 0x122c24884970862 0x3ec3b982fb02c2 0x1e05884068007 0xef2025c495009d) (w 0x2c414d40ab82b6 0x73c05b840681f3 0x47e20b86768233 0x9a092c75907f1)) (q (w 0x26c02340278236 0x2c4044829a8137 0x49e04683ea8237 0x4a61f781850a1d) (w 0x122095c08d0f55 0xfac1bf862909a6 0x1df430885f70d2e 0x4aa084c5bf0212)))) (q (q (q (w 0x4ae35182090106 0x7e00f814f0079 0x6ba01ec76b080d 0x30c07c412d8242) (w 0x136090804c8187 0x17da07cc3610eed 0x1af41a541338f82 0x1ac2b041358922)) (q (w 0x171209cc77b02de 0x4e425c85c309a6 0x61411d850d092a 0x4e602485d306fe) (w 0x4e42e041418b42 0x17342d080dd024e 0x105c2ec413981ce 0xa1209cc1390b8a))) (q (q (w 0x160c0a1c1e3013a 0x170424688390f52 0x46c2e781fd055a 0x1241b98021040a) (w 0x174c09c85d700e2 0x168404183d906ba 0x39c00985cd0bb6 0xfaa09cc5610b8a)) (q (w 0x160c36b830f0282 0x8415a848d1072 0x168407385cd0272 0x5062e085610b8a) (w 0x39c0a0841b00e1 0x1712038c1390b8a 0x4e403885d90832 0x39e18583ea80e3))))))))) (q (q (q (q (q (q (q (q (w 0x191a09cc6bd0bcd 0x26a0a0c5ab038a 0x4ec16c409b8196 0x9cc04080fe8197) (w 0x35e0fe80d7052e 0x101207fc1330d2d 0x4ce1d483bf027a 0xdfc1c583bb00e1)) (q (w 0x4f618582848277 0x106c05941478dde 0x17cc20181470f4e 0x17a42f185f70df6) (w 0x177c00985630002 0x536195840c828f 0x5340d3813d0f4d 0xeac021813f080e))) (q (q (w 0x178c2fb86fb028e 0x4c2b180010bd2 0x105c2fa40438bbe 0x177c37d85f30086) (w 0xe6405540438bc6 0x2dc20080b30f4e 0xe541ab413d81a2 0x3aa09fc30b07d6)) (q (w 0x48c00e81db004e 0x1294040810506aa 0x64364848108da 0x11d423d84770e5a) (w 0x5241bd80f708e6 0x61403883d503fa 0xfbc1bf83970bd6 0x13bc17c885d0576)))) (q (q (q (w 0x1514076813f0f4e 0xad41d685f507ea 0x124104802106de 0x42ef40198bbe) (w 0x64013c5e9003b 0xb1401340198b46 0x6600c85e30086 0x1e4409384ef0ea5)) (q (w 0x6400e85e90106 0xdea00cc5f50bde 0xe643d34095812a 0x48e1d984030166) (w 0x314002c0050079 0x1cc411f403d8166 0x11c28a803708da 0x10141cf83a906aa))) (q (q (w 0x2bc06f813d016e 0x48c01e87a7015a 0xf542ef809500e2 0x46c2f582ad03fa) (w 0x17a41ec8049040a 0x10c010836f0412 0x762d18563003a 0x158c00e8083004d)) (q (w 0x3bc0a28016803b 0x5e03f84270102 0x40c00b81050249 0x5e010836901fa) (w 0x177a013c1cf080d 0x642b140378832 0x6401b801c8033 0xdd41ec40198bde))))) (q (q (q (q (w 0x7600c80430412 0x17a400e83570105 0x6600c85df0002 0xe84097831901ad) (w 0x102a00ec3d503fa 0x7f427286c905ce 0x642b1403787aa 0x10e04483d88033)) (q (w 0x177a040c6bd01f1 0x25600c85f70026 0x2b633380910b1d 0x28605680a10671) (w 0x217a056c00b0abd 0x19b2057c1610322 0x15da077c5730002 0x4c310411b8002))) (q (q (w 0x4c00741238d2e 0xe601c8070824b 0xecc11380b30805 0x4be06d83eb072a) (w 0x89c05983b50805 0xdc281413d872a 0x15cc2b883610e6e 0x1dc02180830ad6)) (q (w 0xdfc097813d01a2 0xe5411380b30092 0xde06d857707d6 0xdc2bf80130acd) (w 0x22c14c855c806f 0x12542b182fb00ea 0x157c21480f70a1a 0x15ec02485770716)))) (q (q (q (w 0x159c009857f006e 0x3dc28785628087 0x3740c2808d0abe 0x15c404183d906ba) (w 0x362021c5770086 0x34602180710352 0xb6c048876d033d 0x1cbc09a87408123)) (q (w 0xfbc1bf81ad0aba 0x159c0c3809107d6 0x3442b2804300e2 0x15ac1b581e90546) (w 0x9b401b857b00ee 0x20c2b880890ae6 0x2cc00240378aee 0x36c1f5839b044e))) (q (q (w 0x10c0388563006e 0x162b380130afe 0x217a01bc1c50091 0x6b42b1855d02c2) (w 0x12021c185000a 0x15ca034c56700d2 0x7a4021856b1066 0x6ba021c8830ae2)) (q (w 0x1af41a880430082 0xdfc24883ed07d6 0x1a42b284d305f6 0x15dc3c3855f06c6) (w 0x1244040856a8083 0x15c402980751066 0x4c2bf82990aba 0x89c0fe80e88087)))))) (q (q (q (q (q (w 0xfac1bf8395011e 0x10c3c888830ad6 0x71c4288407073e 0x1a42af87870082) (w 0x158c2bb80130afe 0x52a020c0490ace 0x6a403840438036 0x1a61cb807080a7)) (q (w 0x57a03ac39b00e1 0x6b403840818242 0x2463738070811f 0xba059c1210d7d) (w 0x9fc038402f8242 0x1c6055807081a3 0x1882055c12101fd 0x1c2c1d340d98236))) (q (q (w 0x108c01d83550a42 0x3f400b86c90a0a 0x1ea425f84c100fe 0xab41ea820f0046) (w 0x364338401783fa 0xee20c800e8047 0x1dc37d407f882a 0xeb4056800e81b3)) (q (w 0x2dc003840c81b7 0xf3441540b7880e 0x7f40278495045a 0x1902027c3690062) (w 0x1cca074c56b0002 0xe7c02c40f786d2 0x8c26980f706fe 0x8a02cc0e90062)))) (q (q (q (w 0x16428b849505f6 0xf5c041808901de 0x22c00c83ad001e 0x36c02480b7038e) (w 0x100407b839280b3 0x15c40088071073e 0xc41fa80e901f2 0x134c1bf80fb040a)) (q (w 0x124435e848b0d92 0x37c113408985f6 0xdfc0388401007a 0x30402c808909a6) (w 0x73c0e3808b0ed6 0x36c02480b702e2 0x1c61d6800f0032 0x44002838f0af9))) (q (q (w 0x3c1fa84d300e2 0x71c0458019075a 0x1c606d8049016e 0x45c23a86ad0e25) (w 0x332044c0f50292 0x165a04dc09d0136 0x19f4156809b0ade 0x15dc32380c30042)) (q (w 0x58402c80710046 0x73404580c1030e 0x81405b81c70ed6 0xeb4007801901b6) (w 0x1d84045405981b2 0x3c056801909a6 0x60c0454071875a 0xb5c056801909a6))))) (q (q (q (q (w 0x8c03880d30802 0x1e4402c83ad001e 0xf041bf82bf007e 0xdcc02a8049077e) (w 0x433b403f8df6 0x16402ac4190afa 0x1c63c883ad001e 0x1bec3c887850059)) (q (w 0xb61b98071007e 0xe54113832d004d 0x9c04083c0804f 0xb41b98133008e) (w 0x8c00a8164804f 0x11bc377806b0436 0x1e240768001044e 0x23c056876b0082))) (q (q (w 0x6404583eb030a 0x9c06880690122 0x3c1ec82a30f0a 0xdcc3c88059075a) (w 0x1643c88055005a 0x11a00ac3ad001e 0x101c11383a9065a 0x984134876b080a)) (q (w 0x840444015802a 0xdfc034814106d2 0x12400a818702c2 0x6444283ad001e) (w 0xeb40078041015a 0x4441c81d6804f 0x42f4802301f6 0x1242d882b50042)))) (q (q (q (w 0x104000802701d2 0x1641d6800f07ea 0x71c1204023802a 0x8e011808b0532) (w 0x1641d6865d001d 0x148c18e40278046 0x8404b804f0e6a 0x1dc420c864d056a)) (q (w 0x2c00c80ed0166 0xb401c80b4805b 0x101c1cf8317004e 0x3c0e388510092) (w 0x8c00a8059075a 0xac34a402784f2 0x7f4025402d8c9a 0x1934341803506d2))) (q (q (w 0x11e00c803f8832 0x12e15d84190c7d 0xee02c83ad0075 0xddc0f384e501ad) (w 0x5c245814f028a 0xad40108369038a 0x1a543418035005a 0xec32685590c72)) (q (w 0x541fa804b008e 0x5840188049103e 0x3b405680270116 0x6402c83ad001e) (w 0xe7c01f40178046 0x5c18b86f50806 0x5402482050046 0x3c00c80ad004e))))))) (q (q (q (q (q (q (w 0x16432e8059075a 0x1541d6800f0046 0x1641d6800f0046 0x3940d08096802b) (w 0x4942bf401781ea 0x136a00cc015075a 0x2742cf80e300d6 0x8e150850f00f6)) (q (w 0x20e43d481430b3d 0x8c34282ad03fa 0x193c010812b0332 0x1e441b180fb040a) (w 0x16fc34b80830092 0xeb4007801300ce 0x6604a8019002a 0x4c08480130f2d))) (q (q (w 0x641d6800f002a 0x3c3c880668047 0x48a013c015075a 0x9c327809701f6) (w 0x15fc0768095032e 0x4c011859f0032 0x16fc00a83ad001e 0xeb400a800f0026)) (q (w 0x166c20b859c802b 0x3200cc589002a 0x143a006c589002a 0x165c24f801901aa) (w 0x20c1ec835d012a 0x16240008591001a 0x37430240198aba 0x16440068019030a)))) (q (q (q (w 0x15742c480950002 0x660a28224801b 0x8e1f180c70141 0x1d8c41b806b0019) (w 0x442868611092a 0x19c34b80490156 0x5443886a30afe 0x18a2013c6290bee)) (q (w 0xb600a86a10836 0x49c029837f0191 0x17dc314806701ba 0x1a8a013c02d004e) (w 0x16fc00a802710e2 0x31c03c83ec804f 0x4e4248402d87de 0x1b403585e8806b))) (q (q (w 0xfe06282888077 0x9a023c06b00b5 0x14c1f7404b8162 0x65c01d816e809f) (w 0x1560e3802680a7 0x3c40b180a300c1 0xe2408181070bf6 0x1c11d866d06a2)) (q (w 0x6c09b81b10092 0x208c41287c703b6 0x1af425287f10e96 0x122c248842f0862) (w 0x34071803b00a6 0x105c20d86770396 0x4740a8836d01f6 0x5404a8675015a))))) (q (q (q (q (w 0x4c013862f0a9e 0x22a01dc5710ce2 0x3400180d50dfa 0x5408f86748007) (w 0x16c4029800280b3 0xbc31780590ae2 0x40408e835f0716 0x19c442a850d092a)) (q (w 0xec00a86750092 0x17a400a86750836 0xee09887c8805f 0x65c00681950071) (w 0x18da01cc1870116 0x542bd4053802a 0x89c03a80e680b3 0xf6041803c80c3))) (q (q (w 0x4c01387e50836 0x18401c8161006e 0x10400980270016 0x13c045403786fe) (w 0x217403082f9006e 0xde000802f00c2 0xdb407d82830a1d 0x106c000802f0106)) (q (w 0xe4013800b0d2a 0x10600980150d3e 0x13e00081a7005d 0xfc027853d0c99) (w 0xdb407d81e30082 0x106c000802f0106 0x1a7c013800b0d2a 0xba01fc013002a)))) (q (q (q (w 0x1102020c0010516 0x9dc079807d0152 0x17ec07884ad02c6 0x4141a8838903e2) (w 0x1f1c00d80491082 0x208c41281170fe2 0x124c24884310d7a 0xfc020806302de)) (q (w 0x106c07d836d0106 0x5434f81510d2a 0xbc01c85590c72 0x4c013800b0002) (w 0x384115810c8037 0x2643f0820f0422 0x30c34082ad03fa 0x401782050032))) (q (q (w 0x124c236845d0aae 0x8410484910862 0x26407080248033 0x15c022402580c6) (w 0x51401282ad0d02 0x1e0c015801f0226 0x5401080190d26 0xbc04183d906ba)) (q (w 0x4c013800b0002 0x1244218849308ba 0x3c200cc0630e82 0x2ec05e80a50012) (w 0xb6c04e800d01c6 0xd441c68383050a 0x12434987830476 0x124421986bd0032)))))) (q (q (q (q (q (w 0x2c01c87410926 0x5420b805300c6 0xbc04183d906ba 0x2600980270002) (w 0x71c08c8007010d 0x4c01380090116 0x20c14540078832 0x1c000802f0832)) (q (w 0x2600a8556800f 0x1c01e81a706e9 0x6c04183d9002a 0x40178013004e) (w 0x14fa003c01b0832 0x17ec067809f02c6 0x10c1a880eb01e2 0x32c1c883850fe2))) (q (q (w 0x1a4c024823b06c6 0x14c03580f50062 0x10c424586c90012 0x5402384910d7a) (w 0xdc00581490002 0x260098027000e 0x240ba812d00bd 0x106c21784a503b6)) (q (w 0xe40068017008e 0xdc0a48001005e 0x4c013800b000e 0x44024400981da) (w 0x2c00380370996 0x132008c013004e 0x1c01b8011002a 0x22c18783eb0836)))) (q (q (q (w 0x401780070ec6 0x10a401d40098012 0x1af42a081110e02 0x124420e8431090a) (w 0xf641ae8003008e 0xe402986930106 0xdc0a480f507c6 0x49c1bf80150016)) (q (w 0x1c000802f0012 0xca001c013004e 0x1bc21483530262 0x1fc408888250e02) (w 0xe421884850d7a 0xdfc01b814901ea 0x20c1ec835d024e 0x240038001005e))) (q (q (w 0x4600980270016 0x11c17d80510019 0x401780110922 0x4c01380370016) (w 0x2e41434011800e 0x134046883700c6 0x20c00a8127006e 0x240038001005e)) (q (w 0x5e00980270016 0x10c441281b90c8d 0x20c00880170922 0x134005808d01ea) (w 0x40178127006e 0x2400a8013004e 0x186a000c003000e 0x40144003805e))))) (q (q (q (q (w 0x262038026800f 0x32005c403004d 0x23c0064011817e 0x4e03f8626801b) (w 0x102402580550011 0x143424a816f0912 0x3ec20a83e300e6 0x179c2d3800f0bbe)) (q (w 0x177c2d3800f01f6 0x6607d8034802f 0x142c27083e70ffd 0x187400c816f0bce) (w 0x177c03980fb002e 0x8a00bc5a7001e 0x1c5c158802d00b6 0x138400383ef05b6))) (q (q (w 0x1cc286850b092a 0x5c31385e70033 0x177c2d380fb001e 0x1ffc006878e802f) (w 0x121a006c073015e 0x43c024800d075e 0x152415882dd10fa 0xe2c3de836d0c26)) (q (w 0x5ac24984e10032 0x189c09d85f902c2 0x1cc00b800f070e 0x362d385df01f6) (w 0x5c41cf81f30539 0x2602580090016 0x2e364810b0109 0x241f5851d0c39)))) (q (q (q (w 0x1dc024851b0016 0x124c36484e1001a 0x17e40b0816b0916 0xe24313813b0032) (w 0x185400b837f070e 0x184c2a480730f7a 0x3ec007836d0062 0x18842b385a70bbe)) (q (w 0xc21c83ea8013 0xbe4094400b8012 0x2a006c0090006 0xd7c032800d00f2) (w 0xfaa005c0fb001e 0x234041800d00f2 0x1a006c0090006 0x215406e850d092a))) (q (q (w 0x3ec007835f001a 0x72003c0090006 0x79c0a984e50d92 0x29c3d48115097e) (w 0x187412b802103fa 0xa8c16282bb0c2a 0x15242b380070016 0x3ec007835f0c26)) (q (w 0x18842ef80090006 0x4c003c5a70092 0x2e00480030106 0xc00a837500b9) (w 0x3c00386270012 0x60c00880cc801b 0x1ac143821702fa 0x18c02a856705b6)))))))) (q (q (q (w 0x24c0b785090bf2 0x17420a8337038a 0xd7c00580090006 0x143424a80fb001a) (w 0xe1c2ef85a70476 0x102400780070c4e 0x188400780070c4e 0x105c02c40038092)) (q (w 0x404a40078002 0x16002857c8003 0x12003c0070129 0x106c00180070002) (w 0xa002c0590006 0x50002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h81 h91 h92 h105 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2134030 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1788,Z3257,Z4055⟩,⟨Z500,(R Z2143 u58 58),Z3528,Z4143⟩,⟨Z882,Z2367,Z3763,Z882⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z2754,(R Z3960 u84 84),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z161,(R u37 (R Z1888 u5 5) 37),Z3318,(R (R Z4073 u96 96) u114 114)⟩,⟨Z605,(R (R Z2220 u105 105) u123 123),Z3614,Z4164⟩,⟨Z1076,Z2406,Z3820,Z1076⟩,⟨Z1517,Z2807,(R Z3980 u84 84),Z1517⟩⟩,⟨⟨(R u71 Z322 71),Z1958,Z3385,Z4105⟩,⟨Z688,Z2260,Z3653,Z688⟩,⟨Z1182,(R Z2482 u128 128),Z3889,Z1182⟩,⟨(R Z1579 u27 27),(R Z2911 u128 128),(R Z3999 u90 90),(R Z1579 u27 27)⟩⟩,⟨⟨Z410,Z2049,Z3443,Z4124⟩,⟨Z764,Z2335,Z3713,Z764⟩,⟨(R u57 Z1242 57),Z2650,(R Z3941 u76 76),(R u57 Z1242 57)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u57 Z3124 57),(R Z4020 u90 90),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1818,(R u64 Z3266 64),(R Z4059 u114 114)⟩,⟨Z547,(R (R Z2166 u105 105) u122 122),Z3550,(R Z4148 u115 115)⟩,⟨Z973,Z2371,Z3780,Z973⟩,⟨Z1502,Z2765,(R Z3965 u96 96),Z1502⟩⟩,⟨⟨Z261,Z1905,Z3324,(R Z4078 u96 96)⟩,⟨Z612,Z2227,Z3619,Z612⟩,⟨(R (R Z1127 u82 82) u85 85),Z2418,Z3829,(R (R Z1127 u82 82) u85 85)⟩,⟨Z1535,Z2841,(R Z3985 u84 84),Z1535⟩⟩,⟨⟨Z334,(R u37 (R u7 Z1974 7) 37),Z3401,(R Z4109 u115 115)⟩,⟨(R u7 Z713 7),(R Z2271 u76 76),Z3660,(R u7 Z713 7)⟩,⟨Z1193,(R Z2487 u128 128),(R Z3909 u96 96),Z1193⟩,⟨Z1594,(R u57 Z2924 57),Z4006,Z1594⟩⟩,⟨⟨Z451,Z2056,Z3456,Z4130⟩,⟨Z775,Z2342,Z3721,Z775⟩,⟨(R (R Z1311 u28 28) u58 58),Z2657,(R Z3946 u76 76),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1726,(R Z3183 u58 58),(R Z4025 u90 90),Z1726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1843,(R u64 Z3273 64),Z4064⟩,⟨(R Z567 u28 28),Z2191,Z3568,(R (R Z4153 u114 114) u115 115)⟩,⟨(R Z992 u28 28),Z2375,Z3786,(R Z992 u28 28)⟩,⟨Z1506,Z2772,Z3971,Z1506⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1911 37),Z3335,Z4087⟩,⟨Z628,Z2236,Z3635,Z628⟩,⟨(R u7 Z1141 7),Z2430,Z3861,(R u7 Z1141 7)⟩,⟨Z1553,Z2882,(R Z3990 u84 84),Z1553⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u71 Z2000 71) 101),Z3425,Z4114⟩,⟨(R u7 Z723 7),Z2299,Z3666,(R u7 Z723 7)⟩,⟨Z1200,(R (R Z2565 u49 49) u58 58),Z3923,Z1200⟩,⟨(R u64 Z1610 64),(R u57 Z3010 57),Z4010,(R u64 Z1610 64)⟩⟩,⟨⟨Z455,(R u57 Z2074 57),Z3505,(R Z4134 u114 114)⟩,⟨Z799,Z2353,Z3733,Z799⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2666,(R Z3951 u76 76),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z1734,(R (R Z3208 u125 125) u128 128),(R (R Z4029 u90 90) u115 115),Z1734⟩⟩⟩,⟨⟨⟨Z156,Z1866,(R u64 Z3280 64),(R Z4069 u96 96)⟩,⟨(R Z572 u28 28),Z2203,Z3608,(R Z4158 u115 115)⟩,⟨Z1025,Z2383,Z3808,Z1025⟩,⟨Z1513,Z2795,(R Z3975 u115 115),Z1513⟩⟩,⟨⟨Z293,(R u101 Z1936 101),Z3372,Z4099⟩,⟨Z673,Z2250,Z3644,Z673⟩,⟨(R u7 Z1148 7),(R u64 Z2451 64),Z3876,(R u7 Z1148 7)⟩,⟨Z1562,(R Z2906 u128 128),(R (R Z3994 u84 84) u115 115),Z1562⟩⟩,⟨⟨(R u71 Z370 71),Z2029,Z3434,Z4118⟩,⟨(R u71 Z746 71),(R (R Z2325 u105 105) u125 125),Z3692,(R u71 Z746 71)⟩,⟨Z1206,(R Z2617 u49 49),Z3935,Z1206⟩,⟨(R u64 Z1626 64),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4015,(R u64 Z1626 64)⟩⟩,⟨⟨(R (R (R (R Z490 u66 66) u73 73) u76 76) u90 90),Z2117,Z3512,Z4139⟩,⟨Z878,Z2361,Z3756,Z878⟩,⟨Z1470,(R u37 Z2710 37),(R (R Z3955 u76 76) u115 115),Z1470⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R u64 Z3220 64),(R Z4050 u96 96),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1813 u67 67) u97 97),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4056⟩,⟨(R Z519 u27 27),Z2161,Z3530,Z4145⟩,⟨Z884,Z2368,Z3775,Z884⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z2758,Z3961,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z164,(R u101 Z1891 101),Z3319,(R (R Z4074 u96 96) u115 115)⟩,⟨Z606,Z2223,Z3615,Z4167⟩,⟨Z1098,Z2409,Z3821,Z1098⟩,⟨Z1518,Z2810,(R (R Z3981 u84 84) u90 90),Z1518⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u7 Z1962 7) 37),Z3386,Z4106⟩,⟨Z690,(R u124 Z2261 124),Z3654,Z690⟩,⟨Z1184,(R Z2484 u128 128),(R Z3899 u84 84),Z1184⟩,⟨(R u91 Z1590 91),(R u57 Z2919 57),Z4001,(R u91 Z1590 91)⟩⟩,⟨⟨Z440,Z2051,Z3445,Z4125⟩,⟨Z770,Z2336,Z3715,Z770⟩,⟨(R u57 Z1245 57),Z2651,(R (R Z3942 u76 76) u90 90),(R u57 Z1245 57)⟩,⟨Z1712,Z3158,(R Z4022 u90 90),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1822,(R u64 Z3267 64),(R Z4060 u115 115)⟩,⟨Z548,(R (R Z2167 u105 105) u122 122),Z3563,Z4149⟩,⟨Z982,Z2372,Z3782,Z982⟩,⟨Z1503,Z2766,Z3968,Z1503⟩⟩,⟨⟨Z264,(R u37 Z1906 37),Z3327,Z4079⟩,⟨Z615,Z2230,Z3620,Z615⟩,⟨(R u7 Z1132 7),Z2420,Z3830,(R u7 Z1132 7)⟩,⟨Z1536,(R (R Z2855 u115 115) u117 117),(R Z3987 u84 84),Z1536⟩⟩,⟨⟨(R u7 Z335 7),(R u101 (R u71 Z1988 71) 101),Z3408,Z4110⟩,⟨(R u7 Z716 7),(R u37 Z2278 37),Z3661,(R u7 Z716 7)⟩,⟨Z1194,(R (R Z2562 u49 49) u58 58),Z3915,Z1194⟩,⟨Z1595,(R u57 Z2925 57),Z4007,Z1595⟩⟩,⟨⟨Z452,Z2057,Z3458,Z4131⟩,⟨Z776,Z2343,Z3722,Z776⟩,⟨(R (R Z1312 u28 28) u58 58),Z2659,(R Z3948 u76 76),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1728,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4026 u90 90),Z1728⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1844,(R u64 Z3274 64),(R Z4065 u96 96)⟩,⟨(R Z569 u28 28),Z2193,Z3569,(R Z4154 u114 114)⟩,⟨(R Z994 u28 28),Z2377,Z3789,(R Z994 u28 28)⟩,⟨Z1507,Z2777,Z3972,Z1507⟩⟩,⟨⟨Z287,(R u37 Z1912 37),Z3337,Z4089⟩,⟨Z635,Z2238,Z3639,Z635⟩,⟨(R u7 Z1143 7),Z2432,Z3866,(R u7 Z1143 7)⟩,⟨Z1555,Z2886,(R Z3991 u84 84),Z1555⟩⟩,⟨⟨(R u71 Z365 71),Z2011,Z3427,Z4115⟩,⟨(R u7 Z725 7),(R u101 Z2304 101),Z3668,(R u7 Z725 7)⟩,⟨Z1201,(R Z2567 u58 58),Z3925,Z1201⟩,⟨(R u64 Z1615 64),(R u57 Z3011 57),(R Z4011 u114 114),(R u64 Z1615 64)⟩⟩,⟨⟨Z456,(R u57 Z2076 57),Z3508,(R Z4135 u115 115)⟩,⟨(R (R Z805 u76 76) u96 96),Z2356,Z3746,(R (R Z805 u76 76) u96 96)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R u124 Z2690 124),(R Z3952 u76 76),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨Z1735,(R (R Z3209 u122 122) u125 125),(R Z4030 u90 90),Z1735⟩⟩⟩,⟨⟨⟨Z158,Z1867,(R u64 Z3284 64),(R Z4070 u96 96)⟩,⟨Z599,(R (R Z2217 u105 105) u123 123),Z3609,(R Z4160 u115 115)⟩,⟨Z1032,Z2389,Z3816,Z1032⟩,⟨Z1514,Z2799,Z3976,Z1514⟩⟩,⟨⟨(R u7 Z305 7),(R u101 Z1937 101),Z3373,Z4101⟩,⟨Z675,(R u124 Z2252 124),Z3645,Z675⟩,⟨(R u7 Z1149 7),Z2457,Z3877,(R u7 Z1149 7)⟩,⟨Z1563,(R Z2907 u128 128),(R Z3995 u84 84),Z1563⟩⟩,⟨⟨Z386,Z2034,Z3436,(R Z4120 u114 114)⟩,⟨(R u71 Z751 71),Z2329,Z3707,(R u71 Z751 71)⟩,⟨Z1212,(R Z2618 u49 49),Z3937,Z1212⟩,⟨(R Z1627 u28 28),(R u57 Z3112 57),Z4016,(R Z1627 u28 28)⟩⟩,⟨⟨Z493,Z2128,Z3514,Z4140⟩,⟨Z879,Z2362,Z3757,Z879⟩,⟨Z1471,(R u37 Z2716 37),(R Z3956 u76 76),Z1471⟩,⟨Z1765,(R u64 Z3221 64),Z4051,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4057⟩,⟨(R u91 Z538 91),(R (R Z2164 u105 105) u122 122),Z3531,Z4146⟩,⟨Z924,Z2369,Z3776,Z924⟩,⟨Z1500,Z2760,(R Z3962 u90 90),Z1500⟩⟩,⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),(R u101 Z1895 101),Z3321,(R Z4075 u96 96)⟩,⟨Z609,Z2224,Z3616,Z609⟩,⟨Z1102,Z2411,Z3823,Z1102⟩,⟨Z1519,Z2819,(R Z3983 u84 84),Z1519⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u7 Z1971 7) 37),Z3388,Z4107⟩,⟨Z703,(R u124 Z2263 124),Z3656,Z703⟩,⟨Z1187,(R Z2485 u128 128),(R Z3903 u90 90),Z1187⟩,⟨(R u91 Z1591 91),(R u57 Z2921 57),(R Z4002 u96 96),(R u91 Z1591 91)⟩⟩,⟨⟨Z443,Z2053,Z3446,Z4128⟩,⟨Z771,Z2340,Z3716,Z771⟩,⟨(R Z1309 u28 28),Z2653,(R Z3944 u76 76),(R Z1309 u28 28)⟩,⟨Z1723,(R u64 Z3172 64),(R Z4023 u90 90),Z1723⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1834,(R u64 Z3268 64),Z4061⟩,⟨Z551,(R Z2169 u122 122),Z3564,Z4151⟩,⟨Z989,Z2373,Z3783,Z989⟩,⟨Z1504,Z2770,Z3969,Z1504⟩⟩,⟨⟨Z267,(R u37 Z1908 37),Z3328,Z4082⟩,⟨(R Z621 u5 5),Z2232,Z3632,(R Z621 u5 5)⟩,⟨(R u7 Z1135 7),Z2424,Z3833,(R u7 Z1135 7)⟩,⟨Z1546,Z2859,(R Z3988 u84 84),Z1546⟩⟩,⟨⟨(R u7 Z340 7),(R u101 (R u71 Z1997 71) 101),Z3422,Z4112⟩,⟨(R u7 Z719 7),(R u37 Z2285 37),Z3663,(R u7 Z719 7)⟩,⟨Z1197,(R (R Z2563 u49 49) u58 58),Z3918,Z1197⟩,⟨(R u91 Z1597 91),(R u57 Z2928 57),Z4008,(R u91 Z1597 91)⟩⟩,⟨⟨Z453,(R u57 Z2067 57),Z3463,Z4132⟩,⟨Z777,Z2347,Z3724,Z777⟩,⟨(R Z1313 u58 58),Z2660,(R Z3949 u76 76),(R Z1313 u58 58)⟩,⟨Z1729,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4027 u90 90),Z1729⟩⟩⟩,⟨⟨⟨Z141,Z1850,(R u64 Z3278 64),(R Z4067 u96 96)⟩,⟨(R Z570 u28 28),Z2194,Z3570,(R Z4156 u114 114)⟩,⟨(R Z995 u28 28),Z2379,Z3791,(R Z995 u28 28)⟩,⟨Z1511,Z2793,Z3973,Z1511⟩⟩,⟨⟨Z288,(R u101 Z1933 101),Z3339,(R Z4093 u115 115)⟩,⟨(R (R Z647 u69 69) u73 73),Z2241,Z3641,(R (R Z647 u69 69) u73 73)⟩,⟨(R u7 Z1145 7),Z2435,Z3868,(R u7 Z1145 7)⟩,⟨Z1556,Z2888,(R Z3992 u84 84),Z1556⟩⟩,⟨⟨(R u71 Z366 71),Z2022,Z3432,Z4116⟩,⟨Z728,(R u101 Z2311 101),Z3670,Z728⟩,⟨Z1202,(R Z2615 u49 49),(R Z3927 u114 114),Z1202⟩,⟨(R u64 Z1616 64),(R u57 Z3013 57),(R Z4012 u115 115),(R u64 Z1616 64)⟩⟩,⟨⟨Z459,(R u57 Z2080 57),Z3509,Z4136⟩,⟨Z875,Z2358,Z3749,Z875⟩,⟨Z1447,(R (R (R Z2696 u84 84) u114 114) u115 115),(R Z3953 u76 76),Z1447⟩,⟨Z1749,Z3211,(R Z4032 u90 90),Z1749⟩⟩⟩,⟨⟨⟨Z159,Z1869,(R u64 (R Z3285 u60 60) 64),(R Z4071 u96 96)⟩,⟨Z602,(R Z2218 u105 105),Z3610,(R Z4161 u115 115)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2394,Z3817,(R (R Z1044 u5 5) u17 17)⟩,⟨Z1515,(R (R Z2802 u114 114) u117 117),Z3978,Z1515⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1939 101),Z3382,Z4103⟩,⟨Z678,(R u124 Z2255 124),Z3651,Z678⟩,⟨(R u71 Z1163 71),Z2463,Z3880,(R u71 Z1163 71)⟩,⟨Z1568,(R Z2909 u128 128),(R Z3997 u84 84),Z1568⟩⟩,⟨⟨(R u1 Z398 1),Z2035,Z3437,(R Z4121 u114 114)⟩,⟨Z758,Z2330,Z3708,Z758⟩,⟨Z1224,Z2647,(R Z3939 u76 76),Z1224⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),(R Z4018 u90 90),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z494,(R Z2140 u58 58),Z3515,(R Z4141 u114 114)⟩,⟨Z880,Z2365,Z3759,Z880⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R Z2722 u49 49),(R Z3958 u76 76),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩,⟨Z1773,Z3231,Z4053,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4058⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),(R Z2165 u105 105),Z3545,(R Z4147 u114 114)⟩,⟨(R (R Z943 u17 17) u27 27),Z2370,Z3778,(R (R Z943 u17 17) u27 27)⟩,⟨Z1501,Z2764,Z3964,Z1501⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3322,(R Z4077 u96 96)⟩,⟨Z611,Z2225,Z3617,Z611⟩,⟨(R Z1126 u85 85),Z2414,Z3824,(R Z1126 u85 85)⟩,⟨Z1534,Z2830,(R (R Z3984 u84 84) u96 96),Z1534⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 (R u7 Z1973 7) 37),Z3390,(R Z4108 u114 114)⟩,⟨(R u7 Z710 7),(R u124 Z2266 124),Z3658,(R u7 Z710 7)⟩,⟨Z1191,(R Z2486 u128 128),Z3907,Z1191⟩,⟨(R u91 Z1592 91),(R u57 Z2922 57),Z4005,(R u91 Z1592 91)⟩⟩,⟨⟨Z450,Z2054,Z3449,Z4129⟩,⟨Z774,Z2341,Z3718,Z774⟩,⟨(R (R Z1310 u28 28) u58 58),Z2654,(R (R Z3945 u76 76) u96 96),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1724,(R u64 Z3174 64),(R Z4024 u90 90),Z1724⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1842,(R u64 Z3272 64),Z4063⟩,⟨Z564,Z2170,Z3566,Z4152⟩,⟨(R Z991 u28 28),Z2374,Z3784,(R Z991 u28 28)⟩,⟨Z1505,Z2771,Z3970,Z1505⟩⟩,⟨⟨(R Z269 u5 5),(R u37 Z1910 37),Z3333,Z4085⟩,⟨(R Z625 u5 5),Z2234,Z3633,(R Z625 u5 5)⟩,⟨(R u7 Z1139 7),Z2427,Z3854,(R u7 Z1139 7)⟩,⟨(R (R Z1547 u90 90) u96 96),(R u64 Z2861 64),(R Z3989 u84 84),(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R u71 Z1999 71) 101),Z3424,Z4113⟩,⟨(R u7 Z722 7),(R u37 Z2294 37),Z3665,(R u7 Z722 7)⟩,⟨Z1199,(R Z2564 u49 49),Z3921,Z1199⟩,⟨(R u91 Z1598 91),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4009,(R u91 Z1598 91)⟩⟩,⟨⟨Z454,(R u57 Z2070 57),Z3501,Z4133⟩,⟨Z788,Z2348,Z3726,Z788⟩,⟨(R (R Z1314 u28 28) u58 58),Z2663,(R Z3950 u76 76),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1732,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4028 u90 90) u114 114),Z1732⟩⟩⟩,⟨⟨⟨Z155,Z1856,(R u64 Z3279 64),(R Z4068 u96 96)⟩,⟨(R Z571 u28 28),Z2195,Z3589,(R Z4157 u114 114)⟩,⟨(R Z996 u28 28),Z2382,Z3792,(R Z996 u28 28)⟩,⟨Z1512,Z2794,(R Z3974 u114 114),Z1512⟩⟩,⟨⟨Z289,(R u101 Z1934 101),Z3351,Z4095⟩,⟨Z652,(R Z2244 u60 60),Z3642,Z652⟩,⟨(R u7 Z1146 7),(R u64 Z2438 64),Z3875,(R u7 Z1146 7)⟩,⟨Z1557,Z2897,(R (R Z3993 u84 84) u114 114),Z1557⟩⟩,⟨⟨(R u71 Z369 71),Z2028,Z3433,Z4117⟩,⟨(R u71 Z742 71),(R u101 Z2317 101),Z3689,(R u71 Z742 71)⟩,⟨Z1205,(R Z2616 u49 49),Z3931,Z1205⟩,⟨(R u64 Z1622 64),(R u124 (R u92 Z3098 92) 124),Z4013,(R u64 Z1622 64)⟩⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u76 76) u90 90),(R u57 Z2083 57),Z3510,Z4138⟩,⟨Z877,Z2359,Z3753,Z877⟩,⟨Z1469,(R u37 Z2703 37),(R (R Z3954 u76 76) u114 114),Z1469⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R u64 Z3218 64),(R Z4033 u90 90),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨Z160,Z1870,Z3317,(R Z4072 u96 96)⟩,⟨Z603,(R (R Z2219 u105 105) u123 123),Z3613,Z4163⟩,⟨(R (R Z1046 u5 5) u17 17),Z2395,Z3818,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1516,Z2806,Z3979,Z1516⟩⟩,⟨⟨(R u71 Z320 71),Z1957,Z3384,Z4104⟩,⟨Z681,(R u124 Z2257 124),Z3652,Z681⟩,⟨(R u71 Z1175 71),Z2466,Z3881,(R u71 Z1175 71)⟩,⟨Z1569,(R Z2910 u128 128),(R Z3998 u84 84),Z1569⟩⟩,⟨⟨(R u1 Z405 1),Z2048,Z3439,(R Z4123 u115 115)⟩,⟨Z759,Z2332,Z3712,Z759⟩,⟨(R (R Z1229 u84 84) u96 96),Z2648,(R (R Z3940 u76 76) u84 84),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z3123 57),(R (R Z4019 u90 90) u96 96),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z497,(R Z2141 u58 58),Z3521,(R Z4142 u115 115)⟩,⟨Z881,Z2366,Z3762,Z881⟩,⟨(R (R Z1496 u89 89) u125 125),Z2753,(R Z3959 u76 76),(R (R Z1496 u89 89) u125 125)⟩,⟨Z1787,Z3237,Z4054,Z1787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
