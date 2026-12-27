import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2481345 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892911144) (lf 286725) (lf 286725)) (lf 55528357404707) (lf 55530505150469) (lf 57731273269289)) (node (node (lf 7379382255801213173892) (lf 17047224446) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160359) (lf 5436448837) (lf 1153052362329948336)) (node (lf 83418980840614172431630340) (lf 3691421747) (lf 990910679573102740) (lf 9445881518900173848766)) (node (lf 119859250970779) (lf 34638576050203) (lf 1144036915530023070) (lf 3211615))) (node (node (node (lf 1409359877) (lf 117659287601196) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 7822338331541218279556) (lf 1925227)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 909391) (lf 2056371)) (node (lf 47830836387863) (lf 12550824099) (lf 9076798002144061472918) (lf 3350935)) (node (lf 4228112411) (lf 1564735) (lf 15504023779) (lf 11543830572))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 44535120437257) (lf 15906726117)) (node (node (lf 11879587985) (lf 139652204838996) (lf 11879587985) (lf 11879587985)) (lf 4228259887) (lf 6107603027) (lf 8255266875)) (node (lf 7895918115861830975622) (lf 1499191) (lf 14832853203) (lf 3195163)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 128108474179749) (lf 14227767303))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 17114718443)) (node (lf 7748434236364146507923) (lf 1450033) (lf 50583239802900) (lf 140754267504860)) (node (lf 119309428007061) (lf 9076653869361651925142) (lf 1826911) (lf 3211591)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 131407143526567) (lf 10201194520)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 97926681115943859833552900) (lf 7047028777)) (node (node (lf 3020005381) (lf 1597519) (lf 3020005381) (lf 3020005381)) (lf 6789194545579406164104) (lf 7315628109) (lf 1007699)) (node (lf 99516071190661) (lf 3959873587) (lf 51682885648454) (lf 17249067201)) (node (lf 6241394701) (lf 549471593488007194) (lf 70375053164624) (lf 3211631))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 56630687899719) (lf 7449960491)) (node (node (lf 5435957261) (lf 139651399532616) (lf 5435957261) (lf 5435957261)) (lf 1053944578930204834) (lf 1958095) (lf 1126035161941164210)) (node (lf 84022336846697872777953286) (lf 3557179428) (lf 119311441666201) (lf 3326217)) (node (lf 6375858207) (lf 69823216705583) (lf 15504007331) (lf 12214919222))) (node (node (node (lf 73735) (lf 13087719478) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 468418346611146760) (lf 1941709)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 102157552558725185994768402) (lf 2056411)) (node (lf 13745371906056) (lf 34088551858198) (lf 9224371956933029675162) (lf 3309863)) (node (lf 2214846489) (lf 140200551866551) (lf 1062975421309026468) (lf 15301640199))) (node (node (node (lf 79790579942186610048679940) (lf 125356808634426) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 22542605918217) (lf 12175328519692063703106) (lf 140203773485287)) (node (lf 46730922074131) (lf 106114751783081) (lf 121510599237843) (lf 69826438225983)) (node (lf 7969822190145161576596) (lf 106115288719541) (lf 6376054815) (lf 3162443)) (node (lf 12013838499) (lf 811075) (lf 9076870068535266394310) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 102266124582956) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 125908377215173) (lf 15638257865)) (node (node (lf 94567664820356) (lf 14362894422) (lf 94567664820356) (lf 94567664820356)) (lf 8560118009301034107016) (lf 15906513101) (lf 679987)) (node (lf 810731505810817156) (lf 3959840787) (lf 122610110881991) (lf 3187075)) (node (lf 50579682574348) (lf 1581243) (lf 70374918848544) (lf 3342703))) (node (node (node (lf 9463472261) (lf 13087703092) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 127008023060679) (lf 16040943843)) (node (node (lf 3288604689) (lf 15301640271) (lf 3288604689) (lf 3288604689)) (lf 59926672416781) (lf 5436416017) (lf 16577781975)) (node (lf 118207768879251) (lf 3557064724) (lf 119311374549144) (lf 3244303)) (node (lf 12819112095) (lf 11732412989545260630046) (lf 59930162520133) (lf 1572999))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 119311039013063) (lf 1957999)) (node (lf 1812127763) (lf 12819243183) (lf 14698602707) (lf 17114816699)) (node (lf 101715094462613) (lf 101717107957927) (lf 6241869909) (lf 3309873)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 61029808136231) (lf 92369177608216))) (node (node (node (lf 92919001325701) (lf 1597632) (lf 92919001325701) (lf 92919001325701)) (lf 468400752277372964) (lf 1925325) (lf 16040960177)) (node (lf 1677893637) (lf 11879686313) (lf 121510599237829) (lf 576530578674532414)) (node (lf 1269787) (lf 106115288719513) (lf 69825364418591) (lf 3342667)) (node (lf 15235080355) (lf 1859779) (lf 9076870068535266164902) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 109962706092076) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 15638241449)) (node (node (lf 1302673) (lf 17046683715) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 8707854109071898083468) (lf 2023635)) (node (lf 1237015) (lf 12148170899) (lf 9076798002144061571270) (lf 3260675)) (node (lf 2214846487) (lf 1581237) (lf 6778806307) (lf 10201653272))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 8412526040113556504708) (lf 1646665) (lf 59930565189677)) (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 11879686315) (lf 14027399313) (lf 2056315)) (node (lf 100615985488019) (lf 12416622757) (lf 6376087635) (lf 3195157)) (node (lf 14966579355) (lf 140200686117051) (lf 468429893160960036) (lf 13422878792))) (node (node (node (lf 1122313) (lf 12886425658) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 114912455598217) (lf 69826438291503)) (node (lf 10403094675) (lf 16040452267) (lf 1744981) (lf 2056413)) (node (lf 119307280507017) (lf 135802505322663) (lf 6241820749) (lf 3350935)) (node (lf 1335331) (lf 12953575585) (lf 495453140528185382) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 14228652116) (lf 110511187435657) (lf 110511187435657)) (lf 97318121824421) (lf 1925315) (lf 17248886961)) (node (lf 46732801155093) (lf 11879653521) (lf 990910679573217476) (lf 9445881521099734106334)) (node (lf 10404369013426501148690) (lf 101716973658265) (lf 140202699612319) (lf 3227987)) (node (lf 24741763391523) (lf 55531042054213) (lf 57731273498697) (lf 11274838056))))) (node (node (node (node (node (lf 286727) (lf 116559507521576) (lf 286727) (lf 286727)) (lf 55528894275619) (lf 55531042021381) (lf 7047258185)) (node (node (lf 7379454313395251101828) (lf 13422362691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318121808009) (lf 6241787981) (lf 1153052362061512880)) (node (lf 99516071190675) (lf 3959857203) (lf 1761367) (lf 2105473)) (node (lf 119859250946194) (lf 549473243359494186) (lf 1144036915261587614) (lf 3244383))) (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 8412634141899923931268) (lf 7449976939)) (node (node (lf 927837191354318982) (lf 117661166649416) (lf 927837191354318982) (lf 927837191354318982)) (lf 837765199746654370) (lf 1712335) (lf 1859795)) (node (lf 47832447000599) (lf 12550824083) (lf 9076798001593970114710) (lf 3178761)) (node (lf 6375596059) (lf 34638576148527) (lf 15772459235) (lf 12080021511))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (lf 56628003282983) (lf 468418346611163204) (lf 1941733)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 7449485359) (lf 5704933395) (lf 8255135803)) (node (lf 7896026205551422750854) (lf 34638307680279) (lf 16846135515) (lf 3244315)) (node (lf 1318945) (lf 140200686117023) (lf 1062977070778040516) (lf 14228185172))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 17114718439)) (node (lf 1220629) (lf 26941189365801) (lf 46734747664404) (lf 2089087)) (node (lf 119307817394313) (lf 9076626847213796245654) (lf 6376087639) (lf 3227975)) (node (lf 3615787041520735256611) (lf 565315) (lf 127008828350631) (lf 13892780056)))) (node (node (node (node (lf 1204357) (lf 139649252048936) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 117111747322053) (lf 15638257893)) (node (node (lf 5167751181) (lf 14227767363) (lf 5167751181) (lf 5167751181)) (lf 8560118009301034123428) (lf 3984911095072614285324) (lf 1007667)) (node (lf 117108257235077) (lf 3691405347) (lf 51682885648406) (lf 17249067201)) (node (lf 17593931038732) (lf 4501284809600976371738) (lf 51683221176352) (lf 3244399))) (node (node (node (lf 4630683653) (lf 102266661453876) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 98530627489893313900199942) (lf 4501501009324950700074)) (node (node (lf 2214731785) (lf 14227767375) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 1712209) (lf 17114783975)) (node (lf 84023517438318590189256710) (lf 3557179412) (lf 119311307448473) (lf 3195149)) (node (lf 3468267126628559306774) (lf 69823216705567) (lf 15772442787) (lf 12482723847))) (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 114912455614661) (lf 1941677)) (node (node (lf 1543675923) (lf 139653278580836) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 14430150867) (lf 2056379)) (node (lf 17593863946248) (lf 30239925518358) (lf 1810525) (lf 3195179)) (node (lf 270361) (lf 140200551866543) (lf 1062977070777794724) (lf 15301927012))) (node (node (node (lf 79791760533807327459983364) (lf 126456320278586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 1695949) (lf 140203773485231)) (node (lf 3556941843) (lf 11879702697) (lf 121510330785989) (lf 576530579479969886)) (node (lf 7969822186296669536392) (lf 101717107974313) (lf 8523603999) (lf 3195211)) (node (lf 15235063971) (lf 1614019) (lf 9076870068535266394278) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 12886310956) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 117111478853765) (lf 15638257833)) (node (node (lf 112161729912964) (lf 15301640259) (lf 112161729912964) (lf 112161729912964)) (lf 1400875) (lf 14832738501) (lf 67076786634802)) (node (lf 954862087250813074) (lf 12282405043) (lf 122610110881943) (lf 3195139)) (node (lf 50579279872012) (lf 1532085) (lf 1859683) (lf 3252619))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 7896134315035445444742) (lf 16040943787)) (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 486415151055323148) (lf 12396576851988690042896) (lf 16577781943)) (node (lf 100615985504407) (lf 12416622771) (lf 119311240331416) (lf 3260687)) (node (lf 14966595743) (lf 11732696719070832476190) (lf 59930162274341) (lf 1105987))) (node (node (node (lf 1237127) (lf 125356540198966) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 128107668906183) (lf 69826438324327)) (node (lf 5570224147) (lf 16040468655) (lf 14430134419) (lf 16846250171)) (node (lf 119307280507029) (lf 105015642841255) (lf 6241820749) (lf 3211583)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 495453140528414790) (lf 94568200896536))) (node (node (node (lf 110511187370117) (lf 13423345736) (lf 110511187370117) (lf 110511187370117)) (lf 468396903785332744) (lf 1794255) (lf 16040927409)) (node (lf 3556974613) (lf 12953460909) (lf 121510599237781) (lf 572024230268092478)) (node (lf 3959676955) (lf 101717107875993) (lf 105785658223678075989245982) (lf 3178833)) (node (lf 12013887651) (lf 1613893) (lf 9076870067985174806694) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 11543371820) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 125907840311429) (lf 128108474212521)) (node (node (lf 1433745) (lf 17047249022) (lf 1433745) (lf 1433745)) (lf 58827831877675) (lf 663631) (lf 2023603)) (node (lf 30238247673875) (lf 12550856883) (lf 8191327264458147414166) (lf 3285391)) (node (lf 4228128799) (lf 1581229) (lf 7181492323) (lf 11274616839))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 44535120453701) (lf 59930162339885)) (node (node (lf 10805715081) (lf 117661971955796) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 941365585509941392) (lf 8523833451)) (node (lf 118209782145171) (lf 12416622741) (lf 6376087579) (lf 3211543)) (node (lf 12819095703) (lf 106115691372719) (lf 486445941139210276) (lf 1695751))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 127005338427555) (lf 119310502109321) (lf 13503516619794991923246)) (node (lf 12013707411) (lf 12819226791) (lf 46734814781461) (lf 2105581)) (node (lf 119307817394325) (lf 135802505322647) (lf 14832853205) (lf 3178821)) (node (lf 2617548835) (lf 12953526449) (lf 495452590436827174) (lf 12886147096))) (node (node (node (lf 110512261177481) (lf 14362869846) (lf 110512261177481) (lf 110512261177481)) (lf 92919941079177) (lf 1925339) (lf 1153052362330144976)) (node (lf 3556941829) (lf 12953460881) (lf 990910679573217428) (lf 9445881521099734106302)) (node (lf 120407194820755) (lf 106115288604825) (lf 140202699579551) (lf 3277139)) (node (lf 29139809902627) (lf 46734143692805) (lf 57731273498665) (lf 13087604776))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 97926090784102505085681668) (lf 7047258153)) (node (node (lf 7379454317793297612932) (lf 13423370312) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104984289445) (lf 6241755205) (lf 1153051262549885104)) (node (lf 117108257235091) (lf 3557187619) (lf 47834326425623) (lf 1056895)) (node (lf 2214813717) (lf 549473243359494170) (lf 6376005665) (lf 3318163))) (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 8412670172895966150788) (lf 7315742763)) (node (node (lf 1187857) (lf 125357748158536) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 1695943) (lf 1859763)) (node (lf 47832446984211) (lf 6863008549520194945170) (lf 119311441764553) (lf 3211529)) (node (lf 4228112407) (lf 34638576148511) (lf 15369789603) (lf 12080701492))) (node (node (node (lf 7231862348606289805445) (lf 12886392886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 468414498119122952) (lf 15906676941)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 7449468971) (lf 6107619411) (lf 2089211)) (node (lf 1253401) (lf 34638307581975) (lf 14967070931) (lf 3178789)) (node (lf 2214846489) (lf 105015911309487) (lf 1062977070778040484) (lf 14362001415))) (node (node (node (lf 40134926016521) (lf 116560715481146) (lf 40134926016521) (lf 40134926016521)) (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 16040911023)) (node (lf 1677893651) (lf 26941055115281) (lf 414377900465750036) (lf 69827243663455)) (node (lf 6789122479188201341064) (lf 9076653869361651826838) (lf 8523604059) (lf 3260743)) (node (lf 11208532131) (lf 581699) (lf 135805726941383) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 98967589650476) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 125907840344261) (lf 128108608659657)) (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118005452542083208) (lf 14027432133) (lf 811091)) (node (lf 117110136316053) (lf 3691405331) (lf 47834259308566) (lf 2105537)) (node (lf 414348759649124364) (lf 12819325099) (lf 70375053164576) (lf 3285391))) (node (node (node (lf 4630814725) (lf 12886376500) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 98531217785703672605851654) (lf 16040960235)) (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 5436448841) (lf 17114783959)) (node (lf 84023517546408279781031942) (lf 29140413874196) (lf 119311374647496) (lf 3162383)) (node (lf 10805829787) (lf 69823216672815) (lf 8634112179769926238370) (lf 12483354682))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 119310502125765) (lf 15906676941)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (lf 4058562945784431853606) (lf 14698586323) (lf 17114816747)) (node (lf 17593863929864) (lf 34088551759894) (lf 6241869909) (lf 3309867)) (node (lf 270353) (lf 140200551833775) (lf 1892455) (lf 15436144742))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128485) (lf 1679555) (lf 9372022478413690945710)) (node (lf 5704425491) (lf 12953460911) (lf 121510330785941) (lf 576530579479969854)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 69825364451415) (lf 3244363)) (node (lf 11476983971) (lf 1630403) (lf 8781695141208057757862) (lf 139648178307096)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 125907571875973) (lf 128108608430249)) (node (node (lf 9961593105864873607174) (lf 15302418532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438747504683) (lf 15906480325) (lf 2056439)) (node (lf 954862087049461892) (lf 12550840499) (lf 122609976631495) (lf 3227907)) (node (lf 50579682525196) (lf 1532077) (lf 6913040483) (lf 3187075))) (node (node (node (lf 11074084997) (lf 12080242740) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 9224444023324234498218)) (node (node (lf 5436219409) (lf 15436734566) (lf 5436219409) (lf 5436219409)) (lf 486413501586505740) (lf 14027432137) (lf 16577650871)) (node (lf 118208171548823) (lf 12148170917) (lf 1794139) (lf 3293455)) (node (lf 10671579287) (lf 11732696719070564040734) (lf 486445941139456068) (lf 1597575))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 119310502125705) (lf 61030076833839)) (node (lf 3025491222364862709779) (lf 11745452199) (lf 14698569875) (lf 2105595)) (node (lf 88520954929289) (lf 105015642841239) (lf 761941) (lf 3244351)) (node (lf 88521290481808) (lf 12953575609) (lf 495453140528414758) (lf 98966247473176))) (node (node (node (lf 110512261111941) (lf 1572943) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372936) (lf 1925327) (lf 17248919785)) (node (lf 5704458261) (lf 106114751733905) (lf 119311307415701) (lf 140204578693311)) (node (lf 3959644179) (lf 106115288703145) (lf 140202699612375) (lf 3342673)) (node (lf 8338730055520019054755) (lf 46734412161093) (lf 1908841) (lf 102265856147496)))) (node (node (node (node (lf 1089541) (lf 13892943916) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 125908377182341) (lf 15638012073)) (node (node (lf 1302663) (lf 13422420040) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 647239) (lf 2056419)) (node (lf 47830433718291) (lf 12282388643) (lf 9076798002144061571222) (lf 3293443)) (node (lf 6375612447) (lf 1482925) (lf 6913024035) (lf 11275395112))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 40136939708425) (lf 15906726117)) (node (node (lf 11879456905) (lf 125358553464916) (lf 11879456905) (lf 11879456905)) (lf 1433647) (lf 1728595) (lf 8523833435)) (node (lf 118209782210711) (lf 12148056213) (lf 4501428942933745877018) (lf 3227927)) (node (lf 14966579351) (lf 106115691372703) (lf 128108474425541) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 127005875298467) (lf 8560262142083443769540) (lf 13503584176538449985582)) (node (lf 14161191059) (lf 16040452263) (lf 51132995510293) (lf 2105565)) (node (lf 101715094446217) (lf 7010591510958326464662) (lf 14832804045) (lf 3195205)) (node (lf 2885984291) (lf 12953526433) (lf 128108608413863) (lf 13087473688))) (node (node (node (lf 110512261243017) (lf 15302393956) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1053962173398220994) (lf 1153052362330144944)) (node (lf 5704425477) (lf 7084346957107568115856) (lf 972894631594852500) (lf 9445881521099733975230)) (node (lf 102265185853586) (lf 833265998702641304) (lf 1144036915530088654) (lf 3342675)) (node (lf 55528088969251) (lf 55530236715013) (lf 7047274569) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 97926681079912863791333380) (lf 57731139051561)) (node (node (lf 3020038157) (lf 1695811) (lf 3020038157) (lf 3020038157)) (lf 128104447385737) (lf 7315497029) (lf 1007715)) (node (lf 117110136283283) (lf 3557187603) (lf 52232641372183) (lf 2105599)) (node (lf 6241394709) (lf 549473243359428634) (lf 6241787937) (lf 3195235))) (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (lf 125905692598437) (lf 1630279) (lf 7449960547)) (node (node (lf 2214731789) (lf 126457259802696) (lf 2214731789) (lf 2214731789)) (lf 1053944579064430763) (lf 1827023) (lf 1728691)) (node (lf 47832447049751) (lf 1482805) (lf 119311441764505) (lf 3227913)) (node (lf 6375596055) (lf 69823216705591) (lf 15772475619) (lf 12214255623))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 468418346611163144) (lf 15906676909)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 5839151123) (lf 2056427)) (node (lf 17593863946260) (lf 34088551858214) (lf 14967070875) (lf 3227943)) (node (lf 270367) (lf 105015911309471) (lf 1044961022799544484) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 117660227125306) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 876621) (lf 17114718383)) (node (lf 29138736029715) (lf 1369121227842879504) (lf 50583239688212) (lf 69827243663423)) (node (lf 7969714099905612644488) (lf 9076653868811560468630) (lf 8523604055) (lf 3342663)) (node (lf 11476967587) (lf 680003) (lf 131407143297191) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 100067101294636) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 112713432342661) (lf 128108608659625)) (node (node (lf 112711552868493) (lf 14362001475) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 14832771277) (lf 811059)) (node (lf 117110136283269) (lf 3959840803) (lf 51682885550102) (lf 3162371)) (node (lf 50579682574356) (lf 9224227823600260169882) (lf 70375053066272) (lf 3309935))) (node (node (node (lf 2508919334607006007301) (lf 12080144436) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 15906726115)) (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 5436448785) (lf 17114783927)) (node (lf 100615582834835) (lf 29140413874196) (lf 119311374647448) (lf 3211535)) (node (lf 10805829783) (lf 69823216672799) (lf 1876069) (lf 1572871))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 110514274869385) (lf 15906676909)) (node (lf 5570207763) (lf 11879702699) (lf 14295916691) (lf 17114816731)) (node (lf 88520954929301) (lf 279253416822489110) (lf 761947) (lf 3178801)) (node (lf 2214797329) (lf 140200551833759) (lf 61029808365639) (lf 17046757502))) (node (node (node (lf 92918464454789) (lf 1572931) (lf 92918464454789) (lf 92918464454789)) (lf 216195324652584968) (lf 1794253) (lf 16040960209)) (node (lf 46732801122323) (lf 97318390276241) (lf 117112149942421) (lf 576530579479838782)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 52232909938719) (lf 3260747)) (node (lf 12013854883) (lf 1728707) (lf 9076843046387410583718) (lf 94569274638376)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 125908377247941) (lf 15638241481)) (node (node (lf 1187975) (lf 15436636262) (lf 1187975) (lf 1187975)) (lf 58827026571307) (lf 13758931085) (lf 2023651)) (node (lf 954862087250813060) (lf 12148170915) (lf 122609976533143) (lf 3252619)) (node (lf 1302559) (lf 12953493677) (lf 7181475939) (lf 3219847))) (node (node (node (lf 13221568645) (lf 13893009460) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 2951695242168969035784) (lf 17046683727) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 486415151055273996) (lf 14027432081) (lf 1144050110474928310)) (node (lf 118209782161559) (lf 12148170901) (lf 6376104027) (lf 3326223)) (node (lf 12819095707) (lf 106115691405495) (lf 486445941139456036) (lf 13422362631))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 119311039013061) (lf 69826438324271)) (node (lf 10134659219) (lf 12819226795) (lf 8043744303020015894674) (lf 2056429)) (node (lf 119307817394327) (lf 105015642742935) (lf 761933) (lf 3277119)) (node (lf 105563922088080) (lf 12953575601) (lf 468430992672604198) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 1695936) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277356552) (lf 1794243) (lf 15906709713)) (node (lf 46730922074117) (lf 12953460905) (lf 121510330671253) (lf 140203773386943)) (node (lf 6107389979) (lf 106115288703129) (lf 122610245099679) (lf 3195219)) (node (lf 1351717) (lf 55530505183301) (lf 7047274597) (lf 12886278184)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (lf 125905424130211) (lf 8412670172896167502018) (lf 1049465172316979368)) (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 10994736881380318601250) (lf 778319) (lf 2056403)) (node (lf 30238650343447) (lf 12282388627) (lf 9076770979996205891734) (lf 3326211)) (node (lf 2080595991) (lf 105565599989932) (lf 106993846205060452603936802) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 56627600613411) (lf 44535120453641) (lf 1941739)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 3288719399) (lf 5839167571) (lf 8523833403)) (node (lf 6715326495144419672198) (lf 828761849185206420) (lf 14967087323) (lf 3277079)) (node (lf 14966841503) (lf 140200686117047) (lf 125909316706469) (lf 1695879))) (node (node (node (lf 40134925950981) (lf 109963645616186) (lf 40134925950981) (lf 40134925950981)) (lf 127005875364007) (lf 8560226109437932765320) (lf 16040943847)) (node (lf 10403111059) (lf 8781505959783715651750) (lf 50583239802948) (lf 1941725)) (node (lf 119307280490633) (lf 9076653869361651925158) (lf 121510666338508) (lf 3227973)) (node (lf 6644080675) (lf 12953460897) (lf 131407143526599) (lf 109961363914776))) (node (node (node (lf 6198790635083801870468) (lf 15436611686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824393) (lf 1679437) (lf 1071986469257216176)) (node (lf 5704687637) (lf 1466419) (lf 990909030104334484) (lf 9445881521099197104318)) (node (lf 119857371898002) (lf 1531963) (lf 1004422578034032798) (lf 3162463)) (node (lf 29140078338083) (lf 55531042086981) (lf 7047274537) (lf 11274936360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1632467c41109f1 0xd22468c54f0ac6 0x6a469c50b0d22 0x95c147447988f2) (w 0x1e4c3b648d58c26 0x235e00384690e2a 0x236604c809b07a1 0x236e1df83c9073d)) (q (w 0x11f246ec1190691 0xcaa46fc55b0aba 0x1c5c38a48e18602 0x1cba38bc0070e2b) (w 0x1c04a87130f2e 0x2240ba817311c7 0x16b2472c195031e 0x5411b48e783d6))) (q (q (w 0x2fc34242378016 0x23a630c82f90522 0x1654475c2090b6d 0x23be181832a91db) (w 0xa3a478c20d0651 0x1712479c2f900ee 0xca247ac647045e 0x81419448f78426)) (q (w 0x254390873691f3 0xd2a39bc7670e43 0x1c8a47dc5d50d1e 0x254036872d0f2a) (w 0xbdc0e883e091fb 0x2406265851891ff 0x1aa2481c2450ba9 0x132c28e4905899a)))) (q (q (q (w 0x24262b3858c920f 0x242e0da80df027d 0x1aa2486c4cf0d51 0x132c28f490f8d96) (w 0x244e1f984fc9223 0xd7c1b181bb0281 0x1cbc3cb876a922b 0x1bba48bc09508d2)) (q (w 0xde43fb4919874e 0x14ac0b5437786ee 0x185c41e491b821a 0x247e17b867c923b) (w 0x217642e87ad0035 0x6a490c4cf01c1 0x223400d4923820a 0xde41bd882c911b))) (q (q (w 0x1d2e3cb874a924b 0x249e295810502d5 0x246e416891b10f1 0x24a617882f71025) (w 0x139a3a0c7970e81 0x12fc271492b8aaa 0x169449184fc925b 0x123421249238d46)) (q (w 0x8e2497c46308c2 0x24c6148828f03ca 0xa3a499c2e90145 0xd7249ac2e904a6) (w 0x6c405149378776 0xd7249dc2d11273 0xd9249ec24f063a 0x24dc1dd893f8d36))))) (q (q (q (q (w 0xfb4230493784a6 0x250e00d894187d6 0x25161df86af0df5 0x251e2ca85f70b71) (w 0x2526127831d06c5 0x13f24a5c4110b8d 0x1ac428f494d899e 0x1e343b2494f8862)) (q (w 0x254633186fa8ecb 0x1b824a9c6c50dc1 0x17124aac4950926 0x193c2e249578c86) (w 0x256e2d085c292b3 0xa3a4aec21f0519 0x94c051495f85d6 0x258e1db836092c3))) (q (q (w 0x259614781e50521 0x259e1e083c30145 0x25a636386c908f9 0x1bba4b5c3c906c1) (w 0xe9c440496d8ace 0x25c6321887c92df 0xcfa4b9c6af06c1 0x1dac23449758456)) (q (w 0x25e62d285c492ef 0xd824bdc4310a45 0x10442e1497d8d6a 0x26061d3834892ff) (w 0xb4e16e82d3051d 0xe0a4c1c68b0ddd 0x1a4427149858d7e 0x110a4c3c0f90656)))) (q (q (q (w 0x142a4c4c445015e 0x151c2c0498b897e 0x189c2da498d8372 0x1a8c2f7498f8c46) (w 0x10ca4c8c431129e 0x1c4a4c9c4370c2a 0x16542db49958f2e 0x4dc218851e932f)) (q (w 0x1c443b484689333 0x1da625c80a28e23 0x266e17d82ed0145 0x1bea4a8c6c512a1) (w 0x267e331899d877e 0x2686039841308c1 0x170a4d1c10b09f9 0x28a4d2c63d0b46))) (q (q (w 0x87c2e249a785d6 0x26ae26684f89353 0x28a4d6c1f70651 0x18fc33d49af8266) (w 0xee411382a29363 0x18d42e2825104aa 0x19a432085eb0df6 0x171a4d9c6c50b42)) (q (w 0x171a4dac22d083a 0x26de2d084110c1a 0x28a4dcc4cd09fd 0xa324ddc1b30182) (w 0x1e343ab49bd845a 0xdec1f047578e66 0xcc24dfc1d305ea 0x156c4dc49c181f2)))))) (q (q (q (q (q (w 0x91430082729373 0x17ec12282709387 0x12c026834a938b 0x27261228346938f) (w 0x1ac4218860d0bdd 0x4dc1b149cb8b42 0x125401b8420939b 0x8b414685c50b8e)) (q (w 0x183c4d449cf936a 0xc0c47c49a98b42 0x274e033814893a3 0xaae16a81ed0555) (w 0x275612083a3068d 0x1c6e234871b0edd 0xd7a3b7c20704ed 0xe424c49d7849e))) (q (q (w 0x187434249d9881e 0x27760aa828893b7 0x13824efc2f70d09 0x3fc19549e18aaa) (w 0x21b44f2c30313c7 0x279e36288410d96 0x17124f4c0f909c5 0xdcc1b049eb8c1e)) (q (w 0x19c0a649ed826e 0xd824f8c1cb13df 0xfe427349f3826e 0x16e434684e293eb) (w 0x27e62aa89f493ef 0x4dc28f49fb81fe 0x27fe1cc888093fb 0xd8a3b6c76d08d1)))) (q (q (q (w 0x38c4954a018276 0x281607a89f09407 0x279a503c60b0b89 0x170a4f3c6c513fe) (w 0x1934504c40d0c2e 0x283625f84e09417 0xd7a507c68d0b6d 0x4c40704a1184ae)) (q (w 0x13e40b084fe9427 0x19242e141618d3e 0x285e079832a942b 0x111250cc9ff1081) (w 0xe841f04a1b87e6 0x287e07188ee943b 0x13fa510c6c513fd 0x174a50fc69f143e))) (q (q (w 0xc0c47b4a238b2a 0x21b45108841144b 0x22041cd88270d96 0x105c50f4a278d8a) (w 0x28844208a271196 0x237c4b486cb10da 0x1b1c44d89e71182 0xca246fc6c51172)) (q (w 0x123434249698606 0x1cbe3978094943f 0x51a510c0e30655 0x1642513c1cb0246) (w 0x10a42eb4a298396 0x28b609183489457 0x1382517c24f1229 0x28ce1968a318d22))))) (q (q (q (q (w 0x28d608f811b11c5 0x235a51bc68909c1 0x13f251cc59b0b3a 0xd9a51dc33f0d4e) (w 0x9ec19f4a3d8742 0xb6c49c4a3f86ba 0x111a49cc36306c2 0x156c2a44a418962)) (q (w 0x132c29284fa9487 0x13ec22d84fe948b 0x292634c84f8948f 0x11a2525c3010695) (w 0x28c419547718ee2 0x1602526c0ff1463 0x293e28f852109a2 0x1b8249bc36f126d))) (q (q (w 0x294e34a8a518c92 0x295635585a90d51 0x295e35586630bd1 0xa3a393c7930e4d) (w 0x1e4c3af4a5980fa 0x1e5438780068ebf 0x13142b1850894b7 0x297e03d828e94bb)) (q (w 0x8b42e24a6185f2 0x299631982a494c7 0x19b2533c6b50d51 0x1472534c5a10b46) (w 0x28a535c1190ac2 0x168452b4a6d8f5a 0x26f603a89bc94df 0x1a0a538c4bf0a19)))) (q (q (q (w 0x1bfa539c4a90946 0x1fa237fc7010d2a 0x4dc0b647018426 0xf341e780a294eb) (w 0x24ce17a893294ef 0x29e63fe85ff114d 0x29e430485fd1011 0x29ee18088f894f3)) (q (w 0x29f61098205100d 0x1bfc53fc3a11391 0x129c4268801116a 0xeec0514a818952) (w 0x123c22e4a83877a 0x14fc28c4a858926 0xfc08a4a878a82 0x2a2e129835e9513))) (q (q (w 0x2582546c12f02c9 0x25861b0835f0266 0x136e34684db0b71 0x2372547c4bf09bd) (w 0x16423148dd8742 0x2a4e18088f09523 0x2a5630886630d05 0x208a212c3eb0849)) (q (w 0x141c2eb4a97841a 0x1cce3c687329533 0x14823abc7570129 0x138254dc6b10862) (w 0x1a642904a9d8d1a 0x19a437d451b8a36 0x191c11385ca8a43 0x2a8632885f2953f))))))) (q (q (q (q (q (q (w 0x2a8e2c4843b0a11 0x2a9638586630cf9 0x245a553c4db09bd 0x1bfa2b6c5710ada) (w 0x7bc35445718772 0x2aa632385ca83df 0x1bf2536c86314d9 0xd822a1c5430a7e)) (q (w 0x1e22555c6b5027a 0x11a432d876b0f2e 0x1c38a874288d3 0x1dae347832c8e2b) (w 0x86438787950e89 0x4ec1b04219800e 0x1d1634785b68e1f 0x110a49dc0c11275))) (q (q (w 0x9141394aad87f2 0x2ac60378288955f 0xec2389c713000d 0x265439d47578eae) (w 0x2ace0958995800e 0x142a399c7330129 0x17a255ac4bf0246 0x175255bc6b10862)) (q (w 0x1c2c1f04ab98b2a 0x14c4854abb877e 0x2636253898c9217 0x21216cc2d914c9) (w 0xfb421a408580a2 0x19b6254866c886b 0x10da219c3ed0865 0x129c2be443787da)))) (q (q (q (w 0x160e25385828afb 0x16b22bfc4a70afd 0xfc447345ad87e2 0x108e1f5842291cf) (w 0x135a20fc3eb083d 0x129c2c044d787de 0x99602a82648b03 0x98a130c05504c1)) (q (w 0x14c09f426380aa 0x50e0298142827f 0x12ea0a0c0530281 0x14404044bb8946) (w 0x1fe028807e8103 0x1082041c0510105 0x129c4dd442187d6 0x29962548a689377))) (q (q (w 0x4b2095c04b0255 0x13c215412d8096 0x10b6027842c8857 0x1a2217c04f085d) (w 0x12403540698092 0x1b6024806c80d7 0x1022202c3e30809 0x127c2b9440987c6)) (q (w 0x196e250865a8ae7 0x12ca203c3e3080d 0x128432e44b38936 0x167e1f4859e8cbb) (w 0x932264c3e70991 0x12c094424d809a 0x92e026824a8253 0x260249ac36f1269))))) (q (q (q (q (w 0xfb44c949818612 0x29a62fb89969327 0x290a4d0c52b1341 0x18745304a43899a) (w 0x23fe1bd88fe94c3 0x23f24c8c6b11321 0x17ec47648fd8092 0x24be4a0892e957b)) (q (w 0x28e2491c3f11245 0x1284234494187d2 0x26ce35589b288d3 0x28d24e7c00f139d) (w 0xdcc4b04a358096 0x1c7e38f800692c3 0x1a38cc719000d 0x1cc404a40078e3a))) (q (q (w 0x1cb639680948e3b 0x132204ac7350129 0x1dec26447318eee 0x1dde3be84c88e6b) (w 0x167a264c7790991 0x1e543bf459f8f0e 0x1cb63ca872c8ef3 0x1ce2395c7970e55)) (q (w 0x1e5c3ae47398f2e 0x1c4e3cb87128ebb 0x1cc23bdc79712ed 0x1e5c2cf47318f2e) (w 0x1d8e3c987628b3f 0x1d1a39ec7930e79 0x1e4c26447478f26 0x1c663c687188993)))) (q (q (q (w 0x252003c785000d 0x1d6439440958f0a 0x1c7e3ac871e8e53 0x6a1f8c3f10035) (w 0x11b400d43eb87d6 0xfbe1f7801a88db 0x6a1f6c3ed0035 0x222400d447788ee)) (q (w 0x1df6442801a8eb3 0x6a3bfc8170035 0x226c00d47858ff6 0x1e3644a801a8f0f) (w 0x6a3c9c8970035 0x20c400d47959122 0x1fee438801a8f2f 0x6a40bc8490035))) (q (q (w 0x5c23e401b8fba 0x3e007847c802f 0x11f200cc01908f9 0xf94215447d8f6a) (w 0x10b61f2842c8857 0x10aa217c3e5085d 0x1274216442b893a 0x10be24e842e885b)) (q (w 0x10ca21ac4a50869 0x129421b4433894a 0xfb602b83ec886f 0x11f23acc7bd0eb1) (w 0x12944c9447d8f7e 0x1efe3648a428f6b 0x1dfa3bec7b90ef9 0x1e743c2477f8f42)))))) (q (q (q (q (q (w 0x1e1e3e787868f0b 0x1e4a3c6c7cb0f19 0x1f1c3ca47938f9a 0x1f0e3e1888c8f2b) (w 0x1fea3cbc7a50f2d 0x1ea440b47dd8f62 0x6e3cc801a8ff7 0x13fa40bc60f1365)) (q (w 0x5c3e1483187d6 0x17b434b85f09093 0x21c618083468bdb 0x13fa442c3010691) (w 0x149c0a148898d4e 0x1a4a446c16f02ca 0x1cd438f88918b32 0x15942b387710e36))) (q (q (w 0x1be03780c6912b 0x225e18283070e2d 0x31a44dc1051425 0x1aa24bbc0790972) (w 0x1ac421a49938b46 0x18d24d9c51b0a3a 0x9da509c6690b4e 0x12c405b4a398412)) (q (w 0x1cdc21740b7810e 0x7e4139442f893a 0xb8c13a4737847a 0x28d2521ca350482) (w 0xa544714abf847a 0x2afe1208abe9583 0xba561c29b08d1 0x2241fd805f040e)))) (q (q (q (w 0x644244ac581fa 0x6400b885c9093 0x260455f8346958f 0x146255fc3a70612) (w 0x643bf4ac98d46 0xa6c46b4acb802e 0x1c3a6829c959b 0x146a3a6c629053b)) (q (w 0x1e3c32d4acf884e 0xb143148ad1812a 0x2b4e35f86ed0716 0x1f7256ac0f90655) (w 0x2b5e00c8017001e 0x6400b800f0f2d 0x2b6e26184e095b3 0x2b2a56ec0170f19))) (q (q (w 0x20743248acb801e 0xb9404382b695bf 0xa642ce81e2856f 0x1840e7814c95c3) (w 0x15942b5891695c7 0x6dc0df854895cb 0x2b1e0078ac695cf 0x181c574c3f913ed)) (q (w 0x2bb62ca85d695d7 0x10b2577c2450bf6 0x2b92578c71d0ec6 0x1dc2579c4b1095a) (w 0xfcc2dc4af58aa6 0x1afc4b64af78b26 0x2bee16d826295f3 0x278257ec36106c6))))) (q (q (q (q (w 0x4ec57e4aff81ea 0xc4c11182330fba 0x3c00b87fa95fb 0x2b62580c84d0032) (w 0x19343208ad9906e 0x12cc38887729607 0x16542fd85b6960b 0x109c32885e8960f)) (q (w 0x12c02481489613 0x2a5e1028a969617 0x2b5a586c4bf15fd 0x4641b34b0f90ee) (w 0x5d41c44b118476 0x212600788489627 0x152258ac0590299 0x12f458bc1710ac2))) (q (q (w 0x155457f818f0b1a 0x18342e14b1981ea 0xeac377460d881a 0x13042a684e09637) (w 0x6400b8784963b 0x8ec5504785801e 0x1e1640087849543 0x2c7e35f856b1635)) (q (w 0x2c861f383e90d25 0x2c8e250849f0dd5 0x6760cd819d0ddd 0x13842718485080d) (w 0x1cbc3ad87130986 0x69c58d4b258e5a 0x26540964b1b8d7e 0x15342b2853c932b)))) (q (q (q (w 0x14dc2704b278982 0x2c6c0a345378982 0x20b2594c6bf033a 0x2202595c8410e12) (w 0x138a596c70d0e0e 0x1a4a597c3e707c6 0x14dc29e4b318982 0x14de26081770aa2)) (q (w 0x2cce18783110e25 0x1dea59ac6390ef5 0x138c34983ff0b2e 0x2cbc00284c3164a) (w 0x173c2164b258e5e 0x159c28486930dd6 0x2c74592812d097e 0x1c743b187330e7e))) (q (q (w 0x2c8c3978b331646 0x1642592cb2f0d7e 0x1dec2a9892b0902 0x2cbc068812d0e76) (w 0x1c7c57a40d1963a 0x1a44187831109c2 0xb1432b80d10716 0x2c941d486ed15f2)) (q (w 0x51c0a6805b157e 0x2c8c58e81cb13de 0x2cbc5948b0b0d7e 0x127c2c740d195c6) (w 0x2244203438b8936 0x1c4438f875b061e 0x15542c64abf8ee2 0xfbc1f886a895eb)))))))) (q (q (q (q (q (q (q (w 0x120c24084e6964b 0x3460688b2c9667 0x12602580490295 0x211a59bc59d0bad) (w 0x9ca423cb210612 0x3d40684b3980ce 0x9c4011827481a3 0x2cf60e685909677)) (q (w 0x346068870d0fb5 0x2cfe0e481a5028d 0x1cba5a0c1fd0b6d 0x21625a1c3af075a) (w 0x2b52068c0d10e1a 0x2d164168ad58606 0x20341048a0f15fd 0x2c645814a0f907a))) (q (q (w 0xe6c56a8a0f0396 0x283e3708637168a 0x2d16285811906c1 0x2d1e36386c915b1) (w 0x19240e58b1915ad 0x1b841cc88770c7e 0x190c4114ad793ce 0x2d2611d85d49633)) (q (w 0x283e56b89e7141d 0x23bc5a5c6431079 0x181456b89e70dc2 0x2b724f3c0f5141e) (w 0x22cc3248019001e 0x5d41d48ad2941f 0x165c3bd8abf0e5e 0x100c569c68f0d1a)))) (q (q (q (w 0x29a42db82b707fe 0x25c41048aeb13ee 0x2c2c5948b230c6e 0x2b5e35f8537165e) (w 0x29a42db82b715a5 0x2b4e10486bf1646 0xb8c37682c904e1 0x2b4a56ec6bf0752)) (q (w 0xffc201872f166a 0x82457589f715ba 0x2cbc5858b291646 0x2b4e57186bf0a6e) (w 0x2c3c5048a0510e5 0x1b1c3648ad310fa 0x204c56b86e10d3a 0x20ca56bc399073a))) (q (q (w 0x1a745a38a09140a 0x2b4c41e8b4b0dc2 0x2b54416839b101a 0x19245874a0995ae) (w 0x2b5e172827695a7 0x283a504c0f51411 0x1b245874a0f8c86 0x18343708add8d8e)) (q (w 0x21fc43989710b42 0x1b82575c39910fa 0x20fc2d0860d168e 0x2bac5a5883d1066) (w 0x181430485ff15aa 0x21624f3c9e71412 0x190c3704a098732 0x2ca610689c095d7))))) (q (q (q (q (w 0x2bac4348a091056 0x2d1e1f985c8966b 0x7dc10689e910d2 0x3e419589c10d22) (w 0x1a7436b8a091056 0x34606889e7166a 0x1f6a07cc0ff0659 0x27943ea49e78732)) (q (w 0x34606887d913ce 0x1bba424c8ad1091 0xe6443c49e98ac2 0x2d361818a16966b) (w 0x21943f28b351072 0xe941a440d181a2 0x2d4630b8420969f 0x175a5a9c5a50b91))) (q (q (w 0x8f41384b558856 0x16c3b74b5783f2 0x25ea3b7cb570e2e 0xe643fb497b8d62) (w 0x2d6456a87f096b3 0x3443fa88030fa2 0x2b562cc8b4081a3 0x137a4e3c9c70f4d)) (q (w 0x1fea5a0c3e707c6 0x127c2c44b5b8632 0xefc4b94b5d8936 0x195e32b86ec92e7) (w 0x1bb23a8c75105cd 0x7ec3894b5f874e 0x16a412e85ea96c3 0x1c5a5b1c6110d66)))) (q (q (q (w 0x175a5b2c76d0b32 0x47c5a74b678d1a 0xc244ea4b4f8612 0x2da62cb85b493ab) (w 0x9c25b5c2c308d1 0x1a4a5b6c2c90586 0x22425b7c3110986 0x69c2c64891861e)) (q (w 0x165c47541998332 0x2dce26184e296e3 0x2c9a47ac5a111e9 0xe8c38e4b7582ee) (w 0xe9c57c4b77874a 0x2dee313869296f3 0x2df62da868d09bd 0x245a5bfc2dd04c1))) (q (q (w 0xfd62738b1d07ea 0x2c262848b090dd5 0x13f25c0c5670dd5 0x10442e38b838d46) (w 0xc2c18687128b8f 0x48408e88e2970b 0x1db42b7871c8243 0xc7418f83ea8adf)) (q (w 0x2e2615081f4970f 0x2e2e35a81371221 0x143c26387170add 0x131c46b456f8a1a) (w 0xdb41b14b8d898a 0x18e45b84b8f8626 0xd8412f89ae96e3 0x26be1b88a8306be)))))) (q (q (q (q (q (w 0x2e4602d80f10299 0x13ec5c9c0410845 0x1db25cbc4f9172b 0x258a5ccc42b0ec6) (w 0xbe44d349638636 0xb540f682a4934f 0x2e6e25a8498854b 0x2e7638987610855)) (q (w 0x13f25cfc41d07d5 0x18644ab4ba18a56 0x2e8e2ae8ac692af 0x13ea5d2c8df15d5) (w 0x15844d94ba78d4e 0x16842f74ba98232 0xc6418b8b9e9757 0x11e251dc33f1476))) (q (q (w 0x51a5cfc2210462 0x156c5d14bad8396 0xdac5174ba390c6 0x2c08b4baf862e) (w 0x159c2c441138226 0x2ec60218420822f 0x2c1a5d9c4270a1d 0x3cc4f84b07841a)) (q (w 0x19845d186e0976b 0x28b4348850a976f 0x104c4d14bb98246 0x2ef62ad84fa9777) (w 0x111a5dfc5a70d51 0x1af448b4bc180b2 0x2f1626584f89787 0x2f0a5e3c4bf0a11)))) (q (q (q (w 0x2ec42e14bc38d76 0x1a9c0df8aaa9763 0x146e28d851f149e 0x14640de80d7027d) (w 0x32c094413f8a3e 0xcc01f828c949f 0x2f2e07183309793 0x26741af86511691)) (q (w 0x1d141944b49877e 0x2f3e0e18164979b 0x175a5e8c1bd0285 0x2f4e12289c3087a) (w 0x21c25eac69909f9 0x245a5ebc5ef0476 0x39438b4bd98902 0x3a407b871297b7))) (q (q (w 0x29c62148a7081ef 0x175c08c84270a3d 0x8f44714bdd8696 0xbc433e48e38482) (w 0x2f7e180832885e3 0x2724122868f0ba9 0x2f8e1808a1697c3 0x163a5f2cb670a11)) (q (w 0x1bea055c0af0156 0x198c35586f9037e 0x2e2e2188b8a97cf 0x1022537c60b14dd) (w 0x1c144364409804a 0x2fae38288de97d3 0x1da654a8be70ed1 0x2a5632f85a70bd5))))) (q (q (q (q (w 0x2fb632f85a7156d 0x256a47ac60b11e9 0x1a3c2dc4bef8c16 0x3ac1954bf18652) (w 0x85c44b871317e7 0x1f42314bf58406 0x2fe634788f097ef 0x2fee38386ab12a1)) (q (w 0xd7a5fec3f909c5 0x210c12b86b306e6 0x21725ffc2ff0602 0xa24097831d00e2) (w 0x95c1b9836506be 0x5bc0d7816a90bb 0x300e1b988d49803 0x30161b9813302d9))) (q (q (w 0x1012603c5551499 0x28ca604ca5b0eb6 0x121c6044c0b81fe 0x3ac07d8305181b) (w 0xcc419485b70b72 0x1eac42d8c0b17f2 0x302e302820d0872 0xfcc071876b0b71)) (q (w 0x14023b5c4f909f6 0x2fe42dc83f31796 0x152c2aa88650a56 0x2f2e10686051816) (w 0x25444cd83c10ed1 0x25463628be70d56 0xca2605c6611289 0xdc43578b4905fe)))) (q (q (q (w 0x237c4a38bd31086 0x217c106860510b2 0x1b8c2ca87031796 0x181407f8ae89693) (w 0x2d245f44ae9841a 0x1acc4d74b498fea 0xf841708270935f 0x26bc1af81d30476)) (q (w 0x2f4e1b888630f5a 0xefc5e986a1133d 0x210a4cfc6ab0e06 0x1c14436899f1526) (w 0x181442c8b4910d6 0x2a8a4cfc7f5041a 0x149c27e4aa38ac6 0x153c55188670996))) (q (q (w 0xe6c4088b710eda 0x3ec1f983f70e2e 0x1a44182830701c6 0x218419483310b72) (w 0x181442c87ab10b6 0x217c5748865041a 0x1622574cbf91796 0x2ba25a4c54f0aca)) (q (w 0x30324cfc7f5133e 0xc1c2db85b915fe 0x2e443478691060a 0x216c0e5832d13e2) (w 0x1fd410686050f56 0x267e4cf87d901e6 0x23540fb8bdf1085 0xbdc1bd807d0522))))))) (q (q (q (q (q (q (w 0x1c5638a817895d3 0xf841b281af03a9 0x2354530807d1506 0xbdc1b782570d66) (w 0x285c57487d883ab 0x1c340ea88430602 0x180c2fb885f10d6 0x216443187ad0bea)) (q (w 0xe6c40841d5933e 0xca457fc21315d3 0x2f4e42c83011797 0x4dc35a85271221) (w 0x10d4551886717d3 0x302438b84390eda 0x1a44182830701f6 0xca419884870c72))) (q (q (w 0x21841098a69128e 0x21943d687ab10b6 0x17345e98843149a 0xd92574c85915d2) (w 0xba454180a30266 0x23521b2c37b05ea 0x95c359836506f6 0x2f4c4218ae910d6)) (q (w 0x1eb44318859133e 0x2ffc4d6885c981b 0xd9460680771506 0x2ba443582570d66) (w 0x218c3d68bd31086 0x1c523d6c99f10b2 0xc1c10b81990a76 0x51c0c7858d060a)))) (q (q (q (w 0x3cc0e58a170662 0x1eac42d87ad0fb2 0x3cc57f83308e2b 0x2bfc42c47ad90b2) (w 0x1b845c08b2c90bb 0x149c34f862310ce 0x225c28084ff0eda 0x38c07d863707e6)) (q (w 0x217419885b70b72 0x216c430868b0d1e 0x155c2a7854b0f56 0x1f6438a855510ca) (w 0x21645e581d50f5a 0x1c562cb8b6483ab 0x16323d5c23b0511 0x23da3d6c54f0aca))) (q (q (w 0x210c408885d8602 0x198c552899d0c96 0x1c0c46f86130d56 0x75417b870510da) (w 0x26724cfc859133e 0x210c31b86af176e 0x21b446f8bd314d2 0xe6c40882130e0a)) (q (w 0x75642c81d50e06 0x21ac0ea8c0710c9 0x1a342da41d5933e 0x28324cfc4e3133b) (w 0xc945924ae981fe 0x2bfe00b800f08fa 0x15225b2c2050fe5 0x2bfa06cc4d501b2))))) (q (q (q (q (w 0x10c42f84aff8032 0x98a2f8c6b10c2a 0x1baa5dbc2610d66 0x10a42b385d30d0e) (w 0xd7649f835c9797 0x17ba22ac4550865 0x1684116821f07da 0x280618f8a00927f)) (q (w 0x2f4e07f80f30fc9 0x10925ffc31d07d9 0x177421a4c0d806e 0x5a4019816c981f) (w 0x304e041816c9823 0x305618e825d06c5 0x305e2d3865f0be5 0xa4260cc1b50281))) (q (q (w 0xf8c2724c1b80f6 0x1f41484c1d87ce 0x308609c8360983f 0xd3e18483a7069d) (w 0x1be2316c62d0cd9 0x28a611c4a9094e 0x308618f8a831842 0x1cbc612c56b0ddd)) (q (w 0x199c37d4c279686 0x12542124c298782 0x30b611682909857 0x37c60c4c2f80ea) (w 0x306612b836281bf 0x275a5b3cb670a19 0xc7451749d7863a 0xa2c01a828e945f)))) (q (q (q (w 0x14c02a83629863 0x13ec24984229867 0x8a41f74c3589fa 0x1a9c19f4c37843a) (w 0x50261cc4cf186e 0xdc1444141863e 0x165412385d69877 0x1a143168682987b)) (q (w 0x30fe31b867c8c5b 0x31061b181bb06bd 0x310e1fb83fd11ad 0x28aa622c4b10891) (w 0x163a515c5f90b2a 0x4ec2914c478962 0xa6c3154c4989a6 0x28be00a8a2e9897))) (q (q (w 0x17aa576c5f915d9 0x27e2626c5a904a2 0x1a9c28c4c4f81ea 0x10406b83f098a3) (w 0xd7a629c4f909f6 0xf1618d8253078a 0x31565418aab0145 0x2452219c0570865)) (q (w 0x183c5d549159866 0x26f630d89bc9757 0x2e662b385651731 0x114e29184530a39) (w 0xd7a558c2251561 0x306a62bc3b70636 0x1acc5d542f585ea 0x17e42db4c5984ae)))))) (q (q (q (q (q (w 0x5c3c34c5b8b2a 0x16e262ec8b90032 0x5b262fc3fd042e 0x318604c80770286) (w 0xcac19480fb16c1 0x318e20884fc96c3 0xcfa632c0bb0105 0x31a60848c678452)) (q (w 0x16542fc83f90b71 0x31ae0f682628bf3 0x317645c800f18b9 0x10da21ac0570869) (w 0x15c3da443780ae 0x115602b84548f6b 0x2b1a607c055181d 0x20745654ac790c6))) (q (q (w 0x284e3668a129597 0x2fba58cc64b1631 0x18445f64bef8c86 0x312635a8c4897db) (w 0x2b7a500c6b51401 0x134c44d4adf8c96 0x10be027842e9137 0x2c9a306c5a10c19)) (q (w 0xc845c44b278d7a 0x281e2d08a069713 0x30a24fec6b513f9 0x186c6174c298e16) (w 0xbbe1778ab0985f 0x2b8240bc709102d 0x1b0c5ba4ab1861e 0x28be0098a2e95c3)))) (q (q (q (w 0x266249fc60f127d 0x26f44e749998a52 0x24e66198938937b 0x2e3205bc1cd016d) (w 0x545d749cf87ce 0x2546383895096eb 0x30825c6c3e31811 0x1a8c6294baf8022)) (q (w 0x2e6624f8b989813 0x14da572c49f15c9 0x127c2b645378d86 0x48602581208adb) (w 0x2bca471c04d11c5 0xf8c6214af3893e 0x2bf635a8afc9843 0xfd2551c4c51545))) (q (q (w 0xf8c55f43f5983a 0x225624f8894957f 0x307625284a90bd9 0x26625c4c5ab1711) (w 0x4c5ba49998d6a 0x2e661f28b9896eb 0x225257ec22b15f9 0x1dc0b248959642)) (q (w 0x84c4134b2186f6 0x314e2ad86e09887 0x14ac5c14c6d91be 0x28e25c1c97f0822) (w 0x260c4e446078c0e 0x31be1b883609473 0x31c603587290ecd 0x82e10581fb0e2d))))) (q (q (q (q (w 0xd7c0fa82d707a5 0x18fc5804c739882 0x31de31e85c498eb 0x17242e2849316a1) (w 0x31e604a878e96a3 0x31ee37782cb0dd5 0x267a5adc31716b5 0x124433e499f87f2)) (q (w 0x107444444918d06 0x31fe3508c2898fb 0x2b6a640c4bd09c1 0x3ec44b40e981d2) (w 0x2b6e35086e0912f 0xe9c1a34c8386c2 0x29060328a40990b 0xd1a535ca6b0ddd))) (q (q (w 0x181445e4c878d1e 0x18143f84c899006 0xf140514c8b907a 0x46c1a543c59882) (w 0x12a42b84c8d861a 0xcc03f4571894e 0xbdc5394c8f82be 0x84c4cb4a738c32)) (q (w 0x1c3443b49978bee 0x1b143838c229923 0xe644cb88369847 0x1a0c4598613116a) (w 0x12a443b82f714e6 0x324440e86370946 0x32c1a54a739002 0x324e1df86fe9923)))) (q (q (q (w 0x22ca539c64b14e5 0x8ec1384c9594d2 0x20741048605183a 0x325445a4c1d9166) (w 0xbcc40e8209183a 0x128c254868305c2 0x21dc38688b30c6e 0x324a60eca730c86)) (q (w 0x218a649c4a70952 0x21342b88a810612 0x22d22b8cc230d56 0x10f4139486391da) (w 0x25b42858509068a 0x1a3438288ed8ace 0x22bc47585bb0d0e 0x218c30886b1113e))) (q (q (w 0x22e442682090bea 0x132c08c852290c7 0x22b411d88af0696 0x1a341fc85f311da) (w 0x227c2c9868f0d0e 0x22d430888eb0b76 0x129c254870514d2 0x129e10485f5094a)) (q (w 0x129a476c3f90b75 0x21342b888b910c6 0x22ba253c8b304ce 0x2b943f1850917d2) (w 0xb8c1728067087a 0x17cc11d827104e6 0x16ec2c9868d07ee 0x12942548b7111d6))))))))) (q (q (q (q (q (q (q (q (w 0x22b435988870f76 0x1844104889f11da 0x324c45c8abd116a 0x11cc23a8adf094e) (w 0x19d42fa8a730c6e 0x190c43b88b3183a 0x27441c88ac6894b 0x11d42358399106e)) (q (w 0x1a04179881d08e6 0x1c3425184a50952 0x11ae386868085e7 0x2402179c2f310ed) (w 0x14142eb44738a4e 0x129e1848c8488eb 0xbcc40082f708d5 0x129425184a910ee))) (q (q (w 0x11ae122834c85e7 0x27ca251cac90be5 0x4bc1b144a58d6a 0xc4c1b6833e8953) (w 0x19d611589568ae3 0x9823ddc1190a1d 0x133c1f747e383da 0x207611182331003)) (q (w 0x163a41bc8970661 0x10a4284484d839a 0x21de38f876690c7 0x27b2443c0ff09c1) (w 0xd8a44bc6b50636 0x22b608c889f8636 0x120e2c684830b1d 0xa3a457c525119d)))) (q (q (q (w 0x2e4a459c0bf018a 0x22d627c84fb12aa 0x108a45cc40f08b9 0x191c4bf4037806e) (w 0xbcc05148cf8b42 0x2406179899a8147 0x258249cc2f31271 0xbcc4b3496185e6)) (q (w 0x266e1798a7692cf 0x2a0a49dc2f31275 0xbcc00c49ed85e6 0x5e17980168033) (w 0x269a007c2f3001d 0xbcc4d749a785e6 0x25461798950935f 0x1da228dc2f30a35))) (q (q (w 0xbcc62a476985e6 0x29ce1798bae93e7 0xd9253bc2f315fd 0xbcc499436585e6) (w 0xbce17983c49267 0x17221e2c4cb115d 0x1fba457c6a309d6 0x2c3a540ca7d152e)) (q (w 0x198c2f54a838aba 0x2bfe1d0835c9593 0x6940a54b938476 0x14c02a835c975f) (w 0x14c02b851e983b 0x192425a867a9847 0x32163838aea98ab 0x1402569c63f15a5))))) (q (q (q (q (w 0x184433d4c938826 0x97448a4c958cc6 0x25ae18d896a922b 0x254a64bc41117dd) (w 0x1e4a64cc55d0c9a 0x326e00b8019001e 0x327600b801907d5 0x327e20e841708fa)) (q (w 0x8d2650c4b30b11 0x18144524ca3801e 0x643ca4ca58c12 0x2ffa653c00f002e) (w 0x134c3544bff863e 0x15742ad8c5c9953 0x32ae12980a298bb 0x2eae12b8bff1755))) (q (q (w 0x183c2d089b50d52 0x13ec22684fe995b 0x17bc6188bfe995f 0x1722618c6a504ae) (w 0x4c3ee4cb18c82 0x21f2659c0110012 0x169c2f94cb597de 0x1ed42f54cb78cd2)) (q (w 0xfc14447b58be6 0x1c4608816b1276 0x26f630789bc9973 0x30c45e4893b02c9) (w 0xdcc12b835d06c6 0x1e40514bc980e2 0x32f64c98c9e9977 0x257265fc09b03ad)))) (q (q (q (w 0x266c4b0495d849e 0x9742f74cc19866 0x10cc2258c949987 0x29be537864317de) (w 0x19ec64ac0c50cf9 0x331e4d388d4998b 0x1a7c1b086f50a39 0x643c646f58d42)) (q (w 0x18d2664c00f002e 0x1dc0514ccb83e6 0x33360b4816f026a 0x2562667c0170035) (w 0x31425d4959844e 0x2adc33d867d12aa 0x3162d0860b17de 0x258a178c61305e1))) (q (q (w 0x7440514963826e 0x8c42e44cd183a6 0xbec3424231883a 0x1486366852099a7) (w 0x268a66ac25706c9 0x95c1ae49a3883a 0x190c0624cd786e6 0x29be3838a6e818b)) (q (w 0x333e0078019199d 0x149c5f48c1117fd 0x15746674cd9826e 0x95c4de8baa99b7) (w 0x262403449bd8d4a 0x43c5924bab888a 0x5448a4cdd820e 0xd4021845e922b)))))) (q (q (q (q (q (w 0x330e2d48cc299bf 0x31ca5dfc6c7177d 0x95c18985a9043a 0x8a461a4c7386d6) (w 0x11a43754ce1867e 0xd40414ce398f6 0xd604c81b102ca 0x190c2108043140d)) (q (w 0x2a9c4fa442197de 0x1acc60a4aa787f2 0x33962c08522982b 0x339e5f784930841) (w 0x2bc241bc8370651 0x159c5e34af1893a 0x120c2a6877a978f 0xc1c5f94ce98b1a))) (q (q (w 0x33ae105883697e7 0x28cc1f9820d1969 0x32d62aa80ff1256 0x2d84285873b149d) (w 0x2fcc34586890656 0x311e0e68c4699db 0x33ac6768c7b0e39 0x168443e4cef97e6)) (q (w 0x12f421d86a9131e 0x25b40d2850b0a1e 0xc6c36586bb1702 0x120c2c788590eda) (w 0x33bc0e38b1f0f5a 0x21cc2b38609188e 0x21e4293852b10f6 0x1c145f98ceb180e)))) (q (q (q (w 0x21bc3d788810fee 0xd040a2882d10ea 0x1a943da4cf18d66 0x1bac1d0865106be) (w 0x159c12b86b312da 0x33ce0ea88688f6b 0x155407f89f510f9 0xd8c43c8873137a)) (q (w 0x1acc09b85270a52 0x21624dec37304ae 0x1a2435f850b115a 0x159c12b86b30f6a) (w 0x155457447b590f6 0x1c144de87b4915b 0x33c41b9882d1102 0xd601a833e937b))) (q (q (w 0xc4c1b0839307a6 0x159c4c549f586da 0x40c08487dc95d3 0x305412f89f519e3) (w 0x1acc09b8529171e 0x2be442c49f586da 0x1acc1b083a10726 0x13fa67ac36d0626)) (q (w 0x9742ae846d0086 0xe843df835f161e 0xe4c5df896d02fa 0xcfc43c84bd0d12) (w 0x54c4c5850b0b06 0x33d408c812f0266 0x30cc4fa887b0ace 0x26f41b686b30626))))) (q (q (q (q (w 0x331a4fac8810e0a 0x95c5c78c4102b2 0xc4c1b68c3313ea 0x17124dec6b3137a) (w 0x2b624fac6430c2e 0x14465d4cf78c92 0x12c027850e9977 0x33ee241877099f3)) (q (w 0x149c67ecc0710f1 0x1ccc39f812899ff 0x131c4b681a51a03 0x143c28486590d12) (w 0x21cc2148bcb188e 0x159c45688790a56 0x1c142ff8cff10f6 0x1ebc44087f710fe))) (q (q (w 0xd040a2882d10ea 0x159c2844cff937a 0x340e1f283e7111e 0x31aa682c0ab04ed) (w 0x12b42c44c6b85aa 0x227c57d83609a0f 0x2bec5c74d098636 0x38c640852295f7)) (q (w 0xb6c1e98035037e 0xe4c5c78361086a 0xc4c35a81370a52 0x1aec63d403586da) (w 0x1cfc593877b0e66 0x7340c284810e76 0x138426f8199149e 0x12fc4c5858d0b12)))) (q (q (q (w 0x155401a887b0ace 0x21bc43a8341028a 0x26f467f87050f5e 0x29042638d00806b) (w 0x51458f85090a1e 0x10a43d788750682 0x1c145e586590ace 0xe4c42c4a4f8bfe)) (q (w 0x21ec4398a4f164f 0xd443c85270a56 0x26f443f87f719fe 0x1b942ea40359102) (w 0x27a429146e58d0e 0xd724f4c4bd0d12 0x2f3a655cc1d1956 0xfbc4184bcf81c6))) (q (q (w 0x33fe214850e9063 0x221a680c22d12ad 0x1ad44f488878aaa 0x342e4de8529086a) (w 0x155407f8c4707e9 0x2c7c1d486eb0ca6 0xe8444b88590d7e 0xd429488731a16)) (q (w 0x26f443f87af10ea 0x342e29388790e0a 0x175a686c8ad10f5 0x1a2434686ef1726) (w 0x17f42148b938a12 0x343443c852b10e6 0xd41b98d0b10f6 0x1c1441689bd10fe))))))) (q (q (q (q (q (q (w 0x34364c5887a9a17 0x21e42958cff10e5 0x46409b887b1a1a 0x33fe4de887f1a16) (w 0x10d429184bd110d 0x4dc293852910f2 0x15842b3887b0d6a 0x221e4de882d19fe)) (q (w 0x33fe10e82290f29 0x38c1fc897510f9 0x15544f484e109be 0x21e421a88730742) (w 0x1ad4293852906c2 0x26f4189803506e6 0x2bfc3774d0b8e0a 0x142457686890476))) (q (q (w 0x43419f822b10fa 0xdcc439852d0852 0x2bd2576c87b0626 0x1c141b981650386) (w 0x14ac43c807d0ace 0x2bd407189e095eb 0x2bb42958879097e 0xd4685887b0ace)) (q (w 0x1c144de887f110e 0x87411487dc937b 0x4bc0a9833f13c3 0xdcc4438313137a) (w 0x32fc1e94035806a 0x76c2eb48878362 0xd601a8880937b 0x2bb63538bff13f9)))) (q (q (q (w 0xdb457acc071059 0x32fe477885895ff 0x163a685c4830ed9 0x6cc0b340b5816a) (w 0x13f429f844f0b02 0x132c21a851d09f6 0x2e320b3c6b51222 0x4dc0b3444f890e)) (q (w 0x1db42ab819882cf 0x1aec35e8ced0a16 0x121e2b387050d12 0x194c0e387ad1a15) (w 0x31ec4b68b810762 0x2fcc6758755090e 0x21ec676c5670e0a 0xd040a281671a17))) (q (q (w 0x21bc43a85cd006a 0x20b457f88790f5e 0x34361bf87f706da 0x73438f87ad19f5) (w 0xca467780fb03f6 0x2e0432988ef17e6 0x5140b3887b0ace 0x21d42e680350682)) (q (w 0xc0c35f87af10de 0x59e3828859163e 0x20b457f88791a1a 0xcc2677c7f706da) (w 0x243c2d2887d041a 0x342c18e86b50996 0x21bc43a834106fe 0x1f7465f80e30f5e))))) (q (q (q (q (w 0x33bc071810b020a 0x2bfc41687f710f2 0x24e257fc14506da 0x4dc0b581690176) (w 0x1cc5ff40bb8d6a 0x2c940f8890e97ff 0x4dc265889f1866 0x33be365831b0d6a)) (q (w 0x21d41a0814519d9 0x20b41bf87af10de 0xc6c05d887b19db 0xe4c3fb803515fe) (w 0x5ac5ff843499f7 0x1ad409b851b0176 0x70c674873a97ff 0x194c5b781690252))) (q (q (w 0x262c5c085cf0232 0x1c140a28b1f178e 0x20b2094c5670d7e 0xb94682416782ce) (w 0x120c4688916978f 0x10444a687dc91a3 0x2d124a6c2330446 0xfcc27e84bd0d32)) (q (w 0x21f457c89470742 0x293c0fb8873129a 0x21e40b38313067e 0x2ffc43d85670252) (w 0xd41a08cfb10b2 0x21bc43a8aff0b9a 0x452094c7050fee 0x2a742eb416799de)))) (q (q (q (w 0x59c193891b0aaa 0x3412c83c71976 0x34241b0823b002a 0x17fc2e6831b113e) (w 0x4dc35a80e30fee 0x38c65f882c82cf 0x6fc640851c84b3 0x21e416d855507a6)) (q (w 0xc4c0868b8f06c2 0x109c21a816704b2 0xd435a81370a36 0x4a40718aff0b9a) (w 0x9662aa8a0c82cf 0x246e071810d10f2 0x246c4168ced197d 0x4a4071816710f6))) (q (q (w 0x2fcc67541298fee 0x132c2f1890e82cf 0xc6c09b83671222 0x32d443f45e38d66) (w 0x253641687f70252 0x21e2527c0ab04e9 0x8343b5494d929a 0x18242c0887d0ab6)) (q (w 0x147443983c70b42 0x132c5c585e3121e 0xf1e18d86b3026e 0x31ec1d881a50a15) (w 0x121c3aa86911306 0x1c142b3816711f2 0x121e1ca88128763 0x5141e3887b0762)))))) (q (q (q (q (q (w 0x21bc43a80350682 0xdfe43f837f0f5e 0x83443e864f140d 0x204c181832903ee) (w 0x7d21d8c85913a2 0xdfc1d843c78526 0x21fc3fb882d129a 0x4241f6437f8252)) (q (w 0x146c60a81030763 0xc4c35981370176 0x46467a45e386da 0x1c14327c5670a16) (w 0x156c541476b897e 0x25365df84fb121f 0x1acc4a684bd0c9d 0x21e4189810d0e0a))) (q (q (w 0xdfc2f1887b0ed6 0x4a6094803510fe 0x118a1bfc1370a35 0xe54406451b8972) (w 0x1dae3dd8b928c9f 0xf4a3ddc5a30c69 0x27404f8c1d113e 0x1aa24a6c05300aa)) (q (w 0x119408a85bf01ba 0x24ec0618c2f0522 0xc6c36588971272 0xdcc03e813702da) (w 0x26ec61740dd8c36 0x1a9c57682530a3a 0x4dc0b6836106ba 0x33ba44bc37300fa)))) (q (q (q (w 0x24ec06e8c2f124e 0x5b44a68897110e 0x3761b9807d026e 0x4bc0b680c31271) (w 0x118420a8943170e 0xdcc30d895d08c6 0x159c3b5489780fa 0x221c1ae494d8852)) (q (w 0x17dc2eb4887913e 0x25944a1489f8b2a 0x25362fe894c92bb 0x2a0e208861b08c1) (w 0x26844ae4a9d80fa 0x257603e861d134e 0x335c4a48cb907d9 0xdcc09b837f1402))) (q (q (w 0x21f257fc2570d66 0x109c06e889f913e 0x5b4443823b06fe 0x1ad409b803500fa) (w 0x2ffc1bf843506e6 0x21fc1b980350d6a 0x17f4214876a81bb 0x249c08587dc8ed7)) (q (w 0x1f41b9894902d6 0x4bc099895c910f 0x22b443c88871717 0x159c3b588730f62) (w 0x2572443c3730e0a 0x249c3ee893d0362 0x1f43d8837302da 0x22b443c8bbb1716))))) (q (q (q (q (w 0x1dac43988870d32 0x37421b887b0ace 0x4a41b9803510fe 0x37641687050f62) (w 0x1c1406e8aff0f69 0x4a41b980350f62 0x249c08583ec81bb 0x4cc49c8c04910f)) (q (w 0x25761b989a705f2 0x2bfe081812f02d5 0x2ffc1bf89490761 0xa421d8c373026e) (w 0x18744ae892f0452 0x225e44b831306e6 0x87461b83eb09f9 0x5ac19f8c6900a6))) (q (q (w 0x200461a492f821a 0x43419f821d0456 0x200603e807100a2 0x159c3b5889710e5) (w 0x1ec41d8843710f6 0x37457f887f0e0a 0xec601a812906e6 0x1f7410e891b067d)) (q (w 0xec435a8c6910f6 0x4a41b9803515fe 0x25321d8c0dd0626 0x1ad41bf48978e0a) (w 0x21cc21a889710f6 0xd443f83b100fa 0x1ed21bfc12906e6 0x37401a837f0bc6)))) (q (q (q (w 0xdfe382812906e6 0xdcc4008aff125d 0x3741bf83b18626 0xcc201ac0350252) (w 0x17e446540dd8426 0x30d402184fc8253 0xd601a888086ff 0x178e34986e70ba9)) (q (w 0x16e23dac24108d1 0x1284568491b8806 0xd2409288e2929b 0x2bcc221495d868e) (w 0x2c605880b495a3 0x28e42358c871531 0x2dfa05ac2450bfe 0x2a662f785e903ca))) (q (q (w 0x10b257fc1990255 0x23e4409487790ee 0x12c026834c96ff 0x2e4e07f88e09717) (w 0x1b945c28659184d 0x1b9612289c917c2 0x2ffe34888e3068d 0x88c23684df0192)) (q (w 0x281c21083f30466 0x21d4372887f17de 0x21e43d887af10de 0x24aa210c6430ad6) (w 0x2ffa1fdc0fd07f6 0xfe44fc84df01da 0x15ac258842110fa 0x21bc43a858d0b22)))))))) (q (q (q (q (q (q (q (w 0x21cc30483fb0aaa 0x12b43da46e590f2 0x162435d86bd068e 0x1bbc51c89830de2) (w 0x21cc30484210f6b 0x21bc01a88450e0a 0x1a4413483468843 0xfe455384df0892)) (q (w 0x1ed42c2842110fa 0x20b41fd86e5039a 0x21bc439860919fa 0xd443c8555108a) (w 0x71c4ae42698e0a 0x260c270802b039a 0x159c25f8a8f0b1a 0x21d4134852910f6))) (q (q (w 0x21e42aa884510de 0x82a1fdc705006a 0xe4c41644218986 0x1b9643c8c070b0b) (w 0x3fc519842109c1 0x257638e85850843 0xfec1d386e510b1 0xfee3fb8035108a)) (q (w 0xd1c16485571785 0x260c37887b5024e 0x159c62388d312da 0x1ebc43781668dcb) (w 0xeb442c871d0b0a 0x311c37283a7075e 0x1fdc43d88730ace 0x21d443787af108a)))) (q (q (q (w 0x149c29580350e0a 0x1a6c62843fb87f6 0x158432884a28f6b 0x8ec34589830dda) (w 0x128e358834d0692 0x128a519caa1068d 0x128e2188a9b0232 0x28e613a8b3b00d5)) (q (w 0x129a107c20f1235 0x91455c491b848a 0x137c1208bd89543 0x1af41a381cd038e) (w 0x16342c486890d76 0x2f662aa86ef1306 0x321c08c8acf0bad 0x2b3e12285ff08d6))) (q (q (w 0x2b3c43f84a304d1 0x2f642b0856710f6 0x21143d7886f10ea 0x9a643c8705006a) (w 0x21d42c681cd12b9 0x1c143d7886f0aaa 0x21641d683af10f2 0xd44228269074e)) (q (w 0x1644054818c8947 0x1c7426181cd02f2 0x3fc21084e10e86 0x128c2b285850aaa) (w 0xe9c1d783ad10b2 0x21143fb887904d2 0x1c1443a886f0f5e 0x4aa0c6c3fb006a))))) (q (q (q (q (w 0x327a134c4bf0986 0x12bc39044218ab6 0x128e32d84690f22 0x2bfa2c2c31707d5) (w 0x7ec38988850e76 0x2fcc1958bdf0052 0x21bc27d854b0602 0x288426585030f5e)) (q (w 0xd44228301028a 0x2f7c10284868e87 0x2b3e07188e092bb 0x1d0c1d3895d10b1) (w 0x1fdc382884507f6 0x21fa3a1c18d006a 0x2a6c4d9495d928e 0x272408c856110fe))) (q (q (w 0x1afc18489810dde 0x1ec4422839310b2 0x2a6e26580350e0a 0x2c9a57fcba90ddd) (w 0x20b454d8b27874e 0xd442283fb0e86 0x2bc23a1c18d0fee 0x90428484a3109a)) (q (w 0x1a2435d86bd024e 0x2d443886f10dca 0x1b962b3896d11a6 0xe9c42c839516fd) (w 0x21bc43a83010dca 0x1fdc38288450f5e 0x1b963a1887b006a 0x1bc443f84271465)))) (q (q (q (w 0x1a8c05a85091306 0x1622519c699097a 0xd1c2a582410946 0x13ec09386bb0d7a) (w 0x234c4b689830de2 0x21bc43a80b51466 0x43459385670f5e 0x1d0c43d86e5105a)) (q (w 0x1c14422818d07f6 0x221205ac0350fee 0x10a45f2418d94d6 0x1f44d942418c02) (w 0x40c269813102d6 0xd442243fb86f2 0x3be0778b728dcb 0x8ac19f86a512ad))) (q (q (w 0x1f742d289568e87 0x8ac3a181030212 0x137c157899c8e87 0xfe43018aa7130a) (w 0xe9c184874310fa 0x21cc1c9855510b2 0x4645e742af8a52 0x12fc4c584e10b1a)) (q (w 0x14b443d807d0ace 0xabc40947438e0a 0x20b42aa8743073a 0x33f437280b5124a) (w 0x26344d942af90f2 0x26763018aa68e87 0xfd2511c5f71445 0x2bcc2c881cd030a)))))) (q (q (q (q (q (w 0xcf460041858aaa 0x1874147828d134e 0x8ec0c2887300fa 0x1ec43d7886f10ea) (w 0x12bc59e41858dde 0x1cec39f877b0e66 0x5140c2834f0256 0x15543d7886f10ea)) (q (w 0x5d458f83a70d7e 0xe144c282950536 0xc241d386bf15c2 0xe4c42c839d1026) (w 0xe4c42c83a715f2 0x2d46038925105a 0x21e415787050dca 0x300406081d6830b))) (q (q (w 0x2fd441b40c182de 0x2f12157c72f0e3a 0x4c42c2434f972a 0x5a402880711002) (w 0xfd61bc810d02de 0x161619f822b19c1 0xfea372c1b30b01 0x200449743fb8022)) (q (w 0x17741484a3386f2 0x2eec0608289086a 0x308c1f581550452 0x1a6c18b87b50a3a) (w 0xfd437283fb1466 0x132c27e84fb0ab6 0x1612060c379021a 0x434400892f099e)))) (q (q (q (w 0x76c0cc8ab287eb 0x204a1fdc871110a 0x177643e83950426 0x1b9626585271346) (w 0xc8c09887431135 0x2e223a1c4cb0a4e 0x1d0c2e287dd0502 0x1b9461a86410b46)) (q (w 0x7dc1fd83a710b2 0xcac5f980fb0652 0x1ec43d7886f028a 0x211438285030602) (w 0x156c2ae8b0f0a96 0x61429384cb09f6 0x1dda140c035016a 0x34c29c87438e3e))) (q (q (w 0x165434988850dde 0x169c5eb45398602 0x14e443f86b10862 0xe5442c86bf0c3a) (w 0x85c10182131026 0x140c3d7886f17be 0xe5447b88128407 0x80c1d38859042f)) (q (w 0x2c3c140841110fa 0x13f427d855b0aba 0x132c18084d9016a 0x211438281850a4e) (w 0x21141808a21006a 0x168c4ab4281806a 0x21643728c350a73 0xca41fd81f7074e))))) (q (q (q (q (w 0x5141958bf301f6 0x140c18087af10de 0x2d42a588450e0a 0x15742ad8b0f006a) (w 0x614265852709f6 0xa84190838e87f7 0x1f741d083a710b2 0x21f4098817f0406)) (q (w 0x2eec208816b1802 0x2c3c36383fb00fa 0x13f427d855b0aba 0xd442284d9016a) (w 0x1c140c285270996 0x21141808a210502 0x311c397417f806a 0x49409382c90e26))) (q (q (w 0x21c444286f103b6 0x121a101c0290ace 0x2fcc397871303fe 0xebc1d68859188e) (w 0xca40148203074e 0x1ebc43788750656 0x5fc43d85670602 0x80e3828035108a)) (q (w 0x21ca140c603131d 0x61429582a18406 0xd4567884487f7 0x17b430a82a0890f) (w 0x142421385d110fe 0x1bc411d86890ca2 0x159c05a887112da 0x5fc43d8035108a)))) (q (q (q (w 0x13345de42a18e0a 0x109c54185dc8dcb 0xc04194807d0a12 0xaba2eec035108a) (w 0x21f42c4858d0166 0x13f427d84110a96 0x80c43985dd097a 0xe9c1d783ad10b2)) (q (w 0x1c1424383fb0542 0x1ebc4378875016a 0x159c0c28035108a 0x5fe416817f10f6) (w 0x80e3828af910f5 0x1c1457c42a18a4e 0xa840608202855f 0x21141c98859074e))) (q (q (w 0x2d40c2817f006a 0x168c3208a62806b 0x3062d18cb0816b 0x5fe18c8103067d) (w 0x248a0c2c06511c5 0x25fc5c182038216 0x26dc40e84fc8543 0xd444043fb8822)) (q (w 0x1af42b286ee806b 0x1776043818a890f 0x52a3bbcce715d5 0x1ca43ba47b58156) (w 0x2ccc22084b300da 0x139c2c8814d015e 0xb1e16385d48e53 0x1c8457287751941))))))) (q (q (q (q (q (q (w 0x53401287288eeb 0x182413b48019256 0x191c342481d80ce 0x21c611189788c8f) (w 0x174a442c6b31421 0x29a244dc3e507d2 0x1dc0b7492f8c6e 0x263e127828a92f3)) (q (w 0x18744d38c1b0145 0x2844129828a9423 0xba519c61d134e 0xbe044821500ba) (w 0x16b202ec06704e9 0x1ad44e6462f8c5e 0x298e588814a939b 0x28a535cb850691))) (q (q (w 0xcaa09ec053027a 0xe4c3274a83860e 0x139634684e48c9f 0x2d6a4acc5a112b1) (w 0xb543f14a9b8626 0x2a9e2d78b188fc7 0x32da567c6b31985 0x1aac2904af98d56)) (q (w 0x25ae357896a8a43 0x2c82588c0531811 0x182c4674b2183a6 0x258e1b88962919f) (w 0x2eea593c37918d1 0x13c5784b338a56 0x1bd635786f4809f 0x2452578c69b1861)))) (q (q (q (w 0x1acc66a4915863a 0x2d6e1b98cc0967b 0xbca2fdc5fb1541 0x245e442f39866) (w 0x2dce3598cac9543 0x31ca5bfc0091971 0xfa438a4b838d66 0xfd61bc83f48e2b)) (q (w 0xba251c4a10945 0xe2c468402f87fa 0x1dd65ae877491a3 0x24524b1c6b512c5) (w 0x1abc5ad49158d66 0xbce18d82f296b7 0xba550c6b31541 0x183c4ac402f81e2))) (q (q (w 0x67c4c1834892b3 0x64592419f8346 0xdac4be4b5d801e 0xdac3598c1892fb) (w 0x2e561b588849713 0x211e42d86bf108d 0x2ea607086991271 0x2eee2fe85f71149)) (q (w 0x4260848233067d 0x6125dec64918e9 0x327c27c418580be 0x13e42de86a89793) (w 0x2f3e02183ea8b7b 0x182c50385c3159e 0x42c6494bd78b42 0x18744d3896497b3))))) (q (q (q (q (w 0x252c10185c697cb 0x171e208861b0407 0x11125fac5a318ed 0x2bfc4c04bff87fa) (w 0x1b4c4c94aff8d7e 0x148c48585488da7 0x306607983309813 0x1a7c36386c91791)) (q (w 0x306e2b38bb89793 0xd2412482471469 0x2400d4349868e 0x10c441d4c238022) (w 0x2ec42e24c31907e 0x314603d80c69763 0x31a618782991309 0xa92639c7150b71))) (q (q (w 0x269c62842a58c66 0x3146052804e8c67 0x31d60fc823f1561 0x2d7623e801716b9) (w 0x31de4aa864d12b5 0x191632286170cf5 0x78a03dc07b08bd 0x324e4a085d50c52)) (q (w 0xb32650c63f141d 0xc0c4214cad852a 0x18fc5094cb18602 0x148c2298434996b) (w 0x276e25c89da88a7 0x2b7a4c3c3f9130d 0x13746394adf8c7e 0x321226ec5530a9a)))) (q (q (q (w 0x87c145454d8d8a 0x32de13e8a00990b 0x2aa250acc9f1429 0x2aa630e82270822) (w 0x17ba387c31f0e1d 0x32e612b88850d4a 0x33061f283e70a19 0x31e62508c790cb9)) (q (w 0x175a0cdc19b175d 0xd25d7c4290bfa 0x16fc3544cc399a2 0x33564a388688b7f) (w 0xfb24aec95d10f9 0x33864db82230466 0x319e189836b18cd 0x339e119822307dd))) (q (q (w 0x21f440982090fed 0x295e3098a5699d3 0x2f0a323c6190c8d 0x33ae37586f10582) (w 0x142c2848127009d 0x1424092887699db 0x21ea43bc4bf1316 0x1aac564498b944e)) (q (w 0x33be00a81109593 0xea41c182c50dd9 0x20b40fb8330858b 0xa8a67ac0e3067a) (w 0x79c67dc38d05ae 0x289a67eca130a42 0x33d42e44d0981ea 0x2b74487864d09fe)))))) (q (q (q (q (q (w 0x342e34e869f0d8e 0x25d6189836b12e9 0x1f5266dc55b19b5 0xe6c1cc87d313a2) (w 0x68c3774d0d8fa2 0xf1a0d1c3ab070a 0xc241a383830476 0x343e2b3850e878f)) (q (w 0x172688c4b90d05 0x3cc513405d8c02 0x18c0e7814a9a27 0x2d7e35f8b5e9a2b) (w 0x2d7257fc3a715fd 0xfbc27c4d178d32 0x64007801707d6 0x87c1f6447d88fa))) (q (q (w 0x171c30d8a9d136a 0x104c2058c9c9a33 0x327665883288817 0x346e18c81070b09) (w 0x1bb406581db0e99 0xe9c4c084a7130a 0xa723a6c2c50052 0x1bb431481dd019a)) (q (w 0xb140148985070a 0xd1c0d2812a819b 0x3044609412b8696 0x5cc0ba8ac083bb) (w 0x5ce35f8385130a 0x12b4389805f088d 0xa7652089170e5e 0x147e26981310a3d)))) (q (q (q (w 0x2b063098af11109 0x2bc618186bf0d25 0xf601e84970849 0x2fa44a4888702d5) (w 0x149c1b986b5026e 0x16844f5442580fa 0x1f430a828c892f 0x39e0738a82910f)) (q (w 0xd2c16581250539 0x1a3c2ce859b190e 0x2ebc52e85d90ad2 0x182412284290482) (w 0x15a639b8a42853b 0xd824f5c00d19dd 0xc4c00a812f15f6 0xfcc2dd4a4386da))) (q (q (w 0x2a3257dc6371507 0x15545144a8d8206 0x8f414c81e29453 0x1ab437d4c138b32) (w 0x15cc1d6865699df 0x1d6c3bc872d0e22 0x47c0128481080e 0x16345148441015e)) (q (w 0x51c4958b1d146e 0x101e2aa80f5029a 0x11062a584b10b21 0x51a15fc2bf085d) (w 0x2462258c11f038a 0x185c4bf46578d7e 0x1de638389528e23 0x209248cc39910fd))))) (q (q (q (q (w 0xc0c102886b072a 0x246441f832b0662 0xc0c1c8886a9a3b 0x347e48c883f10fe) (w 0x347c47c839b1049 0x347e43f8919107e 0x22fa690c70d10fd 0x326c6368d2393c6)) (q (w 0x23345d28661091e 0xc0c17b867d0d0a 0x190c43f839110d6 0x348468f88090c32) (w 0x2152466c919107e 0x2e041d388c517d2 0x3cc45f87eb0dda 0x1c1435f832b01fe))) (q (q (w 0x21ac3288303119a 0x20fc32183910cfa 0xbdc21c84351232 0x347c404861910fe) (w 0x2f8c3f548c59a42 0x20fc1b7837b10aa 0x21aa466c87f1232 0x20fc079839111de)) (q (w 0x348a64dc87f1232 0x246441f812f124e 0x190c33e492780fa 0x1e4c493826505a6) (w 0x1f41478c2f12ca 0xbdc4668c9b0fd6 0x2314453861710fe 0xedc66883e085a7)))) (q (q (q (w 0xc0c42a886b126a 0x1fac03e82d30602 0x20fc3e688cd1936 0x231445386171232) (w 0x21fc386887f05ee 0x1044295820285a7 0x104432182a08407 0x229c30b87cd0a56)) (q (w 0x301c45f42a1918a 0xa8648c883f0542 0xa843f580f31a39 0x246441f82d31012) (w 0xc0c1c442a19192 0x132c29384fa85a7 0x276c0828bb08713 0x29944f684711642))) (q (q (w 0x334455d83e10cda 0x186433e812f126e 0x1e4e38682f70c86 0x30b23e6c24f1909) (w 0x31fc5ad47eb80e2 0x2aec35789bf19a2 0x20261b782f70e16 0x209242ac70d07c1)) (q (w 0xe441cd886b144a 0x246441f887f0542 0xc04079832c8543 0x20963848944865b) (w 0xa4241fc52914e9 0x2a72435c07d06f6 0x55c49b487f8a56 0x2f40b2415799a2)))))))))) (q (q (q (q (w 0x33635f80cc817b 0x1bf23a6c6bf0e99 0x1abc36283bf0e12 0x20fc49b8cd0914f) (w 0x1a0245fc07d026e 0xe4453648c58dbe 0x1f7404e8097013e 0x232600980090022)) (q (w 0x2454d83691865 0x2d3461148cd8f52 0x1e9460e83711233 0x1ec43c388cd077e) (w 0x4c00480110e0a 0x1f0a493c8c90f52 0x4c008800913c6 0x23343d288c90606))) (q (q (w 0x25b43e34a659966 0x15c50b879917d2 0x1541ae83a10f4a 0x285c611405780a6) (w 0x299402b879986e2 0xc0c49387a90026 0x1afc65988cd0f4a 0x1e6460e40579192)) (q (w 0xc0c02b8787077e 0x4465988cd0f4a 0x23243d480130012 0xdc448c87a480af) (w 0x1ea4464801306d2 0x78431288d686d3 0x28ac62d80fb07ee 0x1f2c3dc832f128e)))) (q (q (q (w 0xa2430c861d03ee 0x1ef402382f7051e 0x1ad43e380510f66 0x5d44c286b30542) (w 0x1afc181838502ee 0xe8402b86af0f9e 0x14c02a836906ba 0x1dfa023c8c90f52)) (q (w 0x11c3ce89d10736 0x232400980090022 0x11c1cc87a4808f 0x4c00480110fba) (w 0x461c987a48013 0x1ed2023c1cb1211 0xe643d84053839e 0x73e17b828880af))) (q (q (w 0x20744e182bf04e5 0xe643ee41e180ce 0xda60338aae857f 0x308c02b8a170f49) (w 0xc0400840138026 0x24009830914da 0x4604b809f013a 0x23e43ce837b039d)) (q (w 0x154028839b0f42 0xca40fb8cb30022 0x2402b87a50602 0x9c405682728013) (w 0xbdc30c86848023 0x1462e686b68027 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,135),(7,128657491853445),(8,468396903785332753),(9,9445795941159391469737),(11,128657491853459),(12,128657491853475),(13,729666712316706840),(23,454903697558937605),(26,17047224473),(27,1026932878649893001),(30,125358554259597),(35,576530577466515481),(36,2147688455),(39,3763460089245669244944),(40,1144050109400924263),(41,576512431027830801),(46,3800358068347996520473),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(55,62870636635070970534658181),(61,70125372288515545213771921),(63,756688309946753156),(64,900803498022609028),(65,900812294115631236),(66,900812294652502148),(74,14942214005766452543494),(81,95668115996806),(85,70375052550153),(88,70375052812305),(90,1058473471150203013),(91,328789164097150984),(93,65289927187904619238072468),(94,55617118570335098304102545),(96,129207985799332),(98,9445858996503520780503),(102,21270223962005143441419982175125807110),(104,8117522257819062173824),(108,9224371956933029175443),(110,55528894341140),(111,117658147291287),(115,3556974611),(116,50583239335955),(119,46733808017427),(123,118780098020886115820675078),(124,46732801359908),(132,8449437547608159756421),(137,116560313385109),(139,576530577466515536),(144,1764762774112797123438590556241924),(148,76775201828336747751743524),(149,84023517550922875531362322),(150,10256777044239291965458),(158,968374536876777616),(159,609131789255712101706524459157),(160,7896030720696392024215),(161,963870386419851410),(171,65591346981557735961862278),(176,9261256434031359631513),(179,1787965339506909190),(185,172876403707588198608537464232609346273284),(191,828761848245592211),(194,1582208708279871308746537518120969),(198,40878142403238242073785433044885626933),(204,70374918447127),(205,34636696854536),(206,576530579479339039),(207,4722938474110872969243),(209,4722938507096490393631),(234,102261359853621),(238,534850550051423522048869318800),(240,17281708413190526589696146536373886992),(247,9224480046622017118371),(257,70126147105811483663212678),(261,119988322805682997972582406),(263,3837377684775725506565),(267,864793939570761778),(268,2028404381750012634529708617285636),(280,8707894651364685750405),(283,1026915284316102803),(288,3800452665382795550758),(293,10846928735012546469922),(294,10847144907794660253730),(300,5839167508),(304,819750800968704162),(305,1035923583082487970),(306,1035927981531652258),(308,10256772556582583205911),(320,499958389288804420),(334,255041945107385829372832587782),(336,1884262),(338,131403183644839),(341,128655344099495),(343,69824827342907),(347,486413501519396881),(351,99516675145860),(354,4722938507096490393647),(355,4058752127208773902383),(361,549471593689333786),(364,131403183644834),(375,6789181034780523896965),(376,9445804952208480247977),(377,74355837817346209709605008),(378,70125113998062017867710609),(406,30240126828569),(420,2089281327771814240621441486815236),(423,564567156804174040833103331528),(430,855785096552431766),(434,609124836751509062139663032454),(436,31435871668052554829561881),(443,101716973527080),(447,68916741670855888258506900),(452,990910129816936596),(453,8590581792),(472,7969952807180618244249),(482,1031445275377049801),(483,559602701007230945243043422263),(501,887298196832829572),(502,109412279795844),(503,950348591616016516),(504,1022406185653944452),(506,65289853472984818926297241),(509,571997517122971441599870042246),(514,11953868503918762827780),(515,21269676386470398442244869155039944710),(516,11953940565911115702281),(517,8634058128326315778182),(527,1026937276964864197),(528,1053968221718880453),(529,1026932878649892996),(530,7933059328928938008729),(533,179226167279687),(534,179227241021511),(535,3763523139640452431888),(537,14362935495),(538,15436677319),(539,15436792007),(544,995365891292266513),(551,269896318663066720822047588356),(553,74357535124988017411506326),(554,119311374540937),(564,33551602663466231138893870),(565,463904850170945558),(566,923326993851793540),(569,9076798001594171441305),(570,31435871780660140518457367),(571,986377388634980484),(572,1058434982672908420),(574,8634067138275356352716),(577,70375053041696),(579,70377267748926),(584,1153052362061488304),(587,1062976521021759652),(593,2251609940124593096610591969361926),(594,7932955736791659724953),(595,69822948237350),(596,74355727132375418844422291),(600,30238650343444),(601,1513254010118275088),(605,114912656949392),(612,14647120165776485146642),(619,981902380739747986),(621,3837377677628765667349),(622,17282012698856415025064069088579469316),(626,445906946349367316),(653,8560262138234951311496),(655,9076770979995400216723),(656,1153061708111863998),(667,50033483800596),(668,129207985578148),(673,9445881518899032973502),(678,17114636508),(692,141570425950844524577784504902469338333188),(694,2576128491667288936085706539925510),(695,1182057926747326108451040083808557375556730884),(696,824258248618221716),(697,12913288357382577635358),(702,139652943790294),(703,122610177982622),(704,139652943790238),(705,139652943757470),(706,4381527900321481439729077982666900),(719,14499618279578013556770),(726,1053968771944571042),(734,5071211537840624605330651165114546),(735,75566940555438365129195685),(739,567041827846181647724343140486),(750,202679577162711057),(753,314468205850267247214774861862),(758,1071984270166769830),(760,8781690628810659405990),(764,463926292661215268),(765,495452590638030889),(771,3726571092053426774024),(774,1062976521022054601),(790,77380624446287282980651182),(791,1067479570826682530),(793,515043811100873989199422914694),(802,9445804948358646309065),(803,9445764404414980137129),(807,12549783596),(811,576530577600503863),(813,1648378493627318318),(814,1648386740300103726),(822,1144045712696983726),(826,125909249466537),(873,9076856556085707235506),(882,120411020501140),(890,77078282238853341443973270),(895,1153061708313116862),(896,8412399873894994190360),(903,9076766462650938220691),(904,1062975421309165769),(905,14499438098204019703812),(906,250093812170447533423001124868),(907,14647012050793696116740),(908,14794586003383372529668),(909,14794766178158820032578),(910,14610172612439680614406),(911,15089733908562725355524),(912,15089787958356128956422),(915,3252489),(916,316940458487035140954776567812),(917,3219725),(918,14351918195407746891782),(919,14462598659850004201478),(920,14499546213186808733714),(921,14794640053176776130566),(922,14757800630218742456338),(923,3837170490052855488520),(924,3219733),(926,3252503),(928,3219739),(929,1825629815405912092242252031639556),(930,486445941139071012),(931,3252519),(933,3219755),(934,21270223962004236599481318613568364550),(936,1819481190579929104),(939,193137688850243785514731831302),(940,89070240825423),(942,3219781),(943,3252549),(945,3252551),(946,3285319),(948,633902378359527612239668691078),(949,455617247536205807101099565129),(950,14610298737421724516418),(951,65965048824849939653355528919397318662),(952,15053020595190753755202),(954,174245675508116800759282922938572032049158),(955,9445858992655095726280),(956,17114693852),(957,14499618272979467206722),(958,900808995714924616),(962,1053962173263708200),(963,1144003375592931454),(966,1026909785281298532),(969,4665521243715336924150405199454342),(970,963859390498111574),(971,810737003167514676),(981,6789194545579271716903),(982,70377267748896),(989,9224444023324234522794),(991,122060489269402),(993,954852191243370580),(998,70126146975197199670255779),(1006,105563989098628),(1009,100067035119783),(1013,70126146975193350909665413),(1021,819744202422255670),(1024,38689020811405656854831124),(1028,77076142299429607631429766),(1035,9408897950513265909929),(1038,328789163828871193),(1042,1148555359906439351),(1048,66498779121444518171295876),(1051,1787965339506868230),(1055,64987179224166896868991112),(1059,102266796236867),(1060,1053962173800874068),(1062,70375053066257),(1066,869299194036617376),(1070,55529028624429),(1073,463922444504809545),(1077,70125113998057619821199513),(1080,1062977070777671843),(1083,16949563708187679802494784191038799876),(1087,8449568162993812086937),(1090,8523251547150365376681),(1091,69822882502617717389164697),(1092,990909029164671124),(1094,4320608862524291282464005604655240),(1096,549494685379813411),(1098,172883715272957969996556406539832568889348),(1099,6789226047682825085001),(1101,60480119693379),(1103,1026926275069526054),(1107,140202632290487),(1110,5839167541),(1111,8707894648615906992292),(1113,8560230603689764896913),(1114,633900866390546823362899493064),(1116,70125667467949770584670341),(1119,532374972536421128722632089734),(1122,1153052361323315376),(1127,1040457422299799725),(1128,21269798100735665000931362145426341894),(1129,423386197889835030),(1130,8523224525002375504008),(1131,2150158270771006118228631549427716),(1132,864796144299327633),(1133,1148522920622325932),(1134,105013494341682),(1135,2056318),(1136,3691421716),(1137,1582191373794258791636246970105860),(1138,125236872338649382154235876181535344427014),(1139,1053968771944571045),(1140,77379960349964539169898641),(1141,3984965149814423920681),(1142,3984965149813551734820),(1143,3959857172),(1144,55528894382121),(1145,8560118005452541993105),(1146,127008962420909),(1147,55528894382125),(1148,29140413947945),(1149,4058752127205888016406),(1150,193140408490553001469529890820),(1151,9445602264932320272537),(1152,106114751643782),(1153,4058752127208773836841),(1154,9224480046622621474994),(1155,9076798002144061595798),(1157,100065961246871),(1158,9224480046622218535059),(1159,128657693253824),(1160,9076770979996407218326),(1161,972894631594459205),(1162,8523359633541422145688),(1163,2150158270771006118235229424582662),(1165,572013781484757033),(1166,1049449226176331828),(1167,9445804952208547520681),(1168,7859114700806403817619),(1169,567045152502920110435027959940),(1170,101716168220724),(1172,11879653420),(1173,5704810516),(1174,47834460618772),(1175,130299040931876),(1176,4706083584322330994628697533776004),(1177,869292046204256390),(1178,8560158545546373832840),(1179,869295345141883030),(1180,74355727132375418508853392),(1181,105015240040582),(1182,7010591510957722460310),(1183,74357461333478982599090322),(1184,255045572327589054522597621764),(1185,574469467638996418572978274436),(1186,9445881521099196866743),(1187,56631627382820),(1188,9076626847213192241302),(1189,8560320698775009566884),(1190,33551602663442038795665414),(1191,8523368657784919367830),(1192,1148544912062947462),(1193,140754603049180),(1194,140754267250885),(1195,125909249368228),(1196,127008962355369),(1197,1062977070912282820),(1198,1035953271506239524),(1199,8560118008751278309512),(1200,609123930057148854766536884358),(1201,968380035307593881),(1202,8560118009301034098824),(1203,1148524020670529670),(1204,3959857188),(1205,1148520721666203798),(1206,576530579479781438),(1207,1144019862696714295),(1208,15906373732),(1209,9408708773487305965718),(1210,1031424932129874068),(1211,7416383839136856023180),(1212,65288783422205408773832849),(1213,8523395679382683590806),(1214,64986773391292577327947926),(1215,8707908163813708046537),(1216,69822948237334),(1217,576530577600528435),(1218,571991241496346666),(1219,454910296507981849),(1220,468414498119122961),(1221,963875877064744980),(1222,17047478427),(1223,70124486763723117422739619),(1224,70126220906306276448059542),(1225,9224480051571094864050),(1226,1744450650320982405170890815881220),(1227,486445391383273517),(1228,8523364151435908800665),(1229,1148522920622030982),(1230,454914145604149284),(1231,3984965149813551734804),(1232,8560248627436069265541),(1233,8449581680390569140357),(1234,129208187396292),(1235,97318121750662),(1236,1062976521021759651),(1237,990912329042010308),(1238,11073396786),(1239,69822587350213885338714246),(1240,1153052362263036112),(1241,67103352950441143751065734),(1242,8560320698775009304709),(1243,1040457422299799716),(1244,120410819035284),(1245,1004400035360940166),(1246,3837386691973973581859),(1247,9445602264932320223377),(1248,46732801245209),(1249,3800358072196287201288),(1250,3800484172986323378212),(1251,12214222855),(1252,463904850171019305),(1253,1040457422434017446),(1254,7932928714643804045465),(1255,262469585527588075253608267780),(1256,32439150157865),(1257,328785314464317460),(1258,32439284391977),(1259,9076653869361651851427),(1260,71334740861516989435388037),(1261,9445795925764081000593),(1262,455615133428830169469295992983),(1263,9445795942808658911401),(1264,864790645600198802),(1265,5704687666),(1266,5704736821),(1267,12147949592),(1268,609131486396797645078865272894),(1269,98966986490005),(1270,869299743725060230),(1271,328785314934104084),(1272,40134926082068),(1273,532372554352735999789439778950),(1274,125909249630372),(1275,3837377677627759034388),(1276,55531042054164),(1277,55531042054197),(1278,7969961829224420925593),(1279,17047134334),(1280,968375087236694163),(1281,9999917124),(1282,46734143463449),(1283,129757876101284),(1284,12483731514),(1285,125909249663177),(1286,50583374045204),(1287,130307833151588),(1288,60755311621173496046141574),(1289,1148547663124029610),(1290,70730720768154582065520845),(1292,17046683700),(1293,887266306096152584),(1294,9445602261634255159359),(1295,9445795942808457617584),(1296,9999654962),(1297,60480052568134),(1298,55529297059885),(1299,47832447000596),(1300,70374449086489),(1301,463926292795432998),(1302,391847256133091353),(1303,74356833941526190025367704),(1304,50583239565332),(1305,60755311661705892692476038),(1306,1582191373794443236556237485244420),(1307,67626139820052),(1308,653663775470538107444107870224),(1309,567041827846105093127747567750),(1310,9076622340864584368191),(1311,3854113441943309170948760694587529),(1312,468414498118901777),(1313,74357424232831849524830355),(1314,990910129817329812),(1315,8117526774615043637385),(1316,1112510068736827588),(1317,30240126844950),(1318,6174711861),(1319,38689463573800221181001745),(1320,140754267373773),(1321,140754066047181),(1322,9408965504506401276067),(1323,1148544913740710057),(1324,70125113957525223174881433),(1325,14351864145614343290884),(1326,6107619398),(1327,70125113957525223174881425),(1328,905324691513983121),(1329,609123930057148783290159931400),(1331,9224389968582155886770),(1332,59380540940324),(1333,118779397026608461018873860),(1335,140203236565206),(1336,463918596079820822),(1337,74356059178275094559613072),(1339,619044377214654560521313239220),(1340,126457260343401),(1341,30240126902313),(1342,1026913077574344741),(1343,860244157367992361),(1344,1026915284315185189),(1345,887268507200036900),(1346,8560284664479895593158),(1347,9076793500193768792262),(1348,954862088123228306),(1349,74355948497810652570968233),(1350,55617340025843423485517960),(1351,50583374045252),(1352,8560262142083443769353),(1353,55529028624425),(1354,1108014716520554662),(1355,1026915276597567525),(1356,609136625549358428175966994597),(1359,1044961020786090153),(1360,70126220757662196756037765),(1361,4722780864068981432389),(1362,9408902454662783312048),(1363,15906676780),(1364,1031441426146500777),(1365,7932955736791659724959),(1366,3837377677628564643910),(1368,3800295016303744548899),(1369,1744450644276205706123557501714436),(1370,423386199433338905),(1371,8781695141208057897161),(1372,495453140528439334),(1374,486445391383207977),(1375,1360489751789420792851608668341622488193613828),(1376,8523251547150365360297),(1377,2251600032976984778332598683672619),(1378,382846103521140741),(1379,1053962173263855674),(1380,1148545463832297638),(1381,1053962173263740972),(1382,122514613606123305572604533166443140792324),(1383,1044962120432017571),(1384,21103644626023769412527744235839275014),(1385,15906586816),(1386,486445941138989091),(1387,3837125451857222836232),(1388,1053962173263806516),(1389,140753327849651),(1390,16845996224),(1391,15906586668),(1392,69825095966779),(1393,22541666254865),(1394,314468810017930061360973086726),(1395,9224362949183414984863),(1396,69824827531286),(1397,140754267447516),(1398,7969961814379738636420),(1399,463926291654434857),(1400,572011034249224245),(1401,314468810017952583208743059462),(1402,12886376533),(1403,1022425424288587812),(1404,1148547113099509926),(1405,1067461420562292772),(1406,569521637007412607964763562149),(1407,4381532852081638356041055729049655),(1408,1053962173263822902),(1409,1067479020399394868),(1410,262470492148165809933201719312),(1411,486445391383273513),(1412,40878466961410817460922843516524748882),(1413,1677885447),(1414,5839167513),(1415,128657491853504),(1416,8375812720143709257879),(1417,549471593488007187),(1418,75318694191124),(1419,9224362949183414198299),(1420,15905620012),(1421,576530575251464215),(1422,6107602964),(1423,70377267486751),(1424,7121204404911619604625),(1425,70377268002895),(1426,75566940325728392431321220),(1427,815249400431583365),(1428,454910295165706265),(1429,141299324796980),(1430,2105470),(1431,5704802324),(1432,549493036716564530),(1433,959382182840967301),(1434,14228562004),(1435,468430990793293859),(1436,3837251552646923583513),(1437,468400752277372933),(1438,69822587350213336656715910),(1439,34636696854548),(1440,6174711875),(1441,118479416146543790589607942),(1442,609123930094064865855935275090),(1443,1062975421308764229),(1444,70377267748944),(1445,130304208306228),(1446,3959857177),(1447,32439284260889),(1448,71335072983983906331328644),(1449,1062975419295498403),(1450,98531291685284252786163750),(1451,3837170491702391414819),(1452,12148080680),(1453,9408663734191557648528),(1454,9224480051020600803506),(1455,576530578674245687),(1456,118779396986073316868636678),(1457,1071983718397567139),(1458,6715371477258046119973),(1459,3837386685926659637270),(1460,486447590608248900),(1461,33551602663466231138893873),(1462,499956736397221924),(1463,549493036313698323),(1464,481942341511651369),(1465,75566387153117803982545065),(1466,74356833937021490886369432),(1467,119686534117683002794442758),(1468,576530577130741815),(1469,549500184615862322),(1470,3984965149814021595204),(1471,534847829968333896031388483717),(1472,576530579479969879),(1473,628943362507443418936215150755),(1474,14499438109751106387972),(1475,887309743919513732),(1476,8523220020303370723478),(1477,4161200135),(1478,207996898847158477818741964804),(1479,9076622342513851834518),(1480,22542136057861),(1481,5704704053),(1482,8523251546600475345065),(1483,68916889258320926755881160),(1484,4685950428514630565959),(1485,8707854107422362206348),(1486,212947450041573385342862540804),(1487,8671001134076987064454),(1488,7859258841836089974932),(1489,1053963823135277114),(1490,140752858087550),(1491,990910679572963476),(1492,3732416506929425325266455986593936),(1493,653663775507530689626870317060),(1494,1677901844),(1495,463924643527991334),(1497,109407715909654),(1498,40135731519513),(1499,1112484776747786402),(1500,423386197889835033),(1501,125357748199527),(1502,130306759114806),(1503,1108014716453273778),(1504,617050328923709510),(1505,2576170576490284032236265043787782),(1506,990910679707459780),(1507,38689463573798571913543697),(1508,1130529415317094613),(1509,38690312196115996345032777),(1510,486445941139087396),(1511,887299847174111366),(1512,1004420376862843026),(1513,116558433525781),(1514,1112507869512106132),(1515,71335146784458353721622662),(1516,8117540287063193231493),(1517,119988322720105807885680644),(1518,40878142403238241188233617921160921126),(1519,3691421732),(1520,4058752127206357917737),(1521,3691421721),(1522,60755311598652198971572358),(1523,1153061709118496927),(1524,968391031162069145),(1525,2056321),(1526,129208120172745),(1527,15504023748),(1528,468429891147571236),(1529,434195),(1530,129208187396260),(1531,70125667467947571359850649),(1532,55531981414441),(1533,17114652862),(1534,454910297112125460),(1535,3837377671030823256069),(1536,7969822189595405746312),(1537,8523220017553987543176),(1538,65288746528717261757423752),(1539,696373),(1540,41543364890752995782598201984075350168),(1541,9445881521098995540151),(1542,1026937276964839561),(1543,128106528039079),(1544,7969822190145161576581),(1545,250081721620853184141132595235),(1546,1040432681274597526),(1547,1108014716453175462),(1548,3557064729),(1549,572004985593061401),(1551,70125113957525223174865049),(1552,2150185509078721673959301611405318),(1554,576530579479576607),(1555,7951021515669407993167168699236358),(1556,1148555360443310255),(1557,1067478470241067140),(1560,7416487432919978786868),(1562,68916741670855888258367620),(1563,7785341243557791547526),(1564,64383085249239957564981382),(1565,59546385810566066260443269),(1566,3837386693623241170979),(1567,1153052362061250669),(1568,9076626847213796245663),(1569,9371720677856370925605),(1570,468414497984487432),(1571,70375053008913),(1572,999917328065290387),(1573,36876296268389996135145517),(1574,9076870068535265927331),(1575,55531042054169),(1576,5350015188124945465374),(1577,1153058959399805141),(1578,1153052362061488329),(1579,9076667381809868628134),(1580,1040457421293019305),(1582,1144042963045359742),(1583,3837377684774920298501),(1584,4381530368342878032642343640907921),(1585,8449581680390569533588),(1586,900812295256481924),(1587,824258248953725061),(1588,571991241496305699),(1589,126455314186407),(1590,1153051261677510782),(1591,74356059205296692592320662),(1592,12064494896574430781444),(1593,17282012691426659095524608977703845892),(1594,463903200232415267),(1595,9445858993204985897165),(1596,38085258972452033805811718),(1597,576530579479838767),(1598,8449599694786998206597),(1600,116004651442196),(1601,633899657759875099617480073366),(1603,54429986775078),(1604,1026937274548166740),(1605,1026919682362122292),(1606,30239120105491),(1607,977373488116531337),(1608,247725469846380563),(1609,9774951978612027426485860510397357251030140633092),(1610,9445804952208547651729),(1611,127008962683081),(1612,1153061707709063373),(1614,102266795630628),(1615,1053968221517553861),(1616,15906586724),(1617,579421832369809290518511001762),(1618,125357748199465),(1619,1053962173935091798),(1620,9224480046622352752787),(1621,57430765657765662059315344),(1622,33247747701406211737231398),(1623,8117526774615044055188),(1624,102266795630643),(1626,140203505017002),(1627,70427861921266792626692243),(1628,609136625549232322988488450217),(1629,905319193217540233),(1630,619044377030187124733630783666),(1631,105565598949396),(1632,5839020054),(1633,1144009973669503110),(1634,1153052362330144913),(1635,69822255308815611099938950),(1636,1053967671761666148),(1637,75566645439072129009475747),(1638,4381532844222661455497714086346886),(1639,1053962173263577112),(1640,869290396399902854),(1641,9445795942808658911377),(1642,8412553023771659157540),(1643,8523251546599669833878),(1644,64987621946024667173355673),(1645,1053963823134998552),(1646,619044376439724661944037318790),(1647,8560226109437932511365),(1648,69823915650907828718575762),(1649,2596462902913540968263733874360386),(1650,628947896938628284862258462870),(1651,8449559144797226287238),(1652,1026926279700840485),(1653,174245675589251391538657229917014164897798),(1654,252568180981081323446043262992),(1655,9445881521099197046974),(1656,864790645130338453),(1657,125356808290357),(1658,12886253717),(1659,1067481769178464308),(1660,6308945927),(1661,105014904578210),(1662,77380661357792579231776933),(1663,7896021708000048857174),(1664,125909249368197),(1665,14362337347),(1666,38689463573800221180985361),(1667,576512435524575305),(1668,47834460512281),(1669,1130529414847168704),(1670,869287097260269592),(1671,69824827408406),(1672,9445804950007443751057),(1673,47832447229977),(1674,40133852315665),(1675,9224425999028509573298),(1676,4645231413423842996449994754637958),(1677,534854480019712089810678390931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481345,get4 s2481345 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481345 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8202ac60b0541 0x173421a405791aa 0x2762e6866c812f 0xa8204fc5cd086d) (w 0x169c15041cf8b42 0x10de2e685ac886b 0xa822d0c5cd11cd 0x179415045a78bc2)) (q (w 0x178633182a08b5b 0xa822f2c5e90541 0x17ac15045e98bde 0x17b62f682a08bd7) (w 0x9922f7c5f30541 0x173413142658b9a 0x17ce30882a084c7 0x187a305c6b30541))) (q (q (w 0x185415046118b9a 0x183e30782a08c2b 0xa82309c6130541 0x1aac150461f8d62) (w 0x95e12b82a08c4b 0xa822d4c5a90541 0x197c15045df8bbe 0x198e33482a08cbf)) (q (w 0xa82332c6650541 0x97415044318862 0x94612882a084bb 0xa822f3c5e70541) (w 0x97c150425584aa 0x96e12d82a084bf 0xa82334c94f0541 0x272c150466d902e)))) (q (q (q (w 0x1ac64c882a08d57 0xa82359c9b70541 0x295415046b79352 0x1e662e68a788eff) (w 0xa823ceca130541 0x2a9415047a196c6 0x183630682a08f4b 0xa823d4c5cd15f9)) (q (w 0x2c2415047b1935e 0x1ed64a882a08f67 0xa823dccbe70541 0x2fec15047bd97de) (w 0x1f2e50382a08f8f 0xa823e7ca950541 0x256c150481797da 0x233655b82a09193))) (q (q (w 0xa823b4c7690541 0x24fc15048d591ea 0x23d660b82a091cf 0xa822f8c5f10541) (w 0x25ec15049099332 0x233e46782a09233 0xa82493c5cd18d5 0x2b3c150493f9542)) (q (w 0x254653782a0929f 0xa824adcb730541 0x1484150497b95f2 0x264666b82a08a43) (w 0xa824ccccc70541 0x325c15042f185e2 0x31606282a09353 0xa8248ac9150541))))) (q (q (q (q (w 0x2e0c15049af967a 0x272e5df82a0936f 0xa82503cc150541 0x1ddc1504a139532) (w 0xfee1fd82a08eef 0xa824acc9590541 0x22141504a1798b2 0x29565ca82a0910b)) (q (w 0x18ba532cb890541 0x3134150462f8b9a 0x29be5eb82a094db 0xa82316c5cd0c59) (w 0x31dc1504a759806 0x2a5665a82a094f3 0x114a54cccb90541 0x2b2415044538b9a))) (q (q (w 0x25762e6895c9537 0xa8254eccfd0541 0x2b041504aa199c2 0x221e44382a0954b) (w 0xa8224bc4970541 0x173452142a194ae 0x17362e687929487 0x1ee30e84b900f5)) (q (w 0x1e4e35a813719c9 0x146252bc0f31759 0x6742c645198a4a 0x12c4ca419d8ad6) (w 0x19c2b48148932b 0x10ac59b456995c6 0x4dc1b88c10955f 0x240514ab795da)))) (q (q (q (w 0x248e00489228147 0x24024ddc0091375 0x244b049018012 0x259e004896692c3) (w 0x24ea4cdc0091335 0x244f6493b8012 0x26ce00489b293db 0xfba236c00908d9)) (q (w 0x2423c43ef8012 0x250e004894288f3 0xfc223bc00908ed 0x241f543f18012) (w 0x2aee0048b2487d7 0x269a51dc0091475 0x243d849a78012 0x2b060048b9e8f63))) (q (q (w 0x1ed2564c009170d 0x243b447b58012 0x27ce00489f28ed3 0xd92567c009186d) (w 0x2449943658012 0x2bb60048cdc9267 0x33324ccc0091331 0x246684af98012)) (q (w 0x26be00489ae95fb 0x30e2418c0091061 0x241fd4b098012 0x28ce0048a3287f7) (w 0x2842537c00914dd 0x245f24a118012 0x171e00485c6964b 0x3462319c0090c65)))))) (q (q (q (q (q (w 0x245e74b378012 0x2bfe0048afe967b 0x339a205c0090815 0x246614b638012) (w 0x80e004820296e7 0x20222e6c0090b99 0x240ab48098012 0x2600488be82af)) (q (w 0x22fe265861f0d51 0x28a5c1c10d0711 0x28a5c3c28b04aa 0x95c4434b898266) (w 0xdcc442488786e6 0x2e56099835c910b 0x202250dc4271435 0x27b41f04809877e))) (q (q (w 0x2a9403b89ec973f 0x17840628950975b 0x27be07989ee818b 0x1096212809717d1) (w 0x16a4305831d0d51 0x29463868a509763 0x2cda5dfcafd02d9 0xeec4b04b378a56)) (q (w 0x1a643538afd03a6 0x1dc4f68960979f 0x13a42768bcf02de 0x13a61bd86a70d32) (w 0x5ca4b0c6dd07c1 0x197c33e417398d2 0x184c38682f70c7e 0x10d432f863497af)))) (q (q (q (w 0x14943344be58d8e 0x2fb630985ec97cf 0x4225f7c5270175 0x1f2a084c36d0626) (w 0x1c1c0624bfb8c86 0x10c428f40c58d8a 0x245645f89149807 0x1aa20eec13303b9)) (q (w 0x73c54d4c15839e 0xdec52c4c1780aa 0x30762d283f094b3 0x250c265810509f9) (w 0x21fc10f822d013e 0x171e208807d0b8e 0x170c267821f1679 0x18f42d186d317ea))) (q (q (w 0x27b4552463d8c32 0x95c1b782f714c2 0x27b451f81648da7 0xdb449b8b2115fa) (w 0x149c1fa487f8626 0x1ee4480876887eb 0x14ac1fd47699852 0x164c2ca82a087f7)) (q (w 0x74c4bc42a18b6a 0x25e632885ee8f73 0x1dbc13a80610e39 0xc4c1b5833e8edf) (w 0x29860e78710947f 0x12a2590c5130a91 0xaac15d44a9863e 0xaee30e8c1e8557))))) (q (q (q (q (w 0x4fa60fc2dd04c9 0x15a09fc61f0862 0x277449b4057975a 0x17a24eecafd04a6) (w 0x10f45774bad884e 0x14ac49149c39386 0x270c4a349238822 0x30b61d383c69847)) (q (w 0x30be228844b09f9 0x1d5a59fcb3f1849 0x159c4b680ab18f6 0xc140118b3f132a) (w 0x53419888e10d16 0x2d3407981cb0656 0x39e073870514ae 0x220443787af10ea))) (q (q (w 0x342a3abc0350fb6 0x2cfe36486c7193e 0x309624e84a10ba5 0x2d344304c338bfe) (w 0x72c2c54c378722 0xbdc52c4c398a96 0x313630c887514b3 0x21d43858c391749)) (q (w 0x127c24d8c4d0fc2 0x30dc43a4ba5916e 0x296401a4c378fc2 0x22745d286e3186e) (w 0x30942ed85fd0476 0x1ffc30c84a1093a 0x17dc61240359866 0x255a01ac0351162)))) (q (q (q (w 0x22c43478593135a 0x21d2250c0350b2a 0x1c9403445db8736 0x206c47c87fe935b) (w 0xd434785db0942 0x61e0c3832a806b 0x111a250c96910c1 0x61a2edc60900ce)) (q (w 0x2c8c2c4838b0d16 0xe2e24f849b0e0a 0x1dfc00c81f31529 0x156c082810b0eb2) (w 0x237c5e284fd0aba 0x127e2658527116e 0x22c41dc820d0941 0x127c43a89510f8e))) (q (q (w 0xfcc1c588b7006a 0x22c401a87bc893f 0xfcc24f88ab07f2 0x12742ed87e10886) (w 0x206a24dc6090936 0x1e94430864b144a 0x21d43e382f70772 0x126c3ff80350c26)) (q (w 0x314458449b916e 0x31645b80350936 0x2c8c35f839110c1 0xe2c062449b8e0a) (w 0xe2e1138496818b 0x125e30f84310bd1 0xd43da849b116d 0xd643a80c5113a))))))) (q (q (q (q (q (q (w 0x16da062c64d0c19 0x126e370863717f2 0x1d5a24ec64112fd 0x83424d449f8e0e) (w 0x197c4d8449b8c0a 0x127e386849e8943 0x2a7a2edc52b17b1 0x26c5b947578c32)) (q (w 0x191625a86448eb3 0x300a004c3710011 0xdec3dc47a58a52 0x1ee630e8a588f6b) (w 0x171a319c0990c65 0xdec02b45c78a56 0x1f861bd89dc80af 0x304a3ffc46f1429))) (q (q (w 0x18041b4481b8402 0x68e35f81a286d3 0x1732162c6bf0589 0x72c20345cd86f6) (w 0x160028c92880f 0x21d401a83991069 0x18064dc857e806b 0xd3a28cc4310a31)) (q (w 0x2a1c205434f8996 0x20d630f8431102e 0x1f92430c22b02fd 0x15743e0888b01ce) (w 0x25a45634875806a 0x21d636486c710ea 0x1f6244ec0191945 0x22c636588ab9a1a)))) (q (q (q (w 0x8d40f283631939 0x13fc0b08153007e 0x1a841cd86d91792 0x327c36586950d3e) (w 0x22c40fb86c70d92 0x327c34e86430b92 0x44236cc6c70d92 0x25a442f48b18a56)) (q (w 0xfc4f58234916f 0x7dc43a84ff0736 0x1a7419386430b92 0x136446f86cb0d3e) (w 0x51436386c9193e 0x21d419386d890eb 0x186432185c28db3 0x1b1c3648c9f0d3a))) (q (q (w 0x3c2ae84fe90eb 0x1b24363869f007e 0x1b641cc8ad892a3 0x21d400b80190fba) (w 0x1b1c3648c9f12a2 0x159c32b882892ff 0x149c0a9883b06c6 0x1c140f289eb02c2)) (q (w 0x1b641cd882b046a 0x237c36586950d42 0xcf45e4895110ea 0x1a7c4bf855d09fe) (w 0x2cfc36386c9193e 0x58650785c882a7 0x1a742d78c9f02a6 0xafa0a9c6c90d8e))))) (q (q (q (q (w 0x1b1c00b8019001e 0x280c43c42bf8d92 0x1a742e483f30732 0x1b660a982bf0c9a) (w 0x2b3243ac9570fed 0xe141c180c902ee 0xf1c562846d18d2 0x204c42283a70612)) (q (w 0x21cc3d7886f10b2 0xd41cc847f0fee 0xe64068836d10f2 0xea432c82cc92ff) (w 0xa5614a82e30486 0x1b2c35c870512fd 0x106c20688df02a6 0x19342e48493073a))) (q (q (w 0x1b6419f82bf0d3a 0xafe34e89570d42 0x20b443c89e510b1 0xb360a982bf0d96) (w 0x3fc43246598736 0x7d4070846c8db3 0xe0c11d81710526 0xe9c2538119070a)) (q (w 0x1e4c29642939302 0xd8c0b483bd181e 0x1a5434f86a106c2 0x24041f0497f86e2) (w 0x26c15349b186ae 0x5bc4d8808303ea 0x4dc09783eb0a5a 0x1a741b8897f0266)))) (q (q (q (w 0x3fc42741f58d42 0x1a740fa8293054f 0x38c35c869f0d42 0xb7434041f58db2) (w 0xa4c153835f12ff 0xf641ee83df15fa 0x1a7c350869d03ea 0x38c24686b90d2a)) (q (w 0x1b2c36a8bd30db2 0x237c36286c90d8e 0x10342e282cd02a6 0x1a7432685c90836) (w 0x7d634e89570cb2 0x7d4153c3030db1 0x21920fac1530d96 0xcac348830309c6))) (q (q (w 0xfcc0a986cb03ea 0x7d634e864d0b92 0x6400783eb02c1 0x1a742d781f5002e) (w 0x274a0b0c6c90d8e 0x46409b87d501ea 0x320c1ed868083eb 0x1bbc37583a10ca2)) (q (w 0x7d60fa84530ac2 0x12fc20dc56710c5 0x20a40fa84e39076 0x1c3430c87f11236) (w 0xb3435c86950d3e 0x124c24686cb1056 0x54c41c88df0b8a 0x2c0c2e4840d1066)))))) (q (q (q (q (q (w 0x1b243638ad90d3a 0x171402a82bf02c2 0x584364869d1606 0x58646f8705057e) (w 0x170a0fac9ed18dd 0x643c28b3d0c32 0x1b24363869d002e 0x170a15fc64302c2)) (q (w 0x1a7430c82f7143e 0xafe15f86d50c86 0xb3600580150469 0x200a206ca7114dd) (w 0xc0c0fb815301f2 0x5843f886cb0fea 0xcc207cc399057e 0x5840fb8329054e))) (q (q (w 0x20ea153c6cb02a6 0x273408c8433081a 0x20ea15fc83306c6 0x303c5d781970f26) (w 0xb8c2e187bd0e5e 0x7940088271167a 0x1a741b882bf0476 0x1b2434a869f0d42)) (q (w 0x190c0b081f70d8a 0x54c41c86090f46 0x4b2206c0351066 0x52417181c50242) (w 0x3d4571881d029a 0x1cec20687d500ce 0xc3c18888290e26 0x1e8c417868f0612)))) (q (q (q (w 0x54c41c8833158a 0x5840fb86cb1056 0x28f441441c5806a 0x15a40b981190476) (w 0x3d4571814904e6 0xd43d1882f00ce 0xe8425284e28293 0x4459e81730f7a)) (q (w 0xdc415f823b03ca 0x1f543d1882f0c86 0x2b1416681c50292 0x20e440688330c12) (w 0x7dc365882b02a6 0xa9c350869511be 0xd40b082670736 0xfcc21389888293))) (q (q (w 0x1543de8a1302e6 0x524414891b074e 0x1a5434e8ac5038a 0x1b2c41588df059a) (w 0x20e440687a3105e 0xa9c419860902a6 0xd40b082670736 0x7160f282628293)) (q (w 0x282c1cc814901f1 0x99c1cd889d0d3a 0x1b240b0839901f2 0x8f455940f98d8e) (w 0x526253898116f2 0xd8c63783bb0389 0xd447242a786e2 0x103601a88fc857f))))) (q (q (q (q (w 0x2502249c0351469 0xd438e44e3806a 0x193601a876c8ad3 0x25232cc0350e59) (w 0xd43974095806a 0x1c7601a87328db3 0x1dc2390c0350e41 0xd43bd472d806a)) (q (w 0x1c6e01a871a8e5f 0x245a399c035157d 0xd45a1476d806a 0x1dee01a8b768ee3) (w 0x15ba090c0350241 0xd44e7456f806a 0x238e01a88e28f27 0x3082472c035184d))) (q (q (w 0xd438a48fd806a 0x245e01a8bc28e2b 0xd220c2c0350309 0xd46394349806a) (w 0x235e01a88d69283 0x1226ec03509b9 0xd45824005806a 0x26c601a8cea9313)) (q (w 0x101a14ec0350539 0xd40b94407806a 0x1dbe01a876e82e7 0x21ea01ac03501cd) (w 0x15843298c490ada 0x21bc3d786ef0dda 0x46407b89d281cf 0xe841d583670db2)))) (q (q (q (w 0x9cc11d823f01ce 0x207403382e305ca 0x21bc3d7809710e6 0x282c48d88450bfe) (w 0x246c4228a430fb6 0x204c5f5826708fe 0x1a54350869d045e 0x2c3c0b081f70d72)) (q (w 0x216436386c911be 0x3e40a988790d96 0x3de4b4882c81cf 0x11b40b081f701ce) (w 0x216436386c9161e 0x3da073c0f90d96 0x39c3fb81538456 0x1b2c42c816103ee))) (q (q (w 0x7dc0a940e781f2 0x3e4365885902c2 0x11fe0fb80f682a7 0x1543de8a1b0bd1) (w 0x1a7403382730476 0x18240b081f70d2a 0x1b24587860d10e6 0x1bca2b6c6430d8e)) (q (w 0x26042538185034e 0x4c45c78845074e 0x109c2198651088a 0x21bc06485e90bd6) (w 0x1b5434240c990e6 0x32411d827105c2 0x1543de83f3091a 0x7dc35c86950d3a)))))))) (q (q (q (q (q (q (q (w 0x21cc30486cb10b2 0x1b2446f8b0f0c1a 0x15b43ed86430d8e 0x21640b0847f02c2) (w 0x11b40a987f70d96 0x1b1c3648b0f01ce 0x3dc42c40c981f2 0x5840fb86cb0466)) (q (w 0x27443fb40e781f2 0x88442c8813105a 0x39c0648223043e 0x3260b086cb01f2) (w 0x39e2e183f309cd 0x101407bc75f0c99 0x187c265851881f3 0xc4c30586a88263))) (q (q (w 0x58607f892a82a7 0x63a0d3c3991081 0x160223fc17501ca 0x88c1f6448d8a8e) (w 0x77604c81dc8a33 0x28ac11d8bc10511 0xb94249456d8852 0x17439b820705c6)) (q (w 0x1836122806706d2 0x2a1a34ac0c915d5 0x54a379c61f0862 0x1d7e2db8a690b26) (w 0x273e33285e107a5 0x5de0ba817711ad 0xff610a83fd0b71 0x2a1c29181370a65)))) (q (q (q (w 0x14ce35a853f09a2 0x16423a1c7430d25 0x164c2f749899312 0x17f421485d293bb) (w 0x21861bc886093d7 0x280e016802b0661 0x40e081812f10fd 0x42414682eb04c9)) (q (w 0xde400680710fd6 0x80446b42eb8456 0x130c07e84db10ff 0x136e26f84e70982) (w 0x139e30982570f9d 0x1c7c2a885590e59 0x166401480ed09be 0x267c2dd8b690d1a))) (q (q (w 0x154630183f90b6a 0x156631d863910fd 0xc4c12b8c411331 0x1c7e12a895e8b33) (w 0x20fc09b87591271 0x21fe1158bf48e5b 0x1ad44f68a8b13e5 0x252e30d894a92bf)) (q (w 0x235a4cfc5271345 0x8f40f149f387fe 0x1c5c38a81fd0616 0x100c272820e8617) (w 0x8f438940fd81fa 0x2e1453583470236 0x124c3b18aae89cb 0x283e091811f0ad2))))) (q (q (q (q (w 0xd2a509c3191951 0x19dc37047ab8f56 0x1c142b380b0942b 0x159c3828a4f0163) (w 0x287e05985889437 0x14242e884a31099 0x260c1a382c90d12 0x1bc435d88d3024e)) (q (w 0x1af45c585031a06 0x28d62b3870512da 0x61403480010499 0x1c8c3a484850892) (w 0x196404a8ced122e 0x128c2fa8589146a 0xb2421385d10bda 0x19441a385090476))) (q (q (w 0x49434486bd0d76 0x25b43788983024e 0x140c5c58d0311a6 0x63828c1b0ace) (w 0x5ba093c70d0d29 0x307a242c07d0a56 0x19f403e84a392ca 0x28261c98a089307)) (q (w 0x282451ac3911059 0x28f4504882a947b 0x293e00083a7147b 0x85e1c8821710f9) (w 0xc8c1c88d010fb9 0x243a190c6a50642 0x127c43c8aeb0c7a 0x85c19083910d96)))) (q (q (q (w 0x85e371850300a2 0x85e10b83910fed 0x1634434854b0d29 0x1c341f081c303aa) (w 0x1f6442c837b05ee 0x159c38282170fea 0xe9c1d08a4f0602 0x2e0210bc3410002)) (q (w 0x28f2190c6870b9e 0x85c00083a7115a 0xc8e23a85e2842f 0x159c34683210a11) (w 0xc8e191834a8643 0xd0e34883430a15 0x9142ff83210646 0x42b38705042e))) (q (q (w 0x1a242e88b80842f 0xd0c285850f0696 0x159c38282170246 0x184c40342178002) (w 0x196c31185b700aa 0x1a3412681db0bea 0x14c04a878f0e92 0x17b41d683af19f2)) (q (w 0x142c3448b810ca2 0xd2c11d82170e0a 0x143c21380010686 0x274a126c5670246) (w 0x13c12688e301e2 0x143c029834b098e 0x48c68183430a16 0xebc2b387050a06)))))) (q (q (q (q (q (w 0x14e10b8001075a 0x1d3c17380890569 0x9dc058865911c6 0x41d683af030a) (w 0x1c140588d04849b 0x18a412643218ace 0x131c5c0804f0cb6 0xd14285850f0d12)) (q (w 0x1e3c2818d03042e 0x1c1467c8321012a 0x41d683af0ace 0x1cbc5bd89b0849b) (w 0x16245a48557122e 0x140c6818505087e 0x196a191c56719f2 0x1a345c081e30c52))) (q (q (w 0x1c4c19185090d12 0x1e3c2818d0300be 0x17e2b38cf9012a 0x2e0432d86290569) (w 0x33b40358689003e 0x9c409282e700be 0x1e3c126834b04e6 0x196404a87230e9e)) (q (w 0xeb41d783210ee2 0xd0c67c8053042e 0x17e2b380010e0a 0xb9c10387370e25) (w 0xd1451c81e384d6 0x13c6768d0f098e 0x1d3c39187710ace 0x13e1d783ad0cb2)))) (q (q (q (w 0x64e0c985870315 0x2d5c204808d0886 0x1c4c080830b0a0a 0x1cac0c280230696) (w 0x82c25f87390eba 0x131c3a084c502f2 0x9c0c984488047 0x9d4471802d0052)) (q (w 0x196c23386290046 0x13145c081e302f2 0x1d042b48689098e 0x2543c786590e9e) (w 0x1a4c2ab89168047 0x1c4c21f81df0b12 0xd140f18b3b04ea 0x8c2858509024a))) (q (q (w 0x1dc432c874f009e 0x340c1d683af074e 0x159c1a18cf90a06 0x2134059818a8047) (w 0x1c4c0bc8029004e 0x311c21640278e82 0x131c26280270ec2 0xd1411e850b0a1e)) (q (w 0xebc1d380231436 0x340c02982170002 0x159c3828cf90a06 0x9e311865a8047) (w 0x245c67684891a0d 0x1e3c0138b810d12 0x8c190805f012a 0x85c00083ad075e))))) (q (q (q (q (w 0x1c1467c85031a06 0x159c42640238ace 0xe6c411402d8e0a 0x17e302804f90fa) (w 0x2c6402f81cf0b89 0xacc02fc6050bea 0x2ecc2f6408d83ee 0x232059c23b068a)) (q (w 0x18a4311802d0152 0x1b9c2818d0319c6 0x17d432880b304de 0x2ac0588001042e) (w 0xa7a016c7050ace 0x17e02f808d03f2 0x16243c484890e96 0x120c257865b014e))) (q (q (w 0xeb41d3802d08ce 0x1944059826f03ee 0x2c400082170bea 0xb638285670156) (w 0x77c313859f0ec1 0x2a62848693085a 0x9bc05484c50059 0x85c32886e70166)) (q (w 0x18142fa80010686 0x2ac05880230c12 0x17a016c7050ace 0x12bc05385890912) (w 0x7dc3a5872f0906 0xd14216826f0ec2 0x1af435d850b0a12 0x2ac0168b810d12)))) (q (q (q (w 0xeb41d385670162 0x1c1468182170002 0xb601186090a06 0x20aa02fc26d0119) (w 0x17c15a8a090c9e 0x16242c78189030e 0x9c23386290966 0x1e3c3448b810cb6)) (q (w 0x196404a8ced0ee6 0xd0c0118609005a 0xe9c2b3870519f2 0x85c00083ad075e) (w 0xb650f858c8047 0xddc3ed83750fa1 0x21f44b887ca80bf 0x23fc4df8b86811b))) (q (q (w 0x29e1bd870d05ee 0x2a63ed83910fb1 0x28240fb8bdf1055 0x2a41c88613014e) (w 0xe841d3821700a6 0x7dc04640538002 0x20b4409832911ee 0x14c42c8a09072a)) (q (w 0x41d382170686 0xe443fa40538ace 0xe9c01180530fee 0xba457e40018002) (w 0x14e35d8b7a8047 0x29e2d48251092d 0xe7a058cafb0dc1 0x133c1f740b3855a))))))) (q (q (q (q (q (q (w 0x1f8403b8b9e8203 0x15a0bcc3730512 0x127c1f04057935e 0x1dc4f683730fc2) (w 0xc7c18e80710f2e 0x9fc1b241858626 0x2b220c2c69b030a 0xd4c42a40418082)) (q (w 0x61417b82890fc2 0x14fc2bf418586e6 0x1df444b8786830f 0x2fa408281898f2a) (w 0x2e240b4418b812e 0x64e57e83730f6a 0x77e21485fd16cd 0x6145ad83bf137d))) (q (q (w 0x8c3f041858e1a 0x78e085818a8047 0x4cc1ab89bf0145 0x24cc1eb8b94842f) (w 0x1c341b98179047b 0x94c386821682f3 0x9fc5cf421782f2 0x8c386837300ee)) (q (w 0x1a1c2ea424d82f2 0x2194578883884a3 0x16544f48bfd166a 0x15544f484e084d7) (w 0x14b413588bd04db 0x25c07181e30e0a 0x14b413688a084d7 0x38c0f1870504d6)))) (q (q (q (w 0x186404b83590742 0xaec1f083b70522 0x9340b6816505ee 0x8c0bc824f042e) (w 0xdcc02b81850e1a 0xcbc1cd8c4282f3 0x210443688cb0606 0xedc30c817913fe)) (q (w 0x61417b83e10522 0x9340b280e30e1a 0x8e011821706e6 0x9ec03b89ed06b9) (w 0xcba0bcc02306e6 0x2bf40b241858606 0x2efa0f1c373126e 0xfc3be4217926e))) (q (q (w 0x8c1b9894903c6 0xdfc0ab83e0849b 0x8c1b986a706aa 0x27b4052817284d7) (w 0x1c34135835f0742 0x7401f82251032 0x22a444187b7050a 0x315c42f83031012)) (q (w 0x9ae011827d06e6 0x275c136c3a1055d 0x12a4126826b0efa 0x9f41b98c5710be) (w 0x25c5f488a30046 0x93602b88091152 0x38c1c8818510bd 0x55c42a426b83ee))))) (q (q (q (q (w 0x9ac0f1837f06b6 0xa141b9824d0d32 0x4140f1424d8046 0x934419426b825e) (w 0x8c10f821d049b 0x8a4116824c84df 0x2284135826f0efa 0x2874377424d8046)) (q (w 0x33c1bf889502ae 0x1afc57884e9065e 0x18e443386e10606 0x1c344a883f70c6e) (w 0x16544a38a690722 0x225c3e288c31042 0xa140fb83730e0a 0x10c00e809717d2))) (q (q (w 0x8c1168225007e 0x1314286426f80ae 0xfdc31d85b484f7 0x1c9c034844684ff) (w 0xe0a034c4290c9a 0x9fc03486c10536 0x21b4255830304f6 0x27b41db80a500de)) (q (w 0x51413383e10742 0x7414285f506e6 0x89441388990076 0x8b446585950852) (w 0xee02b88090046 0xec5e7815706fd 0x2fa413788c70e1a 0x8c1168809007e)))) (q (q (q (w 0xee02b80970232 0xec41d88971081 0x8a401f81e31012 0x2fa4126802306e6) (w 0x225a01dc057012e 0x15a2034c05706e6 0x18e444a8717188e 0x29a462f80eb07ee)) (q (w 0xb1458f832f128e 0x219c18186bf0e0a 0x208446185950722 0x20ec0ec821b043e) (w 0x1f14447879519fe 0x17d401181f700d2 0x15c04b8be9049a 0x231a034c03b04d6))) (q (q (w 0x6841da406f9012 0x1b0414d838305a6 0x1d1c3aa878b0cba 0x28ac2e982c90496) (w 0x99c18185950852 0x30d20d0c0570682 0xf8434c8157029e 0xdcc1db8c57127a)) (q (w 0x8c10f827d050a 0x53c0d0886c829f 0x209c46588410e1a 0x86c10f821d1012) (w 0x1bc2fa802303b2 0x1be02b809717d2 0x1a403788090f0d 0xee126826b0076)))))) (q (q (q (q (q (w 0x22ec034c8971181 0x4bc500897300df 0x53e02b8373063e 0x273445d880900d1) (w 0x15c1b987c303d2 0x1ba034c02304fa 0xfc0f18809026e 0x93401d814f00d2)) (q (w 0x8c13e805706e6 0x33540c2883c8077 0xdcc10b4069928e 0xee30e803a80df) (w 0x30144a1893312c9 0x2bf41b9852b1342 0x109404f826b126a 0x20240c5414f80ae))) (q (q (w 0xdcc0ef811903c6 0x15c21287950efa 0xdcc147823b04d6 0x2e520a7c2f7029e) (w 0x8f44b24157877a 0x62e011837303ca 0xa3c1ab870d137d 0x78c09989330146)) (q (w 0x8c1b9814f007e 0x14b20a7c18b126a 0x28c04f81a180f6 0x78c0c98133026e) (w 0x8c02b8043007e 0x85e01d814f126a 0x8c13c837310a9 0xedc0c28864847b)))) (q (q (q (w 0xd720c2c02303ee 0x78c0718185047a 0x1f0c081812f1072 0x2bf40c5814f042e) (w 0xee1b9803b126a 0x9f402b85cd1261 0xdcc544803f04f2 0x8c19e803b09b2)) (q (w 0x1df2081c39b03c6 0x64c01f879503be 0x46413e823b08c2 0x27c127812f167a) (w 0x94c0818057026e 0x28c04f81a10046 0x4bc0998137167a 0x15c129824f0206))) (q (q (w 0x40e01d84d90046 0xec26c861d0a59 0xdcc0ab8933051e 0x2ba4454414f8206) (w 0x61444b8128830b 0xfe41c880688253 0x20ec46188a301fe 0x4640fb80698252)) (q (w 0x87401d814f00de 0x8c10f80571012 0x24cc147861d06e6 0x4a6081837302ae) (w 0x20240c4822900d1 0x15c01181f70f72 0x1bc09781190206 0x53c1b981290076))))) (q (q (q (q (w 0x1e5c456879480d3 0x8c034822b045a 0xec0a7806f025e 0x11dc2c0403b8252) (w 0x1a9c291803f077e 0x25c0f1835d1292 0x4dc35a89cd1402 0x40c0ab803b0012)) (q (w 0x26011805706e6 0x55403b89ed10a9 0x240bc80230506 0x17f4439400986e6) (w 0x87414640238012 0x24439403b849e 0x28ac2ce821880af 0x1dc0514069975e))) (q (q (w 0x125404782aa80df 0x414490408f88e2 0x4a6004887a8207 0x151c246896b0301) (w 0x134c0708c49036e 0x1f720a7c373026e 0x14a404b814f164e 0x29944be8cf10176)) (q (w 0x4dc4a480090626 0x107a0aac3730d6a 0x84c0228813011e 0xc0c43e832f03ee) (w 0x18643f5404590b2 0x2e44b58045808a 0x129449c893b0eb2 0x14a40b286b5139a)))) (q (q (q (w 0x21e40aa882d01fe 0xdcc038816b0a4e 0x236a047c009026e 0x1d641b9835305de) (w 0x5e4022835c82f3 0x6cc4dd80a30172 0x59435a80970a46 0x55441680ff0a52)) (q (w 0x1c40b5852710f2 0x4dc047831b0d4e 0x24fa022c00906e6 0x4dc022808f8c26) (w 0xcbc07784dc808b 0x17d443e83f9133a 0xa2414781f7045a 0x24e465582ff05a2))) (q (q (w 0x11404d80a104a6 0x14a4293887310f2 0x74038816502d6 0x1ebc35a813706e6) (w 0x1160048155105a 0x95c2948097029d 0xc7c500870f0176 0x252400480450fba)) (q (w 0x1161b986b5026e 0x1c0c0fb897111d1 0x10ec3488589065e 0x164c2eb892b09c2) (w 0x27ec43e80c90d52 0x6fc2aa80a30046 0x21cc04b85230ac2 0x134c18f80e3026e))))))))) (q (q (q (q (q (q (q (q (w 0x94c11d86b50e1e 0x21e41b98a0104ae 0x5544168045020a 0x1192011c0090252) (w 0x227c30d82910b7e 0x147c37a80c3084e 0x14a439689391276 0x95c011807d107e)) (q (w 0x2804269870f0476 0x1ad409b8373063e 0xaea011c1290012 0x28ca05cc3731276) (w 0x1294353851d0366 0xfc35a81370172 0x1c441f80450a52 0x25c4fe40b986e6))) (q (q (w 0xdcc25289910d4e 0x155464040bb826e 0x95c04b89fd01df 0x21e407180bb16fe) (w 0x1f7405c80450216 0x1ad409b89490046 0x2ee004812906e6 0x3be02280e301dd)) (q (w 0x21e405c89f910e5 0x252401187dd0216 0x38c1b986b5026e 0x53e0048129008a) (w 0x22044b888e91335 0x21f41b987030e0a 0xbe406341798012 0x162444084ab1336)))) (q (q (q (w 0x53c51b81790dde 0x25c07785230ac2 0xfc01c807101c6 0x2ec2aa815b0172) (w 0x8c3ee810b10f2 0xdcc35a81371292 0xe840048129008a 0x27ec4ab887c8073)) (q (w 0x23c01c84a50d4a 0x42c43c80b910e6 0x11401187dd007e 0x25240048155105a) (w 0x4a41b986b5026e 0xe61898a648047 0x11634786870709 0x23e03d80431421))) (q (q (w 0x2e604c81ad1751 0x2edc07081b706b9 0x2ee00a80a10d32 0x297a077c4330bdd) (w 0xdbc1de89ed1266 0x53e0218c3a8253 0xcba0aac1b50a91 0x12e431941798426)) (q (w 0x626386862c830b 0x224043830902e5 0x25ec28a818682e7 0x33ec0f9877f03da) (w 0x198c3ce86f9037e 0x1b7c36386250a42 0x12fc2b387b28317 0x6862ad89aa8327))))) (q (q (q (q (w 0x156c36484cd1169 0x175c09284e2835b 0x61a0dbcb6714ba 0x16944a541df837e) (w 0x29e30a80a683c7 0xcfc0868a2f15d9 0x1a64189836b159e 0x28ca10bc4cb099e)) (q (w 0x280c227421f83ee 0x2fc45e68305060e 0x31b456542298652 0x209c24f86431932) (w 0x8ec55c8256845b 0x2b2c2ae86e0847b 0xdbc10f424b95be 0x27ac3f78bcd1032))) (q (q (w 0x15e431b8821160e 0x16541258c6d0aea 0x198411688230bee 0x229c3e389450ca2) (w 0x1c2c1df86e30d8a 0x1b34605421f9026 0x87c40f424b8e16 0x93651084fe843f)) (q (w 0xe443e98b4d1021 0x15a2135c8130012 0x82c0d186950882 0xaf45f983291502) (w 0x27bc3e98afd0e0a 0xf8440881c30606 0x204c40a879f0722 0x2fea0d1c7ef093e)))) (q (q (q (w 0x20840fb8a81112e 0x77411d852704e2 0x182440981d102ae 0x1f4a0eec8190fde) (w 0x24040ee820b806a 0x20543cf81a305c2 0x68e40c826b1026 0x68c1b88bb50fa5)) (q (w 0x204c40c826b0fde 0x2a0430282288347 0x68c21c879f1046 0x1fbc40f821f104e) (w 0x156c4d28aca83bb 0x1a5430b84110aba 0x209c0d181dd04d7 0x68e40f849f043e))) (q (q (w 0x1e7c0d180090415 0x87c4138813102a 0x95c30a81288347 0x12e430e81888253) (w 0xef41dd89330252 0x25a2094c81313da 0x4a424f826b1502 0x4a640983b71022)) (q (w 0x184c364849b0fdd 0x208c340868315be 0x1f4a0c4c49f0d2a 0xd3c29381dd969a) (w 0x127c34a8189096e 0x18d45d882a28313 0x2b2c56f86c7086a 0x132c0c4855d0ab6)))))) (q (q (q (q (q (w 0x1bb4328896d1042 0x7720c4c8110d7e 0x624410809717d2 0xe84480870512da) (w 0x1afc4f683bd0776 0x209c40983b71022 0x207c10f81a30252 0x6261cc88128253)) (q (w 0x4a609481a3901a 0x4a20eec3991019 0xe44408412981fe 0x204c094832b0606) (w 0x3052094c81303ba 0x182459c41dd8192 0x87e2ff89028417 0x9ca137c30d1921))) (q (q (w 0x2032014c0210052 0xe24071810d11c2 0x31a13cc129101e 0x1a5213ec1d305f6) (w 0xfcc1504283893e 0x254c31b8adf1372 0xa7c0008826853f 0x2a4c3f788e101c6)) (q (w 0xa0c24f88230c06 0x10cc4108129101e 0x9e60d1843904f2 0x110c03185d1085d) (w 0x180c1408af30892 0x195c2538b5f0592 0x4341bc84848503 0xac012814c853f)))) (q (q (q (w 0x15ac0d542a1880a 0x6320cfc11f033e 0xe44409418d8c3e 0x1e7c382874d1022) (w 0xca44708301102a 0x6ae094880f0602 0x208c3f7866d0459 0x204c30186090bfa)) (q (w 0x1c240c5422d904e 0x156c2ae8acb1026 0x235c256856c8317 0x2974494837b0432) (w 0x1a421487ef03b6 0x203c40a879f053a 0x1a60fb88130252 0x149c48888dd19dd))) (q (q (w 0x198403488210d5a 0x2b2c310818b012e 0x1f4c13c855b0aba 0x238407980fb01d6) (w 0x1c24362822d0652 0x4a440783011026 0x1a640c81ab104e 0x5ac49981190f55)) (q (w 0x2a041bd807d1802 0x1f4c194852b03ee 0xc0447080e301e6 0x204c0348129101e) (w 0x204c384826a8317 0x1a40d588270316 0x24a430e867c80d3 0x151c0dc857e8317))))) (q (q (q (q (w 0x1a603481a28357 0x7f41a58011141d 0x13943898b850596 0x2bbc646842b0ec2) (w 0x2e4430282450bf6 0x2c5c32b41a38396 0xc241d386bf070a 0x7241d7819e8373)) (q (w 0x1a45c9881e833f 0x4a44078189101a 0x4a62b1887680d3 0x148a0c4cb1d11ad) (w 0x441d41c99216 0xe844b041db9052 0x86655e87f083fb 0x1b1c364840b09fd))) (q (q (w 0x19e4144422d8d3e 0x3e2135c24f0076 0x27c45c8895d0c76 0x1fdc6748abd16e2) (w 0x1a40a6805904d6 0x17dc0e585af10de 0x1f6c0e587030f5a 0x9ac2d4891484d7)) (q (w 0x1fdc229828c84d7 0x464122856100b2 0x53434b85a903e2 0xf1c4c084a70cae) (w 0x41d3887b0996 0x1afc0e5826b108a 0xcdc3ed87dd165a 0x434083810f067a)))) (q (q (q (w 0x1b5438180e30676 0x7c624f882d1412 0x1f6c1f9819f0501 0x132c1c4887309fe) (w 0x1ebc000887b148a 0x33a44ae419f90de 0x1aa41f981eb147e 0x132c35a8bb109fe)) (q (w 0x33a20f5c3170b5e 0x3ba135c1f7147e 0x16a412e860b0f42 0x2e34012827281df) (w 0x14243fb83110ba2 0x12f410b869310c6 0x29a41f9863b09fe 0x1944077859512ba))) (q (q (w 0x1afc2d787af1702 0x159c0ec819f108a 0x26dc3fb40ef90f6 0x7ac07786050bee) (w 0x67c422826b00d2 0x180c57b40ef8b5e 0x1ad443984ff0d52 0x16ea0f5ca450996)) (q (w 0x9e2d7895d004e 0x12f434c836d1689 0xfcc28084ff0a62 0x311c3908791004e) (w 0x21ec18987af10e6 0x741908120804f 0x1f6c28588910fee 0x12f4267821707de))))))) (q (q (q (q (q (q (w 0x21bc28084ff0a56 0x2432090c5670d7e 0x16e43ee860b0b26 0x4841f9841312ba) (w 0x2e0463d83a1004e 0x159c2d78b1f12da 0xc4c35f81eb10f6 0x1662013c19f108a)) (q (w 0x182c1b58217148e 0x18142fb88730fee 0x9ac07780270c06 0x2cb4383819f108a) (w 0xe4c0f885af0e06 0x1b7424f882d1412 0x1afc61640278daa 0x31244c6892081df))) (q (q (w 0x25c52185310276 0x1a5c2d281cf07e2 0xdb43b541218626 0x1ad443d85310ace) (w 0x21cc09081530d52 0x13ec27f8411083a 0x21ca090c9750626 0x21ec2198a6f0836)) (q (w 0x12f426584cf0e22 0x1fda090c1210d46 0x4ee33a88bf1236 0x4ec34b81b91979) (w 0xc64418419f8996 0x13fc20e819f062e 0x2114000887b0996 0x1c0c59687070242)))) (q (q (q (w 0x2204356898a8243 0x225c44040ef81de 0x54c35786b510f6 0x21cc2de80ef108a) (w 0x2d4c27a841109de 0x1f6c3ee88710b4a 0x41c087833d066e 0x484071833b021a)) (q (w 0x1b6c36a86dd1412 0x48624f882c81df 0x9e013887d01de 0x3be18088f910e9) (w 0xa7444086ad10f5 0x23430c87f71236 0x21cc2d7886f0f5e 0x282451d8333197a))) (q (q (w 0x1a42e280ef105a 0x13c448785a30ab6 0x32437084f709d6 0x5a4632816a81df) (w 0x5ac08c834a82d7 0x1f6a0b5c7f7048a 0x1fdc439816b06d2 0x325425d416b8612)) (q (w 0x7ae250865f033f 0x2824115833902d5 0x7dc20e8bdf105a 0x13dc07785c103d6) (w 0x1b84487855d09e2 0x443d40ef8192 0x5ae54e88bf1102 0x18d40c080a10545))))) (q (q (q (q (w 0x14408c86611242 0x1461a085030696 0x21ec356813b1101 0x1aa40b5824500a2) (w 0xc243fb8479099e 0x8ac11183350466 0x2f7c4168a090726 0x3bc2e481f719ea)) (q (w 0x1b842ad890f0b46 0x16bc4b840518192 0x243c67a84fe81df 0x3bc30b89a50b96) (w 0x2f7c416413b8822 0x133c2e48b6303ee 0x3bc208813b0d46 0x9c1ce81208277))) (q (q (w 0x3bc06484d90dc2 0x186414e87f68243 0x1ebc2d7887b011a 0x4aa0b5c87310de) (w 0x1fdc1228b610e76 0x1ebc2d7808d0c32 0x3ac0b5850310de 0x168c2e28cbf169a)) (q (w 0x23642c8303121e 0x20b404681f717bd 0x1b740288395073a 0x146077813b0242) (w 0x1afc1c28c6902ed 0xfe45a084da811b 0x3be31d86390c06 0x2012090c2cb058d)))) (q (q (q (w 0xff209dc02317d2 0x18ec397416b8c06 0x28d441541f18c72 0x9765a68cf28467) (w 0x17aa135c39b00d1 0x9e616c82a305aa 0xa060168c7b0ee9 0x33da155c55d14a1)) (q (w 0x3243bb42bd8c7e 0x8fc3b28b54858f 0x4b44ca873f0b3a 0x31ec01686d885a3) (w 0xc241d3898485a7 0x20f4301883285cf 0xbbe4b2826485d3 0x12ec459809b017e))) (q (q (w 0x89e11380688617 0x22a2186c5a907e1 0xc8646388cb0d56 0x230c21885e10bd9) (w 0x18242fa8c17114a 0x3c00b83ec8647 0x884034432f8032 0x329421888c28443)) (q (w 0x224c01a43378c0a 0xd21a1c605107a 0xd163558c31111e 0x1a543de8421058d) (w 0x1f3c1a2870d06a7 0x17d41a181cf0bd2 0x182430283230642 0xe6411d8245009a)))))) (q (q (q (q (q (w 0x22ec5e980e68643 0x1a5432189a90a96 0x228c461883b0e1a 0xe6419086970c3e) (w 0x91430286090bea 0x1aac4394321828a 0x181443e860910f6 0xc8611d82450642)) (q (w 0x4d4039851b0145 0x1ac42d486650f1a 0x187c24b85ed0a3e 0x1fa446183370a52) (w 0x1ce30285f5194a 0x127c4198a130a31 0x2fec3de804306a6 0x1aac2f487cf0192))) (q (q (w 0x21ea191c1cf0c3e 0x293441d43378e1a 0x152c1a1c87b0732 0x26a419b88bb0d2a) (w 0xc8403983231146 0x18242fa82450476 0x22040b081a680e7 0xfcc20880011182)) (q (w 0x17d454d80730f7a 0xc8612281cf0476 0xc8454d80011151 0x1cc30485f50476) (w 0x1da2190c245039e 0x1a7443e86250e16 0x17d4122823b1536 0xc8e1908ca50c0a)))) (q (q (q (w 0xc8419180011195 0x1c82039c60500e6 0x18aa190c56b1482 0x1de214bc655052e) (w 0x31b456c43238aba 0x201219bc6e31932 0x230c41d88511526 0x10cc47381e2868b)) (q (w 0x78e26584cf0202 0x1a21aac39d00d1 0x17cc466422f845e 0x1b1441287da86af) (w 0x5e43f4435b8bc2 0x343417b86850c32 0xe6c3ec80690606 0x2f4c24786490722))) (q (q (w 0x192419183990faa 0x5e6181817886cb 0x1fa403483910fb2 0x2f4c1b2854d0736) (w 0x19241cc83230faa 0x10a451187e88647 0x15d42a187e70a9a 0x20943288323199e)) (q (w 0x1abc1df88a70496 0x6a125c6c506b6 0x1a543e68cdb016a 0xdbc17b849f0c32) (w 0x6e3ed83990faa 0x133c4c98cdb0505 0x1f54064801b063e 0x1fa200dc7db0732))))) (q (q (q (q (w 0x1f54034801b144a 0xe443ec83990736 0xe44455401b8fb6 0x6e3ed801b016b) (w 0xc8e080831f0d51 0xdbc17b89db12bd 0x1a9445687e71a1a 0x190c1c887d90b86)) (q (w 0x185c38683990faa 0xd961f9892a86b7 0x6c3f280ff06b6 0xd6e3ed83990faa) (w 0x1f9c24785330abd 0x18643f688970d0a 0x92c04b836f05ee 0xd6c3ef82c7016a))) (q (q (w 0x1c3400d86430d2a 0x3fc0bc424b8fb6 0xe641cd87d500d2 0x92c3f4801b0fca) (w 0x6e3ed83910fb2 0x25e20bcc0ff0661 0x92e25386ed0476 0x1f6a1adc60b0035)) (q (w 0x2a44e880690736 0x2e72054c9e70faa 0x13a1bac05d1676 0x17ec12288fb0c1a) (w 0x1c840148ae2809f 0xdfe3b087670e26 0xb041bf804f0855 0x48c08f859d06ea)))) (q (q (q (w 0x226c10f85d90096 0x17fc6468be111f6 0x1d42027c0a9048a 0x48c47d4095812a) (w 0x2521c1c2450bfe 0x256160811f0096 0x2a9c04a8b471889 0x19c1b4860d03ee)) (q (w 0xdd4160837f0856 0x12c08f85930b3a 0x226c10f85d917c2 0x9142ff8c8d11f6) (w 0x13e0548383009e 0x25a04ac39900a1 0x132c356891118c6 0x25459a40a98a4e))) (q (q (w 0xb061cc887c812b 0x23e403443758bf6 0x87c347837f8736 0x21f42fd8375107a) (w 0x7dc00843758bf6 0xfcc38985c90db2 0x137c4ea80ed0052 0x21e4504855509c2)) (q (w 0xe0e028882d12e2 0x33bc41c8661066d 0xa7421e883b09be 0x24b441c43378192) (w 0x10ac3888021004a 0x1c9c19b883300d6 0x9cc008877b0ec6 0x21041d082450bfe)))))))) (q (q (q (q (q (q (q (w 0xa7441d40219236 0x104427b88330152 0x17241f984df1072 0x1b842a5802103ee) (w 0x246c42080c9028a 0x20ac48d8b2b1696 0x13c1c183910732 0x12c2ec85fb1136)) (q (w 0x91447d81a50232 0x1a342c985ff17c2 0x861ba821f0b3a 0x21ca035c39b1101) (w 0x23e4034839b13ea 0x4ac14e832903ee 0x9bc01487130e76 0x13c0a2802111c2))) (q (q (w 0x17fc47d804b1136 0x16743478593048a 0x15a2010c375043e 0x2cec13a87170156) (w 0x21cc4b88710809f 0x2cd441c40a98b5e 0x1a8c59989228157 0x5b406b816e834b)) (q (w 0x9d61728c78843f 0x129c3f68b4d034d 0x99c05a429d848a 0xcde1cc883a816b) (w 0x33bc05a8123169a 0x8432886c50e12 0x27241d082450696 0x33ba05ac29d0612)))) (q (q (q (w 0x48c362887b165a 0x194405a87db12de 0x9141a584a70042 0x2d618489c90742) (w 0xa761f283e90bad 0x1c743c185730059 0x1384134873f0e7a 0x25ba134ca0d163a)) (q (w 0x129c18489c9034e 0x81413541a7848a 0x27244b781a712d2 0x14443e41a78612) (w 0x25a4106837f10f2 0xb943bd43758612 0x81c0fc8717009e 0x7c15a404f874a))) (q (q (w 0x1dec31486230e2e 0x9cc5588bc704ea 0x20ec092804f04e2 0x1c2437f8cef0ac2) (w 0x275401086510732 0xd044e3834b094e 0xc244e483a50742 0x1b142ff8245053a)) (q (w 0x25443e401f834e 0x842ff827516e2 0x9c40288ce8812b 0x9142ff8267012a) (w 0x7c416887900d2 0x271c25389d500d2 0xc244e483a50682 0x20b204ac375048a))))) (q (q (q (q (w 0xdd404a839b073a 0x1dec5588716812b 0x1a2016c02d009e 0x2544f2839b003e) (w 0x158459686fe803f 0x27241d084a70ca2 0x1a401682450612 0x9bc00f882d073a)) (q (w 0x15544f282690052 0x129c4ea8021012a 0xe941a089c70696 0x91414e83091392) (w 0x69c05a81450bfe 0x211401187f6803f 0xb61f584fc8053 0x288a027c61b0b8d))) (q (q (w 0x2be204ac42b0cba 0x2d61bd80a103a2 0x5d407284c701a9 0xc244f140d58622) (w 0x132c293818c824b 0x1c5c0cd8568831b 0x81c23582e505c6 0xda4306805d0e6e)) (q (w 0xeca02ec24500ce 0x10ac55a86e90352 0x1d8434783090bae 0x1dba0cdc2cb0ea6) (w 0xd2c08f849305ca 0x81c38982cb0336 0x69e0fc8245191a 0xd342eb81230855)))) (q (q (q (w 0x1c4c3b081a7190e 0x914646820703f2 0xd2c5c2819a834f 0x2db402d8a0f08d6) (w 0x1740d382730022 0x9142ff8c8d0042 0x90c0908cac8023 0x2b5a02dcb6d05c6)) (q (w 0xe5c034405d80c2 0x66e10d806880c3 0x1a20d3c22500d1 0x192c03441a9872a) (w 0x7e615682a883a3 0xa8a103c2ad0471 0xab417e421b855a 0x2461568090844b))) (q (q (w 0x24a11ac2ad0469 0xae40344093855a 0x90e15689308473 0x2a5a134c2ad05b1) (w 0x2b04034426f855a 0xa8e4ac8068853b 0x1a2152c2ad0549 0x1d5c03442a99552)) (q (w 0xae61568ce8856b 0x8da165c64700d1 0xab467d4237855a 0xbc6178806885b3) (w 0x1a217ec8cf00d1 0xe2c034434d91aa 0xb3615682cc86eb 0x1a21bfc2ad1139)))))) (q (q (q (q (q (w 0xab401342318462 0x9e61568278804f 0x5fa034c06b00d1 0x3b4270406b846e) (w 0x66416840ed8986 0x33e067873482ff 0x276c03d808f1855 0xbbc14741998132)) (q (w 0xab61028c18846f 0x22045a6839110d9 0x3940a342d19432 0xc1419442ef823a) (w 0xdb454641fb83f6 0x1b0c4f985b88707 0x4a446b43898d0e 0xe2e18685e48253))) (q (q (w 0x1f405387a51285 0x132c5f340a78c2a 0xe5e55387ca872b 0x16d410a82011719) (w 0x133c5b1439b8b6e 0xe7e30e8d10873b 0x7541d6c20d12d1 0xb4616887ec875f)) (q (w 0x8141c8896910d9 0x1a44ff88411102 0x256c4da81e28767 0x183c12b81cf0c16) (w 0x2416841e3942e 0x22041d9880b10ae 0xc0447b806885a3 0x1a616889ff1082)))) (q (q (q (w 0x31721dacafd043d 0xca446081f70a72 0xa0c16883011726 0x1a446589ff1082) (w 0x14a430f80a680d3 0x4142678ba0814f 0x202a168c411166e 0x3182034c0690766)) (q (w 0x201210fc077043e 0x3bc2a843b38002 0x5a422a816481df 0x318c1ce8202876f) (w 0x144c5e84203821a 0x28c21cec16f02ca 0x84c5e643bd81ea 0x9be1378c9c878f))) (q (q (w 0x16da1f2c0f50a6d 0x23d21f5c5970c72 0xfbe31f8be50fc6 0x32c41f8cb650651) (w 0x8d45a843fd9052 0x102610485f8846b 0x106e2fb85ff100d 0x25742da82150ab1)) (q (w 0x1ebc43785950bee 0xf1e64483c6883f 0xa6614c829b11ad 0x23f2210c75f1089) (w 0xe1c18885b50536 0x1efc0b88385008a 0x14d463486ef0ac2 0xbc38b40458d7e))))) (q (q (q (q (w 0x20f20b8c311061e 0xf1c45e42198432 0x3cc41c43879072 0x238442743c781ea) (w 0x2ab4419442d9072 0xf1c12e842d107a 0x10ee53e8c9c885f 0xb7a217c42f1916)) (q (w 0x199433e41f983f2 0x10f62ce89bc85bf 0x1a6435186bf0495 0x19fc22585ec8497) (w 0x30c216ac2ed05aa 0x76a21fc8290002 0x7942a086ab1762 0x9ac20a82350abe))) (q (q (w 0x190c0648bfb0d2a 0x20cc38680c50f7a 0x156c14141e5839e 0x110625c8cd2846b) (w 0x117a224c6391895 0x67c33d444f807a 0xa6c1888b12833f 0xc462b4876d0e2e)) (q (w 0x22f2229cc071179 0x1156126832b01fe 0x2bf40b18bd51851 0x259c15583e10846) (w 0x30d20b1c06911be 0x446185270996 0x20c0b1800910a6 0xe644e8883c82c7)))) (q (q (q (w 0x1c60388461900e 0x20e04182f702c5 0x1c4041807708c1 0x52c2558a9080e3) (w 0x19a42b081190b1e 0x132c2f981310862 0x292c3d340838a4a 0x1ffa025c04b009a)) (q (w 0x72c0ca404d88e2 0x2240bb416381ea 0x10ca044c18f032a 0x8e0118a170a06) (w 0x21ea0c7c1a505a1 0x19043dd41a5866e 0x19ec4d3861085a3 0xc4c52a43378d02))) (q (q (w 0x119e31f8be488c3 0x139a235c61f0f49 0x1a7c10b44758c16 0x12160878c66842f) (w 0xb420abc37102ad 0xbe44ed42d18d8e 0xb2e49482ca8913 0x1c7a246c5a30939)) (q (w 0x186443f44958c26 0xee1b5803a892f 0x80a1cfc2f9073d 0x133c68d42038a56) (w 0xc3e187881a893b 0x20d2257c60b1531 0xdac2cc44b38a4a 0xbae30c82ea897f))))))) (q (q (w 0xa5a05cc1af0171 0xf8c07c41af8b36 0xa5e360844881f3 0x16120b1c55502c5) (w 0x2415343e39612 0x2ee09c80ba854f 0x23a013c4d9004d 0xb0c13a408f8132)) (q (w 0x35608e80d48273 0x78208ec2f90331 0x67416941998c12 0x9d6660856e83c3) (w 0x1c0030009 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523538487),(1,17780534069264881301672475809391337476),(3,14942159955973048942596),(4,106115154387097),(7,128657491853445),(8,255041340201673087950111580166),(9,9445795941159391469737),(11,128657491853459),(12,128657491853475),(13,135252212383768),(15,576517381112127529),(16,60480052191273),(17,8449509606301105332326),(19,141301539930157),(20,864775246866464808),(22,65289853518010367826083972),(23,454903697558937605),(26,571993440116744198),(27,1026932878649893001),(28,824258248953741414),(29,8560113508450185797768),(30,125358554259597),(32,108314177724565),(34,2442221541085943939573833958148501204520771590),(35,576530577466515481),(36,2147688455),(37,12214247431),(38,1044961022799683789),(39,8449568162991865798759),(40,125908377141303),(41,572018182752714802),(42,15638241382),(43,900820542130692168),(45,257522661627041750546896986148),(46,3837125451857222901777),(47,101716972601368),(48,12953493548),(52,2080894),(53,68915560935096889872900141),(54,9740205152083120300036),(55,783719254499467401),(56,2854805758325304005589837383918974151925653549),(57,57728051781671),(61,905332389907341457),(63,756688309946753156),(64,900803498022609028),(65,64987622022555619100459033),(66,900812294652502148),(68,17614137114020506693974371236686495750),(70,21103644556690362094476323665446223876),(71,60755828175046305301799045),(72,79174300631085),(73,112159649464365),(74,7424169089927199934634666356178990),(75,13423403111),(78,1144045712696524903),(79,14362927207),(81,11678236816),(83,7933005268139209949286),(84,1031448573777543240),(85,14227767348),(88,77380476818273348853997604),(89,105565599989805),(90,65289927228429318027944084),(91,328789164097150984),(92,55617340012333174761881747),(93,611597996746990192823219945619),(94,55617118570335098304102545),(96,129207985799332),(98,125907840344166),(100,2056421),(102,21270223962005143441419982175125807110),(103,14757800630218742456341),(104,8117522257819062173824),(106,47832715436051),(108,9224371956933029175443),(110,55528894341140),(111,117658147291287),(115,71335183677961888196108308),(116,50583239335955),(118,6174711827),(119,30528771529025054149287942),(123,1463728159052103746),(124,32039855012065095822385156),(126,3837377681477190623237),(128,117112149655684),(129,7859114700806605160595),(132,1031424932129742981),(137,116560313385109),(139,576530577466515536),(142,5192861423273226684442720796483729),(144,468430992672546863),(146,46733204054069),(147,15369732289),(148,1182078345184905416560405706453932130038759428),(149,84023517550922875531362322),(150,10256777044239291965458),(152,999917329072070758),(156,311994441502340579984106831878),(157,7859204788742070648872),(158,968374536876777616),(159,534855084482626399623435165798),(160,7896030720696392024215),(161,963870386419851410),(164,174245674696738706222618857631483460370436),(167,7268845924141365510277),(169,9224389965831564861542),(170,75566055071195379098968215),(171,869295344537821337),(176,5704810549),(177,5704458252),(179,1787965339506909190),(181,454917443333496837),(184,8052366698602980249047719064313862),(185,314456719542172238963349233670),(187,262466260354309245034119086084),(188,5704687652),(191,1427389267286275631820864407653611059051380740),(194,905316444572622988),(195,122610379309214),(196,2150145890765781275614209122549764),(197,9445804952206466949164),(198,35727322918813534223666637718300319797),(199,1031441426146467993),(201,4990047234985571087472224757276757),(204,1744467986620241946654752729407504),(205,92919806844972),(206,576530579479822367),(207,9445804952208547610824),(208,120411020501188),(209,2089338279058619450611052665053190),(210,14362001460),(211,92919806599212),(212,1531948),(213,14967029915),(214,9445759906865351401672),(215,4501492001575671291949),(219,2109625640724807309426744790925316),(220,619036518643388672637969850423),(226,783718705347731559),(228,609133602644441523650286543000),(231,15369789542),(232,1941548),(234,102261359853621),(237,963870387896049716),(238,1108011416508842086),(239,122610379309247),(240,118479453260740757960753158),(241,9224403478279714316390),(242,4645196744150201909267434123624500),(245,77379960377012527562293350),(247,9224480046622017118371),(248,14499631789826468495405),(250,74356059173768744743911568),(252,4827792899038322532088157173989421),(253,3557105699),(254,8154330176474586546239),(257,8560320691627378516121),(259,8412526036265064235053),(261,328785315336847385),(263,3837377684775725506565),(267,959382731389051049),(268,68915413302564516335616045),(269,837765199679471661),(271,534854781291855228594036088977),(272,125905155678252),(274,7084346957107299483693),(275,125905424130092),(276,31435797930625202546573318),(278,1130524467044884628),(279,125906229436460),(280,8707894651364685422636),(281,12080070708),(282,125908779966517),(283,574459795531526292528778248295),(284,11879669804),(286,6752269531131325251685),(288,3800452665382795550758),(289,4706083584322330994627046051708973),(293,522470543129439896253153894455),(294,8117526774614707314738),(296,554003234286264358),(298,96218610196582),(299,100616656707686),(300,5839167508),(301,96218475946086),(302,125356808249369),(303,100617059360870),(304,819750800968704162),(305,783718705347706983),(306,819750800901554279),(308,131403116462125),(309,1581100),(310,105011883991099),(311,8412553067201361715241),(314,17614035701973696881776974019111731204),(316,609136625364710828609026965549),(317,50033618108438),(318,7674714813513627435144),(319,3837377684775188897837),(320,174245675832670022179713743448497237245958),(321,15369732149),(329,2520270078687252070289832651417957198429872178),(330,4685936897922592776233),(331,4058765636908144353325),(332,1825605051164074658084740332044292),(334,1058471817587605548),(335,7859218298442515480729),(336,97926090784102505085403161),(337,125905423613996),(338,131403116503085),(339,609124836751513563539394707559),(340,1031441426146467884),(341,137453249339585),(342,29140078370841),(343,69824827342907),(346,125907236102188),(347,486413501519396881),(348,1026926279431397413),(349,7416419876731041906841),(350,130306759098420),(351,15287460736651202491602309000133214214),(352,15302303844),(354,576530575251619887),(355,1153047412916944998),(357,1153047412648255532),(358,810740302977589293),(360,130857656164522),(362,4827797863492754276470562774933606),(364,105014837395501),(367,9445795942806511280230),(371,69822948237354),(372,1026930678283706420),(373,8449424030210529992807),(375,47830903496723),(376,9445804952204318916652),(377,74355837817346209709605008),(378,70125113998062017867710609),(382,1031441426145919020),(389,4706036548646205154048640669786215),(390,124804368728166),(391,3726508045506934284323),(392,1360467971391464294561896375284919268213309444),(400,8295819996099088210139872303063046),(401,619044376919484125797340569732),(406,30240126828569),(407,128657491853511),(411,633897239908271909052827811943),(417,117653918892117),(418,8412679167999451922518),(420,255035597656455968619560566788),(422,125906228920364),(423,68916889258322026468835528),(425,1153050162836865126),(426,1482796),(427,1071980970558169190),(429,100615515324440),(430,855785096552431766),(434,13221142548),(436,3800358072196287201305),(442,1062975417483051052),(443,101716973527080),(447,70730204146705235390537773),(449,6752323570481449033864),(451,68916593948261414960005165),(452,1371640126715220480156586442479972849815699460),(453,74357719601422754991079526),(458,968391031363125350),(459,125905088069676),(461,17946687563788653775548177312645267462),(462,552176874824317378440274788488),(463,1153052359980818577),(470,55529297059881),(471,102261359812649),(472,7969952807180618244249),(473,963862687757295656),(474,65289115531160426537705608),(475,64684873982274299883602068),(478,50583239565337),(482,1031445275377049801),(483,116560312344597),(497,534854479650705149092980662420),(498,50033483800601),(501,481942341511651364),(502,109412279795844),(503,9076856539041397801062),(504,6715371477258046160941),(506,64987622018081161632620697),(509,69218862391235961693569126),(510,6863008549519455862829),(514,11953868503918762827780),(515,316942876375770539037487734790),(516,3800484189480675549225),(517,1053962173867958469),(518,21762362033678585266511876),(525,125355600715879),(527,564558690153959099783505616914),(528,5071122393764535015005094836355108),(529,1026932878649892996),(530,7933059319032393703527),(533,179226167279687),(534,954863188640956436),(535,310372747230726668386944216097468218449945),(536,118210990497894),(537,14362935495),(538,15772442726),(539,1053967672365301863),(541,8412553067209079300141),(542,468430990793285667),(543,60755865059530549182119988),(544,9445795942808189149329),(551,574473094822490827905702142088),(553,125358553464885),(554,68916889231289975759609906),(560,855784546662424678),(563,15771975782),(564,33551602663466231138893870),(565,968384431072108646),(566,112710814679172),(569,9076798001594171441305),(570,129204898570342),(571,120407396073604),(572,129203489095812),(574,8634067138275356352716),(575,414363603458793491),(577,70375053041696),(578,959367338091946117),(579,70377267748926),(580,1153051260469190801),(582,1058473471150563529),(584,1153052362061488304),(585,163424709612943488351884935172),(586,828758550046113894),(587,129207985676457),(589,9445858986599190536233),(590,65289853472986468395065491),(591,2105397),(592,1153050712794071142),(593,4848070355068280757613172922318951),(594,7932955736791659724953),(595,69822948237350),(596,9076626847212990832787),(599,70125003304086777667854438),(600,30238650343444),(601,8154429271610985324646),(605,114912656949392),(607,9076622342514053021798),(612,14647120165776485146642),(619,981902380739747986),(621,17614380564840611455486289553618477062),(655,9076770979995400216723),(668,129207985578148),(696,824258248618221716),(697,12913288357382577635358),(702,139652943790294),(703,122610177982622),(704,139652943790238),(705,139652943757470),(720,1053967672365326439),(723,131406874599526),(724,15235047526),(726,135805726679142),(749,990909029500002437),(750,202679577162711057),(751,131406874861670),(752,17114718310),(754,9076870068534930620518),(755,131404995551334),(757,9076870068534930358374),(758,1071984267951915110),(759,9076870065234516426854),(760,8781618563517892575334),(761,15638012006),(764,463926292661215268),(768,8228211744305860296852),(771,3726571092053426774024),(773,16577388646),(776,1049464070926041191),(777,15637749862),(783,16577650790),(786,17114783846),(791,1067478471247413351),(802,1153052361860161737),(806,1783483732595408962),(811,576530577600503863),(813,1648378493627318318),(815,16040943718),(817,140203773485158),(818,16040452198),(826,125909249466537),(842,17181745372),(857,1031441426146426982),(859,1062975417483550822),(873,905329640255856742),(882,120411020501140),(889,8154447287659701805158),(895,1153061708313116862),(896,8412399873894994190360),(904,1062975421309165769),(905,14499438098204019703812),(906,30529029805961730265759748),(907,14647012050793696116740),(908,14794586003383372529668),(909,1806001730732261442),(916,316940458487035140954776567812),(919,1769972933713297474),(920,14499546213186808733714),(921,166075409153982029772783138995967258312708),(922,14757800630218742456338),(929,166074079925996150794854710949343190368260),(930,486445941139071012),(943,619033495000543447372092186660),(950,262470491963644309505084358662),(954,174245675508116800759282922938572032049158),(957,14610105065593773359110),(962,1053962173263708200),(969,32039744327097051387052036),(970,963859390498111574),(971,810737003167514676),(972,109962437927015),(976,1071967224515027046),(980,567041524839886939475305341031),(982,70377267748896),(984,7121267469050499432550),(986,7969862727489610219665),(988,905329639316308121),(990,15369535590),(991,122060489269402),(997,129757741351014),(1006,105563989098628),(1021,819744202422255670),(1024,38689020811405656854831124),(1035,129207046316134),(1038,328789163828871193),(1051,1787965339506868230),(1055,64987179224166896868991112),(1059,102266796236867),(1060,1053962173800874068),(1070,55529028624429),(1072,1031423831812808851),(1073,463922444504809545),(1077,70125113998057619821199513),(1090,7010587004609315938406),(1091,7416415369282788204646),(1092,990909029164671124),(1094,4320608862524291282464005604655240),(1099,6789226047682825085001),(1110,5839167541),(1111,8707894648615906992292),(1112,65592084932391524145184900),(1113,8560230603689764896913),(1114,633900866390546823362899493064),(1115,900822184887754788),(1116,70125667467949770584670341),(1119,9224389968582357172326),(1122,1153052361323315376),(1124,1062977070777794662),(1128,21269798100735665000931362145426341894),(1129,423386197889835030),(1131,262470491963644302907209203716),(1132,864796144299327633),(1135,2056318),(1136,3691421716),(1137,163424709428498568361369796612),(1138,970583681111988267770926202886),(1141,3984965149814423920681),(1142,3984965149813551734820),(1143,3959857172),(1144,55528894382121),(1145,8560118005452541993105),(1148,29140413947945),(1150,262473817026188621641226010630),(1151,9445602264932320272537),(1152,12953460894),(1154,9224480046622621474994),(1155,9076798002144061595798),(1156,7933045818130055766118),(1159,128657693253824),(1161,972894631594459205),(1164,8191322758109136601190),(1165,572013781484757033),(1166,1049449226176331828),(1167,9445804952208547520681),(1170,101716168220724),(1171,94019519832167),(1172,11879653420),(1173,5704810516),(1175,130299040931876),(1180,74355727132375418508853392),(1183,70124449807171929561407590),(1184,2109620689871344523598971118075908),(1187,56631627382820),(1188,9076626847213192241302),(1190,33551602663442038795665414),(1191,1044943977483362406),(1194,140754267250885),(1198,1026926275069509668),(1200,8154330179773658431648),(1201,968380035307593881),(1204,3959857188),(1208,15906373732),(1211,7416383839136856023180),(1215,9445795929612371746983),(1216,69822948237334),(1217,348488360658933377165029631386907336450151),(1219,454910296507981849),(1220,2596410900364356922266424044683280),(1223,70124486763723117422739619),(1227,486445391383273517),(1228,6789226070776260657254),(1231,8449577176790941769861),(1233,8449581680390569140357),(1235,11879653534),(1236,125908377215078),(1238,14462427510968596635652),(1241,8191327264458147430550),(1244,120410819035284),(1245,122607426191521),(1247,9445602264932320223377),(1248,46732801245209),(1249,31133566426180300218638372),(1250,3800484172986323378212),(1252,463904850171019305),(1253,1108014715043725414),(1255,8818408463377464803430),(1256,32439150157865),(1258,32439284391977),(1259,9076653869361651851427),(1260,71334740861516989435388037),(1262,9076870049839205630051),(1263,9445795942808658911401),(1264,864790645600198802),(1265,5704687666),(1266,5704736821),(1269,495452590436966473),(1270,106115691372688),(1272,40134926082068),(1275,3837377677627759034388),(1276,55531042054164),(1277,55531042054197),(1282,46734143463449),(1283,828762947690086502),(1284,1482810),(1285,125909249663177),(1286,50583374045204),(1289,9224480046622352777363),(1290,1153058959198486737),(1297,60480052568134),(1299,47832447000596),(1300,70374449086489),(1301,463926292795432998),(1302,391847256133091353),(1304,50583239565332),(1305,7416419880579332604062),(1306,12550832180),(1307,67626139820052),(1311,824258248953856148),(1312,468414498118901777),(1313,74355690229874573739974759),(1314,990910129817329812),(1316,1112510068736827588),(1318,6174711861),(1321,140754066047181),(1323,3556974614),(1325,14351864145614343290884),(1326,6107619398),(1328,1062975420436652134),(1329,609123930057148783290159931400),(1331,9224389968582155886770),(1332,59380540940324),(1334,9076870068531105128550),(1335,8707894635969509474406),(1337,74356059178275094559613072),(1338,6752301057431114416230),(1339,619044377214654560521313239220),(1340,9445858993204851482726),(1341,30240126902313),(1342,1026913077574344741),(1343,860244157367992361),(1345,887268507200036900),(1346,8560284664479895593158),(1347,9076793500193768792262),(1351,50583374045252),(1353,55529028624425),(1360,69218862391245859177250918),(1361,4722780864068981432389),(1362,7010591510958192271462),(1363,15906676780),(1365,7932955736791659724959),(1368,3800295016303744548899),(1371,65289927228437015951573145),(1373,9224480020230516654212),(1374,486445391383207977),(1377,2251600032976984778332598683672619),(1378,382846103521140741),(1379,1053962173263855674),(1380,108314177724548),(1384,21103644626023769412527744235839275014),(1385,15906586816),(1386,486445941138989091),(1387,3837125451857222836232),(1388,1053962173263806516),(1389,140753327849651),(1390,16845996224),(1392,69825095966779),(1393,22541666254865),(1394,314468810017930061360973086726),(1395,9224362949183414984863),(1398,75566940483364826897465493),(1399,463926291654434857),(1400,572011034249224245),(1401,314468810017952583208743059462),(1402,12886376533),(1406,106114550341785),(1407,534855084482621866335315386423),(1408,1053962173263822902),(1412,7859263336088862007444),(1413,1677885447),(1414,5839167513),(1415,128657491853504),(1416,8375812720143709257879),(1418,75318694191124),(1420,15905620012),(1421,576530575251464215),(1422,6107602964),(1423,70377267486751),(1424,619036518643420245669688066199),(1426,7416419872882348507272),(1427,815249400431583365),(1428,454910295165706265),(1430,2105470),(1431,5704802324),(1432,549493036716564530),(1433,959382182840967301),(1434,14228562004),(1438,108312969625746),(1440,6174711875),(1445,130304208306228),(1446,3959857177),(1447,32439284260889),(1448,71335072983983906331328644),(1449,1062975419295498403),(1452,12148080680),(1454,9224480051020600803506),(1455,576530578674245687),(1457,1031440325292630162),(1458,6715371477258046119973),(1461,33551602663466231138893873),(1462,499956736397221924),(1463,549493036313698323),(1464,481942341511651369),(1466,74356833937021490886369432),(1470,3984965149814021595204),(1472,576530579479969879),(1473,990910129817165977),(1478,207996898847158477818741964804),(1480,22542136057861),(1481,5704704053),(1483,68916889258320926755881160),(1484,4685950428514630565959),(1485,8707854107422362206348),(1489,1053963823135277114),(1491,990910679572963476),(1493,653663775507530689626870317060),(1494,9076843043634604195911),(1496,1126015367845797990),(1498,40135731519513),(1500,423386197889835033),(1501,125357748199527),(1502,130306759114806),(1506,990910679707459780),(1509,38690312196115996345032777),(1510,486445941139087396),(1513,116558433525781),(1514,1112507869512106132),(1515,129205569658982),(1517,119988322720105807885680644),(1518,40878142403238241188233617921160921126),(1519,3691421732),(1521,3691421721),(1524,968391031162069145),(1526,1071965574308085862),(1527,64987621946024667106189460),(1528,468429891147571236),(1529,434195),(1531,70125667467947571359850649),(1533,15369273446),(1535,3837377671030823256069),(1536,7969822189595405746312),(1539,696373),(1540,41543364890752995782598201984075350168),(1542,1026937276964839561),(1544,7969822190145161576581),(1548,3557064729),(1550,125909316288644),(1553,3800484182882397790244),(1559,7859258846234472407188),(1566,3837386693623241170979),(1567,1153052362061250669),(1568,9076626847213796245663),(1571,70375053008913),(1575,55531042054169),(1576,5350015188124945465374),(1577,1153058959399805141),(1578,1153052362061488329),(1588,571991241496305699),(1590,1153051261677510782),(1591,74356059205296692592320662),(1592,12064494896574430781444),(1594,463903200232415267),(1596,38085258972452033805811718),(1597,576530579479838767),(1598,8449599694786998206597),(1605,1026919682362122292),(1607,977373488116531337),(1614,102266795630628),(1615,1053968221517553861),(1616,15906586724),(1619,1053962173935091798),(1623,8117526774615044055188),(1624,102266795630643),(1627,70427861921266792626692243),(1629,905319193217540233),(1630,619044377030187124733630783666),(1634,1153052362330144913),(1636,1053967671761666148),(1637,75566645439072129009475747),(1644,64987621946024667173355673),(1645,1053963823134998552),(1647,8560226109437932511365),(1656,864790645130338453),(1658,12886253717),(1668,47834460512281),(1671,69824827408406),(1672,9445804950007443751057),(1673,47832447229977),(1674,40133852315665),(1675,9224425999028509573298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481345 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2002c525120d 0x1abc03442c38da2 0xbe6356806885a7 0x1a2224c6cd00d1) (w 0x189403444c38d9e 0x131e3848068898b 0x1a21e4c3c900d1 0x178403444d38dee)) (q (w 0x138e330806889bb 0x1a2272c66700d1 0xee403443bf877e 0x139e2bd80688773) (w 0x1a2274c57500d1 0xf3403443cf879e 0xf061e08068879b 0x1a21e1c3c300d1))) (q (q (w 0x19ac03443cb8796 0x14062bc806889df 0x1a2282c66300d1 0x1bec03445098dfe) (w 0x143637e80688a17 0x272034c6f900d1 0x1b8c2c1409d8dc6 0x144e371857c8a1f)) (q (w 0xf4a28ac6e30b01 0xc2414943d38dc6 0x146627280a28527 0x66e0cd81a70fb9) (w 0x14520d3c6510a11 0x1b9428a451b837a 0xe54098813f037a 0x6ac286413f8996)))) (q (q (q (w 0x14561e4850a8357 0x1a5443e820d02f1 0x152c526451d893e 0x1c440cf451d8a3a) (w 0xb3c112452180aa 0x896662867d0472 0x23f428587051545 0x21645f8887b071a)) (q (w 0xc0c183860b117e 0x7ec194884505fe 0x8942f988731526 0x148443e8605041a) (w 0x1884233865f086a 0x156c4878add15a6 0x99c3d7854b0aba 0x7ee28e8879093e))) (q (q (w 0x1b2c112c96910b1 0x1b8431b8bcc8473 0x21f4302820d0472 0x7ee24f81fb0d2a) (w 0x246211cc20d1831 0x27a167c5610232 0x6f428743078a52 0x234206fc0df0f7e)) (q (w 0xabc0e585670752 0x20ec1048b71056e 0x14943f88c8b0faa 0x20bc3d186d30a56) (w 0xe363828b1f107a 0x14761b782f71549 0xadc2dd83f70ed9 0x14743f8820916e2))))) (q (q (q (q (w 0xba402283a10752 0x14d441787a31066 0x1b8431b8127107a 0x6e4414826b163e) (w 0xe4441584cd0e0a 0x1162ad86c90e1a 0x322c0d082091505 0x114369838d0fe2)) (q (w 0x133438281b91052 0x18dc093883d04d6 0x1c341c8882b0dc2 0x34420dcc55b0d92) (w 0x7cc10d42b78be6 0x10d423388bf03e7 0xaac56c857f04d6 0xf0403481bf0772))) (q (q (w 0x1c3446f84dd0a16 0x27744754521898a 0x9ac31b8b4b0866 0xadc2908c6d09d2) (w 0xc241a3823b00e6 0xf0441589010146 0x1a41d083b9037e 0x131446f84dd0a16)) (q (w 0x196a290c70d1052 0x1e4408d873100a6 0x290419087d511ca 0x26cc41984270a4e) (w 0x1cc2b083950a46 0x195c5af84870232 0x27544c086bf094e 0x187c4158309074e)))) (q (q (q (w 0x441d83910996 0x1e8c26c85210e0a 0xe441d740539052 0x213c1ad80091006) (w 0x1f04445885d006a 0xc8630989de80e7 0x20ca1adc4531079 0x228407f84538732)) (q (w 0xe4447781d481ff 0x3fc38682c7114a 0xe4443240ff88a6 0x14861c8886888a7) (w 0x1e8c41e80ef04d5 0xb1c2aa8b410732 0x3fe38680ab01fe 0x9ac60380731179))) (q (q (w 0x1ce07f870d058e 0x2c62ad80b11371 0x3fe1c8896903a9 0x63446142c78426) (w 0x214c35f8001074e 0x1fa41c8800910d2 0xd4c3e48893006a 0x1c14039870d17ae)) (q (w 0x15453c81ea831b 0x7ae06483530c86 0x1c340f5818d100d 0xe440ea418d858e) (w 0x7ac0c689d10a42 0x3345ef418d8e1a 0x9aa066c3a711c2 0xe8428e418d831a)))))) (q (q (q (q (q (w 0x19445af86ed1052 0x1afc30982f70cfa 0x70466c851286a7 0x1f540c187b10266) (w 0xbb4480881d14e6 0xf6c1eb82fb07be 0x25320c1c60b05c2 0x1c143758c7b188e)) (q (w 0x22c1fb848a8383 0x11a2045c63b0aae 0x1a04255808b16da 0x824417870d0ca2) (w 0x19417280b685c3 0xea4579808b0eda 0x7042b282e10dda 0x8240298b710306))) (q (q (w 0xaf458f83530fe2 0x20bc41e86bf008a 0x20ac41982e90f46 0x7ac1c8826b0732) (w 0x1cc0c687050e1a 0xe5428d8130808b 0x196658832a80a7 0xca2039c0e3087e)) (q (w 0x4c621f80b794fa 0x12ac0c1c7050b21 0x7be2d481ee831b 0x118a09ec13d1231) (w 0x20ea170c45d181a 0x22ec4288867024a 0x210c4f2882886a7 0xd4e1a98001109e)))) (q (q (q (w 0x278c3f8443f9882 0x20ac35f819288bb 0xbfc352870511e2 0xe4402285f308ba) (w 0x2aa0c9c2ff0732 0x1ec417f8193016e 0x114369860b04d6 0x6a05bc39906b6)) (q (w 0xd4c30580b7008e 0x11042a583910e0a 0x1142f9870d0dbe 0xd0c45d41938732) (w 0xc820c9c54b0326 0x1b7c2a5870d031a 0x2c5422f418d8396 0x24ac0c183f30956))) (q (q (w 0x152c2f981cb078e 0xe6402281930862 0x2a1c542855e8307 0xe640c187d48687) (w 0x187c21883430a52 0x60e02281930be6 0xe440c189e503a9 0x1f920c1c39906b6)) (q (w 0x2ac44587c1006a 0x10c41a185290306 0x1140c985f30c3e 0x19941bd83b48307) (w 0x115c22c87d50f2e 0xc840c686b70cfa 0x10e40b081e505ee 0x10542f9870d0dbe))))) (q (q (q (q (w 0xe640c187bd07e6 0x2b243d84161808a 0xd4c29486f2831b 0x1f0401a87e5031a) (w 0x10540b080ab1116 0x60c06287bd0abe 0x1b7c22083990722 0x58602285f30e1a)) (q (w 0x30bc10d81ed0bd9 0x197c23384a105aa 0x1c3420584f709d6 0x9ac1c880450be6) (w 0x60e0b0855b0dbe 0x17ac228807317a9 0x119c3d081ed0bda 0x17cc2d480190cbe))) (q (q (w 0x156c2ae83990722 0x1ce0c1804502c2 0x329c08bc705022d 0xe44039821b08ce) (w 0x14c2ae854b04d6 0x12ac02281610ab6 0x60e17682de80e7 0x194435f87051701)) (q (w 0x128433d8ba3194e 0x156c029818300e6 0x1c3436f81610aba 0x1ce1c880450be6) (w 0xcbc24c89d90121 0x102c27c8c8f08be 0x1b8434f86c9045a 0x10c42f3843e82c3)))) (q (q (q (w 0x14bc45c846c8307 0xd4c3d88a73129e 0x1264018845e8327 0x4540b44031881e) (w 0x116c03f851f026a 0x34638280d083cb 0x2e6c0f284630a52 0x60c0c980310122)) (q (w 0x2b6c1cc839114a6 0xf7c1ed86650146 0x110419081610d0a 0x17cc13580730cbe) (w 0x2b62018c70d008a 0x2b1c3c28cc9075a 0x58636486e08123 0x1c3419080310122))) (q (q (w 0x1cc09383990722 0x4f460440318cbe 0x14bc30f84d10aee 0xdc41f0413d8146) (w 0x2bf4294835313da 0x20ea0c1c2e1027a 0xe1c2aa8a0d1462 0x55c0c9c01b078e)) (q (w 0x10c42d685e706a6 0xd4a0c1c0a30306 0xabc41d41938326 0x278c40141e59056) (w 0x7940ea849b0606 0x49c1c8870d06b6 0xf841d083990dae 0xd4c0c98afd06e2))))))) (q (q (q (q (q (q (w 0x18dc33884310b5a 0x1cc09386650062 0x1141c8826b0732 0x113c06341e58e1a) (w 0x34404c8afd1976 0x1c34048818303ca 0x9ac1c880450be6 0x199432f8073024e)) (q (w 0x19c436b86490c6e 0x6120c1c3990062 0x47403d83dd007a 0x4f430f8a76807b) (w 0x337c121407b8a5e 0x1ec435837b00fa 0x17cc38682e1007a 0x49c1cc826b0722))) (q (q (w 0x1924332865f00e6 0x1b4c01886710dae 0xd4a01ec0450306 0x60c369803d0862) (w 0xf61cc8391008a 0x36c088800d0649 0x13343dc8caf0d52 0xcbc2d685e70bbe)) (q (w 0x1c0203dc6d30cbe 0x32c41958c9d01e6 0x9ac1c8813d83b6 0x1b4c03981270732) (w 0x149409f4183808a 0x4fe02286d30306 0x1ec09f852b17ed 0xe641c880450be6)))) (q (q (q (w 0xc436b864900e6 0x32c4098407b807a 0x544231839503b6 0x28c57383e102ba) (w 0x6844bb84cd031a 0x2bf4049847d0dca 0x17cc38685db0a56 0xe641358391008a)) (q (w 0x199432f8073024e 0xc433886d70c92 0xd9a098c07b007a 0x118c1be85ad0bce) (w 0x2b9c0d9807f07c2 0x36c1ca850f0132 0x104c08880d901ae 0x11f437281a1099a))) (q (q (w 0xcac1c6882a81af 0x36c088800d064a 0x26e435480e305fe 0x16b42ef844d099a) (w 0x49c1358391065e 0x1ec09880d70c6e 0xc432486d70ce2 0x17cc1cc80730cbe)) (q (w 0x36e022803d0e1a 0x3c22f80331371 0x26428740338826 0x117c00b80d900fe) (w 0x1fe29284f50222 0x169c1b383d506c5 0x102c56480df0d52 0x182c4a7810109fe))))) (q (q (q (q (w 0x36c019807f027a 0x1ec09880d70a4a 0x192436b8671007a 0x1142f9870d0062) (w 0x49c1cc826b0722 0x11f2018c65f00e6 0x1b2411680171162 0x11ac1a940338dc2)) (q (w 0xf608981150f62 0x6436981250ff5 0x2444248ac715b2 0x19bc093803302c2) (w 0x1cc32f8031096a 0x1c3402283910732 0x15240de80e080f7 0x5c0bd86c909aa))) (q (q (w 0xe44019803d00f6 0x28c25a865f0732 0x2b6c33280450972 0x1cc38680310cde) (w 0xf60de81548067 0x197c0198161001d 0xc43378045096a 0xd4a018c0730e1a)) (q (w 0xe641c880450da6 0x64c1ed8c3e8067 0x9ac3868c6f06c2 0x1ee1c8839906a6) (w 0xe6419580b71075 0xedc0718073024e 0x18dc1a8819315fa 0x1a9417f8adb0bd6)))) (q (q (q (w 0xcc1a9860b00f6 0x1142f9870d0862 0x1cc093826b0722 0xe6404c80a10062) (w 0x1a9463780d080f7 0x1fe1a9860b0bca 0x1fa05bc5771231 0x1142f9807b0066)) (q (w 0xc403983990722 0x6e453e833080f7 0x1cc093839904d6 0x104c4dc807f81c6) (w 0x1142f985e5061a 0x182c09e40d18062 0x49c1cc826b0722 0x76a06bc0d100e6))) (q (q (w 0x13ec4a780e300ca 0x35c2ed852b08ee 0x1cc1cc839102f6 0x76a032c0450be6) (w 0x1fc07040d78876 0x182c2f286a501a2 0xe64135839101ae 0x1142f98073024e)) (q (w 0x2dc03d80650062 0x114364807315ce 0x1c3447f813e80cb 0x112c22881a081a3) (w 0x19403f8cae81b3 0x2b9c05b807b01a2 0x1963648073008a 0x134403d89ed06a5)))))) (q (q (q (q (q (w 0xe641c88065099a 0x4cc0c940658132 0x1b84019863706a6 0xf43df869909a2) (w 0x1c3403281bd036a 0x49c1cc826b0722 0x7e2019c6c900e6 0xf612f87a10776)) (q (w 0x10ec41584a71051 0xd4c21885ed0476 0x17c41a940658be6 0xd5a032c06504aa) (w 0x35c1ca85251622 0x3642f6825504b6 0x1a0c051803d00ca 0x11ec0198901056e))) (q (q (w 0xe4402285f30e1a 0x1cc093839904d6 0x187c3ca40338062 0x3c00b80190002) (w 0x1b5c31f8bbd14ee 0x24436386e08033 0x9e4233403d8032 0x5c1c54065886a)) (q (w 0x1e84032800f065e 0xf2007c5f30c16 0xcc0078019123e 0x1cc093803118aa) (w 0x17cc1c8826b0732 0x1f5a007c70d008a 0x20a44278853130e 0x2f4c47040179096)))) (q (q (q (w 0x20f417488ec8033 0x5c00c80ab1066 0x10c01f839d1372 0x90c148800b03ee) (w 0x10cc2f681ef04c2 0x2fc53b854509d2 0x124434186370c7e 0xefc1dc80690cfa)) (q (w 0xf0405182b703d6 0xe6413583c31202 0x137428583d907aa 0x3c262870d11be) (w 0x1f544e887d8802f 0x452018c7d10033 0x2ee401881691822 0xce296834507fa))) (q (q (w 0x42c0af809304f9 0x26e401b8164807b 0x31b42988677007a 0x1c340a18033116a) (w 0x26e2019c46f11be 0x9642164037820a 0x234c08c80e101c6 0x21401b834507fa)) (q (w 0x1a943708677018e 0x24c21182610bde 0x10cc019800b002a 0x14fc2a3854509d2) (w 0xefc1dc83a108de 0xadc0f580690ac2 0xf0c48083c10146 0xf641ea839904d6))))) (q (q (q (q (w 0x1c3446f84dd0a16 0x5c309800f098a 0x192425b86808067 0x5b42178030806f) (w 0x144428b84ab017e 0x18fc1f78681084e 0xdc15b81eb0122 0x119c0f989ca807b)) (q (w 0x15fc01e84cb14ee 0xf6400b86130066 0x1a4135839907aa 0x28c01b83bf0772) (w 0x142c1e189010782 0x3c26e84c511be 0xcbc2f2400f8e1a 0x131434e84c30892))) (q (q (w 0xb4c1df850c802f 0xf60e781528067 0xfe30982570515 0x10e1e183c10145) (w 0x28b2022c31314cd 0xb4c28a40658612 0xb4c1e6850a80e7 0x1fe0fd87f680f7)) (q (w 0xa82042c21d131d 0x1bcc02940918c76 0xbec26383e080a7 0x2de03386068157) (w 0x142a063c4dd0a15 0x1a6c10d826905ae 0x34618b83150d42 0xafa06bc4e30c69)))) (q (q (q (w 0x3661d1877b17b6 0x235c0bb86c30709 0x22e256808a81b7 0x9cc0cc8bff11c5) (w 0x19c08d811f0246 0x8fc21e827281bf 0x38609687170852 0x2465348091128d)) (q (w 0x64023c705008d 0x55c1ae81bd0066 0x156c1688c9e8033 0x2d4c2e28b510ce6) (w 0x714131800d0b4a 0xf6c1eb8019124e 0xe64133890105da 0x190c1c8869504d6))) (q (q (w 0x8c4191829c801b 0x32f200cc5a30442 0x406275841d1592 0x16442c6829515e5) (w 0x44641987a3105e 0x159c00681fd0ddd 0x1f541b88be91076 0x1afc08881c30396)) (q (w 0x20a404b870d0a96 0x142a006c00f003e 0xefc271811385a6 0x188400f8829001a) (w 0x20ac007826b0d8e 0x1c44416870d0722 0x11c42af863f0b46 0xefc089400d88f6)))))))) (q (q (q (q (q (q (q (w 0x27545208c788227 0x61c41d81970852 0x1e8c285850905f2 0x4541d08346822b) (w 0xc242ff86211066 0x91401083911056 0x1c3427181131052 0x456416800f0d8e)) (q (w 0x10c1eb84b90d01 0x4b609c8270823f 0x15fc41e81970412 0x142434b82f90e22) (w 0x91408a811f0a16 0x138c08988290042 0x1c3413586210f46 0x17fc31f86c70abe))) (q (q (w 0x11ec238882d001e 0x9dc0578590822b 0x16c3ba82e5039a 0x4c63828b1f0bfe) (w 0x1eb4044802b01f1 0x73414a87748057 0x2af44a3863b0056 0x1e8c4178c75163e)) (q (w 0x10e441e82090e0a 0x9ac26c854b0c42 0x20ac08a8705001a 0x20b4007855f0722) (w 0x20ea015c47b08e2 0x19445f4813d9796 0x18440e5819f0faa 0xac41980970222)))) (q (q (q (w 0x1c1400f800d1052 0xe442ff882b022a 0x18fc386826b001e 0x152c3108267105a) (w 0x3623d84710abe 0xd7a015c19d0501 0xf341af4111854a 0x142c2718436822b)) (q (w 0x48c1a5413f8d52 0x194401084dc8287 0x54e160835a82a3 0x55636486e10ab6) (w 0x20f20aec6c918a5 0x57e2aa82c1149a 0x1064004829310a5 0xca422a81f714fa))) (q (q (w 0xd419587e901c6 0x9ac56d88930f92 0x237c35c869f0d3a 0x554664855d0dc2) (w 0x22f41c888690606 0x556160883d02be 0x1ee20b0c4a30cf9 0xbdc004837b1306)) (q (w 0x5a62fa841b1776 0x29438989ad088d 0x229425d80eb0852 0x1a0415d84ab11c2) (w 0x138c0fb821103fe 0x224c3e480010652 0x99c1608471107a 0x1f412140a5828a))))) (q (q (q (q (w 0x25fa0bdc61d1666 0x1ed414480a30976 0x238407180b500e2 0x132c0bd832903ee) (w 0x5a405288c30a4e 0xdec429800f05ee 0x55413584710012 0x54c1c888690606)) (q (w 0x1fa2038c2c1107a 0x20f41c8807104ba 0x274440340718582 0xe44135886900e2) (w 0x2c64038c2c1107a 0xe444b48868814b 0xb0441e80a514fa 0x2d61238ab0814b))) (q (q (w 0x110c11d84ad036d 0xfcc2118429029e 0xca412688c30422 0x22940d68bbb0a4e) (w 0x192465084cd02f6 0x57c45e800f05ee 0x214c658826b0dbe 0x1f24004837b0722)) (q (w 0xb040528071107a 0x1fa41c8825c80e3 0x1c34160883d00e2 0xb0c039407190fa) (w 0x296277807a80e7 0x1cc1e48111071d 0x28a088c2d30586 0x13741784153879e)))) (q (q (q (w 0x456129811482ab 0xb4c5ba81070fb9 0x4520afc485147e 0xf3c555411585a6) (w 0x1374309868282d3 0x1124282850a82f7 0xc746374183898a 0x55e099815704c6)) (q (w 0x20aa0c2c37b043d 0x5041ae418d83aa 0x37c0a5414186be 0x82a06fc60500ce) (w 0xd5a0c9c06714c6 0x164c094887b02a2 0x21bc3d788eb15aa 0x4a63028b7110e6))) (q (q (w 0x20b410681a90449 0x7ea0ccc35500e2 0x138c039419d957a 0x2cb437080b3121e) (w 0x2a4c422819d0c6e 0x237c416817910f2 0x16ec1ff8128833b 0x235a094c605157a)) (q (w 0xc2418783891662 0x18ec26d8a090b62 0x3f40768b710252 0x181443787af01de) (w 0x21ca094c555033a 0xfe42a284d706ae 0x23ac2dd875f0b26 0x2af459684dd00d2)))))) (q (q (q (q (q (w 0x13640ce860511be 0x6d6094884505a6 0xdc67889bb0179 0x28c09b855f140e) (w 0x1a41e781870a7e 0x237c26e807b0a16 0x25201bc36d05a6 0x14f43c787610ac6)) (q (w 0x235c00387130982 0x5dc02d80ed0712 0x1654204820f18ea 0x2cb43708a09006e) (w 0x6d431b863b0c72 0x4a4422836d00d6 0x1ebc46f84d90aaa 0xae40ce860510de))) (q (q (w 0x1e03887db0332 0x3440df88bf030d 0x119c0c1843500d2 0xd1a01bc8df098a) (w 0x9141388139074a 0x243c18480370042 0x2c456986e11412 0x2114596815116e2)) (q (w 0x1c430287af11be 0x1ae43c810d0572 0x142c03483cf030d 0x1ee370890f09c6) (w 0x2fbc01380b115a6 0x1ac169831306da 0x237c0038879021a 0x66415c819d0c0a)))) (q (q (q (w 0x2412003c0710fb6 0x1ae31f8ad30b42 0x2b6204ac4dd06ad 0xb4c00d400d801a) (w 0x13742f98c548163 0x31e26280c6817b 0x137406381df00d1 0xd5411c882c8253)) (q (w 0x262209cc00700e2 0x72c5718b1d07d6 0x27dc1ff8555140a 0x60e302820901ea) (w 0x6660e58c750111 0x2f403484e9161d 0xfac0cc84dd102e 0x21ec1ff82f91412))) (q (q (w 0x2c342aa89f710e6 0x2ca441680f5140a 0x1ebc104860511be 0x108205ecb2d10de) (w 0xe84274887b145a 0x131426e80c700d2 0x2b4c55e8745099a 0x82430288df0c6e)) (q (w 0x8e44168879165a 0xac405b419d817a 0x3940bb8b8d0322 0x18ec0cc8c7501e2) (w 0x138c01b8abd128e 0x1b842a5890f0c42 0x20b40e58a09033a 0x2cb405e88790472))))) (q (q (q (q (w 0x82446f87af10de 0x1fdc03880070272 0xde1ff8b7c800f 0x95c254819b110d) (w 0x14c45cb40bd86e6 0x142417c857e81cb 0x12ec04c88d90a16 0x243c271818b0d02)) (q (w 0x6a40ae86e10aba 0x237c1a08c0710f2 0x7441aa882d1252 0x1ec43c4139965a) (w 0xa41698503115a 0x237c1338139108a 0xd5441681d1165a 0x4e609c800680f7))) (q (q (w 0x464328823d06cd 0x295c18d83c900e6 0x4e442282d304ba 0x5542fb807b0fb6) (w 0x2cb41aa81d1105a 0x1efa03dc00700e2 0x39417c84e90392 0x345c27f40e5812e)) (q (w 0x212a09cc9b91112 0x3104592405780ae 0x117a0aac24f063a 0x157a0ccc465060e) (w 0x12240eb419b8a02 0x6ec0d88164833b 0x6c6273850c82cb 0x237c10e8335027d)))) (q (q (q (w 0x4541e7806e827f 0xde418984bf110a 0x301c114406f898a 0x1ec42e882c836b) (w 0x22b411441b980e2 0x10e43d781b90052 0x20b4109800704ce 0x6e603885f700f6)) (q (w 0x6fc05183cb0165 0x1374063839f00d2 0x237c59681b9098a 0x2ac20dcc00700f6) (w 0x14d43b688d70492 0x100c0cc84b50abe 0x1b8426d83f30b66 0x136431b863b0c72))) (q (q (w 0x6f60e681c70aaa 0x1c5c11d877b068d 0x7dc1008215051a 0x18740e681bd14d2) (w 0x17dc2aa80ed00fa 0x141c2c541bd8612 0x12ac2eb834b0256 0x1c4c0cc823b0e76)) (q (w 0x80410a83f3051a 0x51453485b503ee 0x7162fb859500fa 0x157c29a80b511ad) (w 0x16cc2018199096a 0x18e437084db07e6 0x6f40e286370c76 0x136403e861d0612))))))) (q (q (q (q (q (q (w 0x6f62fb855501da 0x47409789390705 0x2c9c08a809f1576 0xb4c18981550a06) (w 0x13640de88450052 0x21bc3d7807b00e2 0x237c133837700fa 0x4760038a09165a)) (q (w 0x1b946008ad30339 0x1f4086829f0a56 0x2c920cec26706ee 0x5bc0b68cf1026a) (w 0x99c1bb807d0a52 0x67408e8878826b 0x4760038b2d0372 0xe4c063816507a1))) (q (q (w 0x29b467888df165a 0x131426e806f092a 0x1f40dc8377023a 0x1be003861d04ce) (w 0x17dc10989c10451 0x15cc057858a823b 0x1b6392878100da 0x1cbc10082470005)) (q (w 0x2c74348806d0e26 0x53425880ed09c2 0x24ac42283ff0806 0x99c1b58003961a) (w 0x20b42fb81cb10de 0x3d42aa87af023a 0x21bc3d7800282cb 0x3d42aa85f70396)))) (q (q (q (w 0x18bc50940038fb6 0x28c04289e10912 0x18740b489a71466 0x4541698b2d11be) (w 0x21ea042c0070626 0x5940018085141a 0x20b4133855501ea 0x10e403787db023a)) (q (w 0x1c038807b0f5e 0x19f40df89a68007 0x1b7c318850b00d2 0x132c52286a9121e) (w 0x2cb446f861d05f2 0xacc31d8b8c82cb 0x162c29d8381083e 0x72c3d780710322))) (q (q (w 0x155c202841e82db 0x2bc3ad816d0a9e 0x103452d8087015a 0x52c09080f1048e) (w 0x194513814305de 0x72c43787af0246 0x17dc5a783090b2a 0xccc0b2406580e2)) (q (w 0x46400240ad8676 0x1644d3814b09ce 0xbe430e828d0516 0x33d419a8164800b) (w 0x2f7411d80ad000a 0x21ec17c84cb0a4a 0x99c422830900ca 0x28242fb85950396))))) (q (q (q (q (w 0x20b4003800310f2 0x10e403787db023a 0x16038807b0f5e 0x45409f848902a5) (w 0x21410b815f00d6 0x14169831306d6 0x237c596800310f2 0x1f6c08e882d000e)) (q (w 0x1ec3d7843900de 0x28b443d400380e2 0x211442c85f10612 0x28c1e683cb05b6) (w 0xe7c03483a1037e 0x131446f8b2d018e 0x1bc3ed800309ba 0x15540774003800e))) (q (q (w 0x1ebc03d8071000b 0x196001887310de 0xc6c1e481ab0221 0x21141698373084a) (w 0x20b4059821317be 0x243c36f80d680d7 0x2e0c037c6a501a2 0x21659688df07ea)) (q (w 0xfcc19f806f09fd 0x165453485b503ee 0x180c037cb2d11be 0x99c1bb810d1612) (w 0x1a940688634815b 0xe0c46c8508815f 0x12ec04c80c30c02 0x278414282870d02)))) (q (q (q (w 0x2bc593833f0846 0x157448784e3033e 0x21405686370dc2 0x1ac1bb810d0726) (w 0x237c596806510f2 0x21cc038807b04ce 0x28d2032c0070006 0x211446c885d0726)) (q (w 0x124425d807714ea 0x1a40df89a702f6 0x31c262861309ba 0x1ec46f8b2d00ca) (w 0x196003800300e2 0x1f6c035c0f301b9 0x142c1d080da810b 0x243c318847f0c42))) (q (q (w 0xccc27f86a90a96 0x237c43787af0676 0x2b626582f91412 0x18c24981210691) (w 0x1bc071814d028e 0xbc4378309015a 0x8042658a09165a 0x16d41fb83f314d2)) (q (w 0x2b4a031c6030b2a 0x5f43708bc51642 0x16ac0838949121e 0x5a40228a3f15da) (w 0x18c422831306d6 0x29a42da81f707e6 0x237c1c985950c06 0x1f6c26582f9165a)))))) (q (q (q (q (q (w 0x218a031c085105a 0x80447e87930ac6 0x9fc3d78a690b6a 0x1884301859510f6) (w 0x35456986e1121e 0x18c43d8531035a 0x21e4504802f0396 0x2cb446f87db189e)) (q (w 0x194042882d000e 0x1c403d800310e6 0x28fc65b8aba80c7 0x12ec46c836b090a) (w 0x6fc2d5833715da 0x132c28580690d52 0x67c057839305f2 0x1b842ae890f09c6))) (q (q (w 0x21e4042882d11be 0x18dc03287db189e 0xc4398b2d00c6 0x1be003807100f6) (w 0x48c61e8d1504e9 0x27ac51588450592 0x165430187af06d6 0x9ec46b40ad8852)) (q (w 0x1f7442281d90246 0x127467a810f02be 0x10a406a80ad07c6 0x2bc037887b0a62) (w 0x18e4370890f09c6 0x282403186370c76 0x237c5968c4f10f2 0x1c43787af005e)))) (q (q (q (w 0x194042882d0fb6 0x1c403d800310e6 0x12fc1c983d080c7 0x124425d80bf0136) (w 0x1a40df89a702f6 0x131446f8b2d018e 0x20b403184dd0c26 0x1ec0038065010a)) (q (w 0x19f2001c00300e2 0x8dc0fb84e5125e 0xbdc263861d0576 0xc03e837b0012) (w 0x74c0c2400780e2 0x55c05140638012 0xefc1698afd0156 0x237c089406586e2))) (q (q (w 0x1fca034c06509ca 0x1a43f8807110ba 0x1be0018007098e 0x8a203dca9300e1) (w 0x17dc0bc807b0f4e 0x4b203dc0710412 0xbe43708187032e 0x18e408f850b0a12)) (q (w 0x131c46f8a690c6e 0x5443d182090bee 0x20a4042c2450042 0x1c421c800300f6) (w 0x2ae272806480f7 0x131c03440ad8226 0x1c037807b00d3 0xe6400140078006))))) (q (q (q (q (w 0xb62003c00700df 0x1a5c4468635002a 0x20cc42e805680f7 0x146428540578ffa) (w 0x237c26388ff137e 0x81c1328288815f 0x1dc446800b002a 0xf0c02183c107b2)) (q (w 0xdec00480af0017 0x1c200ac00305ee 0x332c35440b3932e 0x11e403185ab05f2) (w 0x41408584f309da 0x18c03d801480c7 0x2fc04c81d3137e 0x2c0427186810976))) (q (q (w 0x2cc31b815d0dc2 0xdec17b884f0556 0x217446f84c70012 0xc003805713f6) (w 0x2b43f9407b80e2 0x237c263885d00f6 0x2b6203dc0710006 0x134c36f804300c6)) (q (w 0xd3c0578015035a 0x25c17c852708e6 0x237c15584c7000e 0x13cc50a40158006) (w 0x1dc0c2827d046e 0x131c02183c107b2 0x18e17b800911be 0x56c52484e51189)))) (q (q (q (w 0xf8405784bb0146 0x108c03188ff137e 0x131c003810b0126 0xc46f82ab05ee) (w 0xc004800a80c7 0x53c11d81b68017 0x14243008423003a 0x23fc4df80a309ca)) (q (w 0x10a413f80630016 0x20e415580151076 0x2417b8829000a 0x1fc449287a3105e) (w 0x1c2ca805700f6 0xc26380710bee 0xe44137400b91be 0xc03480158006))) (q (q (w 0xaac0cf401d84ce 0x2af40a888390c6e 0x20cc03488290812 0x2c1338611003a) (w 0xc263800700e2 0x1e001839911be 0x1f5a005c4e315b1 0x7603580b110ba)) (q (w 0x28dc04381af0621 0x3d41ff83e50112 0x15e0e5855502c6 0x2e33e815d0015) (w 0x38c2928a271075 0x18fc15e81390342 0x237c30e800b0dbe 0x64404380d880c7))))))))) (q (q (q (q (q (q (q (q (w 0x188423f817701b6 0x5743708ad90a96 0x1ae184882f0f46 0x1b7c15e84cd01c9) (w 0x18c419808b00d6 0x1fc417b81cb098e 0x15c41c82ab07e6 0x80410a8829169e)) (q (w 0x17dc2ca85b514d2 0x743d1882f0faa 0xc46f8071000e 0x18e1c8882a80af) (w 0xc003801d00ae 0x7c4036405780e2 0x24ac1f2814d0806 0x15546278d0901ea))) (q (q (w 0x80405a406d8396 0x1874419802f00d6 0x1b441c82ab0016 0x20bc46f84c7169e) (w 0x18dc3f882f70396 0x20a402b80630c76 0x1c4001801d0faa 0xaac1e3402f800e)) (q (w 0x13a408c8ad9028e 0x6cc11e814106ba 0xcc1f0865109c6 0xb4c1df836f0226) (w 0x237c26385f7005e 0x1fc417b87d50396 0xc0388007003a 0x8e40588014803b)))) (q (q (q (w 0x20ca00ac00700e2 0xbe10489c3010a 0x155407a80ed0311 0xaac0ae8ad880af) (w 0x175411f80571072 0x20a4089865109c6 0x18e40e58b91005e 0x8644a386370c76)) (q (w 0x543d1882f0faa 0x237c00e82670412 0x1c2ca8003098e 0x1e03780710bee) (w 0x1a8426184a50afd 0x200c004884e802b 0x1c0078002803b 0x223405f8680800f))) (q (q (w 0xf0c02183d907ae 0x9ac001402f898e 0x139433e4003800e 0x44c00a8508800f) (w 0x5603280ab0142 0xbe426184e90a19 0x18e42e807080af 0x81c4cc8133127d)) (q (w 0x184c443807d02aa 0x12ba032c3730c16 0x2164032843304da 0xdcc28188f305e6) (w 0x211401482570c16 0xc3fb861300c6 0x16245cc8a2280c7 0x1a1433e84ab0ca2))))) (q (q (q (q (w 0x18ec41985550c3a 0x29a42fc83eb0c6e 0x3c2fb87050e1a 0x19617b800300e2) (w 0xde2a9863b006d 0x1c42fb860500c5 0x15942a781e080c7 0xc1407d864d0e26)) (q (w 0xcc441b83eb0d16 0x6d40458bf30652 0x1c1443787af00c6 0x18e00180710426) (w 0x18e03182c700e1 0x21bc3d780350fb5 0x84c03180ff00d7 0x2b42031c00300e2))) (q (q (w 0x5d43dc883311fa 0x31a4314823b0ba2 0x195c5af8487070a 0xc2417382c5094e) (w 0x1e8c11986bf074e 0x3c2fb8705105e 0x18c0018071105a 0xb940128c7080db)) (q (w 0x251c61182730856 0x8241228aef138a 0x17dc000806d0fe2 0x18c001882d001e) (w 0x2b5a036c14500e2 0x155407c876d004a 0x2c7c02d81310a9e 0x2fa441d40258e0a)))) (q (q (q (w 0x1444b80971072 0x251c31d80250872 0x82455e8b71031a 0x241b887f10722) (w 0x20bc3d1806d1052 0x20b400785f70b2a 0x9603880630006 0x194048863b01ed)) (q (w 0x17dc4178a6907d6 0x16e038882d001e 0x72c2aa80f50e51 0xc2408d874280cb) (w 0xe440c686bf1302 0x1e8c100821500ca 0x72c3d68595105e 0x3c38280250faa))) (q (q (w 0x40388063105a 0xc2404640658006 0x5ac1c8818d074e 0x29a41f5805b0c76) (w 0x20bc3d1826700ca 0x1f540e587ad0b2a 0x3c2fb8705004a 0x1c40318003105a)) (q (w 0x8241b481a280cb 0x1e8c00080650fe2 0xc416800f105e 0x18c01287d500e2) (w 0x38c18f80b880cb 0x27b40a6879707c2 0x28cc02c8075049e 0x7dc148828b05ea)))))) (q (q (q (q (q (w 0x1c34419805b0c3a 0x166416836f05ee 0x1cd406780d3028d 0x193438d81710d26) (w 0x194c14b405b8b2a 0x22c44b805b00db 0x63435f8059000a 0x20bc3d1836f0722)) (q (w 0x1c140e587ad0b2a 0x1c4001882d001e 0x63458d80e080b3 0x27c41c8814b0196) (w 0x193407c873b00ce 0x2e4431d81f1128e 0x864104818316e2 0x19441480590fe2))) (q (q (w 0x943ea81cb0f5a 0x17dc41787a30e0a 0x18c001882d001e 0x18a4046402580e2) (w 0x83c07688d680b3 0xc038855515c2 0x1db40ba85dc80b7 0x1a4c16284c9019e)) (q (w 0x1c4326871b02e2 0x22c03680030d7e 0x92c1674063912e 0x1961d386571302) (w 0x4d40e181730329 0x211400083a710f6 0x21cc30e807d0076 0x1c40718cf113f2)))) (q (q (q (w 0xc3d7886f0aaa 0x19621880648077 0x1254600808f03ad 0x29c29481350862) (w 0xa2036c37900fa 0xa6425582e7022e 0x107c1f984030332 0x17dc570803716de)) (q (w 0x1443985550b2a 0x1afc038886f0f5e 0x182c25f406f8006 0x1b443d8001108a) (w 0xec30e807d00de 0x1ebc002887304ce 0xee001807110de 0x31d4422890910f5))) (q (q (w 0x16c1738567097a 0x1c5414c802b0e66 0x3b407e8b711282 0xae43028ae1006e) (w 0x282435f803b16b2 0x144398555004a 0x1c4382886f0f5e 0x2002002c7db0006)) (q (w 0x3d40e585550e0a 0x1401dc267006f 0x60c3fb405b8006 0x1c14038800500b6) (w 0x92002c00310de 0xda002c0050732 0x1645af405b8022 0x16618483a705ce))))) (q (q (q (q (w 0x16442288970051 0x1ebc437859502d6 0x1c400187050116 0x15941628ac280b3) (w 0x195c18482e716be 0x12fc0ac803880db 0x1b442283b10c16 0x674439808b00b2)) (q (w 0x21bc3ed8a09004e 0x1459a870500e2 0xc012826700be 0x244a01cc0250732) (w 0x21ec4a384cb0a4e 0x16600180710002 0xac2a5822d0dc1 0x21cc32986370c76))) (q (q (w 0x159c44b86eb14d2 0x2824013887b0d7e 0x2114189836d17de 0x21bc001870500b2) (w 0x1c4012810d0f5e 0xe4c57f885880b3 0x2e0c29384fd0966 0x1c14000887b0996)) (q (w 0x314202fc10d0006 0x2dc468780a30382 0xd7c08c813304be 0xe841d583a906c2) (w 0x21ec35f8567055e 0xdb43058bef1412 0x16402f88450626 0xae43fb810d0c0a)))) (q (q (q (w 0x1c443c87af0fb6 0xe401280050006 0x1c6201cc0250732 0x1cd420f864d0802) (w 0x31a408d829b0992 0xe9c4c082e70d26 0xc50486bf0612 0x1c42ca87af10de)) (q (w 0x1c140e587ad0002 0x1b450440598006 0x16404188730116 0x1c14038800110f6) (w 0x21e401c81cb004a 0x166001886f000a 0x28cc4eb81bb1291 0x1214083833d0fba))) (q (q (w 0xfcc4ae405f86d6 0x17c19f84fd03ee 0x85c18986b50a4a 0x3541cd405f86d6) (w 0x1944255867b0c6e 0x159c5c0858f0906 0x10e430e805f10f6 0x1afc3d788790396)) (q (w 0x1c438285f70b2a 0x18c439405f8006 0x165458f87ad00be 0x72c001870500e2) (w 0x17e1b587af10de 0x26c67a8caf0101 0x273c1e9803f17da 0x12fc620890f134e))))))) (q (q (q (q (q (q (w 0x182c230825708ea 0xe4c504802700be 0xc4c242821706d6 0xc43c8059108a) (w 0xe40a28025000a 0x21ca01fc0250732 0x37c43d81a30106 0x21bc0e587050002)) (q (w 0x16600180710f5e 0x82c4f8823f17b5 0x251c31d864d01f2 0x17e3028b71157a) (w 0xbbc2ab80f91281 0x10e4041887b008e 0x18145c887af10f2 0x1c140e580710f5a))) (q (q (w 0x2b9437840638006 0x64c1718b6b0742 0x18c43980b70116 0x2114189805f0c16) (w 0x1745b887ad00b2 0xae43fb86051722 0x9443c886f0f5e 0xc002870500e2)) (q (w 0xe6401f80390396 0x961358005804a 0x17dc11d82510dd5 0x62c53a828f0ca2) (w 0x1f430e83730ace 0x211401481d1093e 0x1c14038800510e6 0xe6002826b0006)))) (q (q (q (w 0x1413583551059 0x2e9c0208bc4807f 0x16600283548083 0x1f6c00281a904b9) (w 0x33202ec03f004a 0xc3828301000a 0x18e00281a880bf 0x2114031805f10b1)) (q (w 0xfe01f80250f5e 0x10cc375865117d9 0x95c05e85030ace 0x21643fb80290d7e) (w 0x143058063075e 0xd04001870500e2 0x17401f8059105a 0x24a401c405f804a))) (q (q (w 0x1fdc0148373112e 0x20b402f8063075e 0xfc1a0802500b2 0x1740018071000a) (w 0x2bc40d4885a804b 0x20bc1f483e70006 0x94002886f00c2 0x1fc2002c5af0007)) (q (w 0xc5538375069a 0x10cc2678aa0804b 0x5c2f288bf0d52 0x73c02a84dd009a) (w 0xfb200bc003098a 0xc6418b8433133e 0x5c10185e50d4e 0x13140e7805509ba))))) (q (q (q (q (w 0x4341fd40178006 0x8ec5d640298006 0x18241f9820b088a 0x20cc46481f700ce) (w 0x73c17e8aa7072e 0x9400180550faa 0xe62088002804b 0xa01fc22b0005)) (q (w 0x1864001404d8c86 0x1662d1800280ab 0xa02ec5cb0005 0x105c001405f8b92) (w 0x18e30b800280c3 0x2472033c2230005 0x145a5406d800a 0x1c6505800280df))) (q (q (w 0xa03ac6950005 0x144b840778f52 0x2063de800280f7 0xa041c6750005) (w 0x327c0014085878a 0x2264578002810f 0xa045c9a30005 0x304001408d9352)) (q (w 0x2461548002811f 0xa049c2b50005 0x1914001409996a6 0x29e16580028143) (w 0xa055cb630005 0x1f2c00140ad94de 0x2ce2e18002815f 0x101a05ac6b30005)))) (q (q (q (w 0x73c0014005800a 0x2e65fd8002816f 0xa05ec0c50005 0x42400140bf8e22) (w 0x13e02780028183 0xa062c48d0005 0x218400140c781ce 0x33624b80028197)) (q (w 0xa067c2eb0005 0x14400140c98192 0x346530800280a3 0xa069c1dd0005) (w 0x2a400140d58506 0x35e15180028153 0xa06cc22f0005 0x63c00140db844e))) (q (q (w 0x37e0f1800281bb 0xa070c5390005 0x8c00140138026 0x39663e80028047) (w 0xa073c2d10005 0x6400140ef846a 0x3c609380028033 0xa01ec03d0005)) (q (w 0x7ac00140f3983a 0xe080800281ef 0x92029c0530109 0x20a4000883b0c3e) (w 0x1fcc5da884a804b 0x34406b8025065a 0x3c3ed402583a2 0x3640fb8025010b)))))) (q (q (q (q (q (w 0x14442240258172 0xfc007882c81af 0x20a206cc1f717be 0xfc0fb80d91832) (w 0x202042c0b9010a 0xb340f480d9967a 0x22fc5ef883a81f3 0x7dc06480b701f2)) (q (w 0xab43f940f98002 0x9407c88290fae 0x362012c0850172 0x32405b861f1426) (w 0xe6443d408580ce 0x2112042c001010a 0x2e401280850732 0x21659680f6804b))) (q (q (w 0x2e2012c025011a 0x32401e84cf0156 0x94007882d011b 0xc00c808e8157) (w 0x37c03f4019921e 0x94055800f0192 0x2bc16680ac804b 0x9406e80228157)) (q (w 0x2b624f80f68047 0x74406880af905a 0x1fca05cc00f06aa 0x6841bf40d18766) (w 0x17cc05a80bd018a 0x2e401280390a56 0x14c00780ae816b 0xb2029c0250a4e)))) (q (q (q (w 0x14c0868a13062e 0x187c26588bf0116 0x32401280b70a4e 0x9406e80ac805b) (w 0x76c03f802d03b6 0x3da016c02d001e 0x9401480b9004e 0x2d2014c00f005a)) (q (w 0x392016c02501ba 0xb404240538216 0xa401280170052 0xc7c0298476802f) (w 0x13342ad8bb101a6 0xa630580c9004a 0x2dc2938041117d 0x2b4c0554025804a))) (q (q (w 0x3240128433001e 0x5c01480230172 0xc0404023805a 0xa430580c90046) (w 0x5e00b808d002e 0x8e4148aff1055 0x3c012caf510f1 0x2dc0414029802e)) (q (w 0x21cc5628148805b 0x1ebc43d8065000a 0x211c2aa80ed163e 0xe4c1aa8b5910b2) (w 0xb400b88790e0a 0x2114000800f0052 0x4a403a4001801e 0x131405b8b2d012a))))) (q (q (q (q (w 0x600080850192 0x20e2002c5410abd 0x202007c88b006a 0x21e42aa84df07e6) (w 0xe64064803d097a 0x60008029002e 0x2d7200bcb930fad 0xa634e86a500b2)) (q (w 0x20a43f8801f1055 0x1a5c014402d8002 0x1f5400887f08053 0x4414882f0f46) (w 0x240400380a2807b 0x20e44e88864800f 0x1e455b81f48083 0x1ad409b883f0a52))) (q (q (w 0x3a40bf405386e2 0x10c0d8800680cb 0x120408b40798882 0x1bac329802b151e) (w 0x438285670d7e 0x2cc0ae80288057 0x324386804d0556 0xe601c80630053)) (q (w 0x1f943ea81250fb1 0x16c414407f8fae 0xf1c585842d006a 0xe44000884700fe) (w 0x19202dc03904d6 0x155459785ff1722 0x1240a3800f006e 0x40e583c70e0a)))) (q (q (q (w 0x1ad400d83410872 0x6e01c850300b6 0xde41d8c071175 0x964024c7c1001d) (w 0x301c3ea405b878e 0x6c01b805b0fca 0x18c03c401b8072 0xbe426380c9009a)) (q (w 0x16e06388ba806f 0x1961e38a271051 0x1945188d13109d 0x14fc286869700b6) (w 0x27c2978a850abe 0x110401b854b0086 0x32402680f100c6 0x6c01c83c7098e))) (q (q (w 0x14bc542405b8002 0xdc29f855f013e 0x16c01980f100c6 0xe400d84c70192) (w 0x5c3ea40378002 0x6c01b80b10fca 0x1fd200bc3990072 0x1ee200dc82b055a)) (q (w 0xdec03e82f702c2 0x4031804d0e1a 0x301c0208802806f 0x9ac1c88037005a) (w 0x66c284405b8e0a 0x54402180070142 0x1bc03680f10882 0x1e26388290fe2)))))))) (q (q (q (q (q (w 0x9ac4278a7b1005 0x16c01b8007180e 0x19f2003c0170072 0x2bf41ef835d05ba) (w 0xac0d28053026e 0x15541c889ed1056 0x1bc036870d0882 0x10e441787a31072)) (q (w 0x10201bc03906e2 0x9ac60388030722 0x1a401c8009006e 0x400b80070012) (w 0x7dc07040078732 0xa42788022802f 0x1c02a839101e2 0x20e40ed87050996))) (q (q (w 0x327400b80868047 0x15407783910052 0x5c00787e4802f 0xb2007c0230096) (w 0xd200bc7050722 0x9ac1c88031108e 0x3c00b804b002e 0xaac1858012801f)) (q (w 0x1bc02a870d05ee 0xdec00080c9000e 0xc2a011c839002e 0x3c417b8685091e) (w 0x1c02a870d009a 0xd61bd802d8002 0x1fd4044852715fd 0x23e40fb8b6501a2)))) (q (q (q (w 0x3c41c88cb1193a 0x1c382826b009a 0x8e0078023006a 0x200c382801f08a5) (w 0x3c01a8023109e 0x1ad409e400f8002 0x19f40ae80030ca2 0x1c3407882f70052)) (q (w 0x20cc064805500de 0x20cc2fe8001000e 0x7e0008705000e 0x30c459835912c1) (w 0xa434280030976 0x3c417b80ef0556 0x1c02a870d009a 0x7c011c36f0192))) (q (q (w 0xaac0ae800c803f 0x324037870d01e2 0x7c014c7f1001b 0x2d3400d4037801e) (w 0x9ac1c880310037 0x7e007801f006e 0x9ac1c88205116d 0xc600480070ffa)) (q (w 0x9ac1c889d110cd 0xdc401888970276 0x4003809717d2 0x3c00f80090052) (w 0x7c02487e4803f 0x258c020826a8053 0xdc400e88971176 0xd0400f88a10052))))) (w 0x3e0008007001e 0x281425580130fe1 0x7600388331452 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102),(1,75566940519413967230640311),(2,121510263677132),(3,1646785),(4,106115154387097),(5,5192881236358927097477432960073780),(6,959372835582017577),(7,106114952716372),(8,255041340201673087950111580166),(9,1153051260939149481),(10,5192774760820757443081719358931047),(11,7121262966551390183476),(12,5071211538747023813127593761628204),(13,6862999535715413762073),(14,633896633858725894628921737241),(16,60480052191273),(17,959372835784302645),(18,14228652212),(19,141301539930157),(21,314464578482454040676032536582),(22,106115221602473),(23,323988029855240220401350353827120154820734),(25,9445858987704877244542),(26,106115087278233),(29,92917256069145),(30,55012766377020468874346541),(31,12148088997),(34,9224389968582155886773),(35,69825163091993),(38,237),(39,959377232891158631),(40,14295760951),(42,1908905),(43,1153041915560050814),(44,1925347),(46,129757942939812),(47,129757540286628),(48,14295867589),(49,1908937),(50,7822239241346916712473),(51,12148056227),(53,105563317854261),(55,15906275380),(56,15168282825),(57,1153052359041409150),(58,2097372),(59,64986847182773571506446439),(61,1941696),(65,15168086185),(71,15772188836),(72,117111478624300),(73,13154721836),(75,13423403111),(76,129755526758563),(78,1076488965479981159),(82,9445858994851031670910),(83,140751448383532),(84,124259109699656),(88,100615515521048),(93,611597996746990192823219945619),(95,129757540425929),(96,100617461899397),(100,251),(101,99517144965267),(102,15772065961),(103,815244451555352679),(106,1802293),(107,14295761078),(109,11342749740),(112,15771967652),(115,15973834922),(118,6174711827),(120,1802433),(121,15234908292),(129,7859114700806605160595),(137,9445858996500970266750),(139,69825163092048),(149,84023517550922875531362322),(157,7859204788742070648872),(174,140753327841493),(179,1787965339506909190),(191,1427389267286275631820864407653611059051380740),(207,9445804952208547610824),(210,14362001460),(211,1153043563149246575),(212,1531948),(232,1941548),(240,118479453260740757960753158),(269,837765199679471661),(288,3800452665382795550758),(309,1581100),(339,609124836751513563539394707559),(341,137453249339585),(361,16577388670),(380,16577650814),(426,1482796),(434,13221142548),(478,50583239565337),(479,106115691372670),(504,6715371477258046160941),(591,2105397),(605,114912656949392),(611,17248559230),(625,16040943742),(644,1153052361390276734),(645,9445859000902036734078),(655,9076770979995400216723),(696,824258248618221716),(806,1783483732595408962),(905,14499438098204019703812),(962,1053962173263708200),(972,109962437927015),(1006,105563989098628),(1099,6789226047682825085001),(1136,3691421716),(1148,29140413947945),(1159,128657693253824),(1165,572013781484757033),(1172,11879653420),(1173,5704810516),(1194,140754267250885),(1252,463904850171019305),(1282,46734143463449),(1284,1482810),(1313,74355690229874573739974759),(1326,6107619398),(1341,30240126902313),(1343,860244157367992361),(1378,382846103521140741),(1388,1053962173263806516),(1402,12886376533),(1414,5839167513),(1430,2105470),(1446,3959857177),(1458,6715371477258046119973),(1480,22542136057861),(1481,5704704053),(1493,653663775507530689626870317060),(1509,38690312196115996345032777),(1521,3691421721),(1524,968391031162069145),(1539,696373),(1590,1153051261677510782),(1594,463903200232415267),(1624,102266795630643),(1645,1053963823134998552),(1656,864790645130338453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481345 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x17a00bc035002d 0x1a9c00282a712aa 0x7842b085230d46 0x20ec38981370d6a) (w 0x1fc444b8c75158a 0x1f5400b800906e2 0x20ac35f80ed003a 0x1c3407883910aaa)) (q (w 0x20bc3d1883300de 0x32426c8007012e 0x9ac60380010e0a 0x131c00a4005801e) (w 0x261df83710012 0x10a42b081a70bb1 0x4122812b0482 0x1c4c39d800114fe))) (q (q (w 0x19402b883a801f 0x123c271800b15b2 0xb4009867d07aa 0x131c026805505ee) (w 0x20e2005c0f1000a 0x2c01e87f1001a 0x1f92005c26b0faa 0x565f18cdb1726)) (q (w 0x543eb8b4d1085 0x15417b867d09c6 0x131c026839101e2 0x2d945f187d0802b) (w 0x32c400a8329040a 0x1413583910016 0x4c50287f08017 0x2b642ae848f1072)))) (q (q (q (w 0x3c402680071066 0x4c247855e802b 0x6c078804d0046 0xcc271853f002a) (w 0xe4400580b10226 0x131c13580c901e2 0x3b4007400b800a 0x3441c8c75158a)) (q (w 0x20a441587f10612 0x9ac41787a31066 0x2c01a8799028a 0x142638391000e) (w 0x3600080f10a96 0xba007ca7b0ff9 0xbe428f850b07aa 0x1c945d58429100a))) (q (q (w 0x23c38983f309e2 0x1e1407180eb09c6 0x7fc63682ab11c2 0x1fe440181f70422) (w 0x2e4c47c83290f36 0x5141358097001e 0x32407880070f32 0x131c02683911962)) (q (w 0x3465883f10002 0xd4002826b0722 0x1400580090016 0x35c002c3990002) (w 0x12ec04d809c800f 0x24403080e10cfa 0x29c04980db1252 0x26000805503a2))))) (q (q (q (q (w 0x2e002806b1059 0x3603a802706a9 0x3e00280cd121e 0x16443d84cb0089) (w 0x3242a5890f008e 0x9c03a4013800a 0x2c1aa80070026 0x1f6a009c0050fb6)) (q (w 0x1400988790076 0x2e1aa800a802b 0x2e44076817f028d 0x281407a8555161a) (w 0x17fc00580110396 0x1f6c38280150fee 0x4c3d7886f10f2 0x2162005c0050002))) (q (q (w 0xd540d4882d169a 0x62009c0050fb6 0x1c03a815d05a6 0x5600281d10192) (w 0x1cc07381e70435 0xc27180a5011e 0x57406b890f05a6 0x324596804d00ea)) (q (w 0x4c0058003800a 0x5e00280250017 0x5c01f836500b9 0x21e402680f500aa) (w 0x5e00287db0016 0x18c02e833900ed 0x21cc416887b07e6 0xef4586892b108a)))) (q (q (q (w 0x5c3fb8011140a 0x21bc07a8555009a 0x21e400987db0f5e 0x2e00280010016) (w 0x21ca008cb2d00e9 0x2c00087f7009e 0x2400a4013800a 0x1441687f7093e)) (q (w 0x4ec3288bca8013 0x157404b819f0e0a 0x17f4001807b000e 0x35424f804f00aa) (w 0x2441687f70026 0x26002800b0002 0x12b408b80030029 0x59c2148a5d0c9a))) (q (q (w 0x2fc04b8be910f6 0x243c02c86210152 0x127c03d80070a96 0x21bc3d7882d01aa) (w 0x2c00280010012 0x1e002800d0007 0x602004c00500a1 0x290c09781030176)) (q (w 0x15c41c980670fba 0x21141b683130182 0x3c003855b0012 0x40058003021a) (w 0x1443c4003800a 0x1457a80078006 0x3600288728013 0x2112007c36d0015)))))) (q (q (q (q (w 0x143fb4013800a 0x5e0028858802b 0x21ea00cc2450001 0x143d7401b800a) (w 0x7e002886e803b 0x1a011c555000d 0x272400040259256 0xa600287dc804f)) (q (w 0xb6000800500ed 0x2017c2410001 0x2a018c00b1486 0x246c00040338182) (w 0xde44b8000806b 0x201cc0cb0015 0x33c201dc00b019e 0x2002c00b000a))) (q (q (w 0x15c400540018042 0xe001855e8017 0x262003c02b000d 0x3cc041402187e6) (w 0xae00480390076 0x1401280670041 0x2822002c00901c6 0xac00a8009006a)) (q (w 0xc038800c8043 0x158429f81a5005e 0x142c284869705f2 0x5c18480270742) (w 0x8459680110726 0xc9c00080190ca2 0xac00a80c90012 0xb4c01b80068003)))) (q (w 0x2824014801b0062 0xcc0058067005a 0x140008013001e 0xac004801f003a) (w 0x23009a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h32 h44 h48 h56 h58 h59 h60 h94 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481345 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3989,(R u1 Z6 1),(R u1 Z6 1)⟩,Z871,Z1731,Z2657⟩,⟨⟨Z189,(R Z4078 u32 32),Z189,Z189⟩,Z1005,(R u37 Z1906 37),(R u120 Z2909 120)⟩,⟨Z464,(R u57 Z1239 57),(R Z2169 u122 122),Z3262⟩,⟨(R (R Z649 u69 69) u78 78),Z1461,(R Z2432 u112 112),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1760,Z2700⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121)⟩,⟨Z500,(R u121 Z1279 121),Z2221,Z3328⟩,⟨(R u7 Z719 7),Z1553,(R u121 Z2516 121),Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4033,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1831,(R u126 Z2784 126)⟩,⟨⟨(R u71 Z368 71),Z4139,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨Z541,Z1341,(R u101 Z2307 101),Z3443⟩,⟨Z754,Z1588,Z2583,Z3921⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z964,Z1868,(R u120 Z2834 120)⟩,⟨Z436,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z588,Z1390,Z2382,Z3644⟩,⟨(R u1 Z823 1),Z1657,Z2633,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,Z1737,(R u60 Z2667 60)⟩,⟨⟨(R u14 Z264 14),Z4083,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1017,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨Z480,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u126 Z3294 126)⟩,⟨(R u14 Z667 14),(R (R Z1472 u30 30) u157 157),(R (R u48 (R Z2456 u44 44) 48) u176 176),Z3820⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1773,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z338 7),Z4113,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1074 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z514,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2258,Z3359⟩,⟨(R u7 Z725 7),Z1568,(R u121 Z2529 121),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R (R Z1844 u44 44) u164 164),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,(R u7 Z1148 7),Z2086,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2325,Z3505⟩,⟨(R u48 Z765 48),Z1592,(R Z2592 u122 122),Z3927⟩⟩,⟨⟨⟨Z162,Z4059,Z162,Z162⟩,Z973,(R u37 (R Z1888 u5 5) 37),Z2843⟩,⟨Z444,Z1213,Z2144,Z3231⟩,⟨Z595,Z1421,(R u48 Z2389 48),Z3661⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),Z2641,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1752,(R u120 Z2679 120)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4088,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1022,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨(R Z487 u78 78),(R u57 Z1254 57),Z2201,Z3318⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u126 (R u94 Z1530 94) 126),(R (R u48 (R Z2461 u44 44) 48) u176 176),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4021,(R u65 Z62 65),(R u65 Z62 65)⟩,Z909,Z1799,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z342 7),Z4120,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1092,(R u48 Z2029 48),(R u121 Z3039 121)⟩,⟨Z523,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2274 u112 112) u124 124),Z3385⟩,⟨(R u71 Z739 71),(R Z1574 u32 32),Z2547,(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,Z1849,Z2806⟩,⟨(R u1 Z398 1),(R u71 Z1163 71),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z575,Z1369,(R u14 Z2336 14),Z3550⟩,⟨Z790,Z1600,Z2613,Z3940⟩⟩,⟨⟨⟨Z181,(R Z4066 u32 32),Z181,Z181⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2889 120)⟩,⟨(R u14 Z451 14),(R u120 Z1221 120),Z2154,(R (R Z3236 u59 59) u191 191)⟩,⟨Z599,Z1426,Z2401,Z3670⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),Z2645,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1756,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z320 71),Z4101,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,Z1957,(R u121 Z2937 121)⟩,⟨Z493,(R u121 Z1271 121),Z2217,Z3323⟩,⟨(R u7 Z710 7),(R u126 (R u94 Z1539 94) 126),(R u57 Z2497 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4025,(R u65 Z66 65),(R u65 Z66 65)⟩,Z915,Z1818,Z2760⟩,⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 Z1104 94),(R u120 Z2056 120),Z3105⟩,⟨Z531,(R u94 Z1325 94),(R u37 Z2287 37),Z3413⟩,⟨(R u71 Z746 71),Z1583,(R (R Z2565 u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨Z141,(R Z4050 u32 32),Z141,Z141⟩,Z954,Z1857,Z2824⟩,⟨(R u65 Z418 65),(R u71 Z1171 71),Z2117,(R u126 (R u94 Z3194 94) 126)⟩,⟨Z581,Z1385,(R u14 Z2347 14),Z3613⟩,⟨Z811,(R u94 Z1635 94),(R (R Z2619 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨Z185,(R Z4070 u32 32),Z185,Z185⟩,Z997,(R u101 Z1899 101),(R u120 Z2903 120)⟩,⟨Z456,(R u120 Z1227 120),(R Z2164 u122 122),Z3258⟩,⟨(R Z625 u5 5),Z1434,Z2424,Z3701⟩,⟨Z865,Z1726,Z2650,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,Z873,Z1732,(R u60 Z2661 60)⟩,⟨⟨Z190,Z4079,Z190,Z190⟩,Z1008,(R u37 Z1907 37),(R u120 Z2910 120)⟩,⟨Z469,(R u57 Z1242 57),Z2170,Z3264⟩,⟨(R (R Z650 u69 69) u78 78),(R (R Z1469 u30 30) u157 157),(R Z2433 u112 112),Z3753⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1761,(R u37 Z2703 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4106,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1070 u69 69),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121)⟩,⟨Z503,(R u121 Z1280 121),Z2222,Z3351⟩,⟨(R u7 Z720 7),Z1564,(R u121 Z2519 121),Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,Z924,(R (R Z1839 u44 44) u164 164),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨Z545,Z1353,(R u101 Z2310 101),Z3445⟩,⟨Z758,Z1589,(R Z2588 u122 122),Z3922⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z966,Z1869,(R u120 Z2837 120)⟩,⟨Z440,Z1183,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3211⟩,⟨Z590,Z1391,(R u48 Z2383 48),Z3645⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1666 1) 37),Z2636,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,Z1749,(R u120 Z2674 120)⟩,⟨⟨(R u14 Z267 14),Z4085,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1018,(R Z1931 u166 166),(R u57 Z2925 57)⟩,⟨Z481,(R u57 Z1250 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R Z1473 u157 157),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4018,(R u1 Z44 1),(R u1 Z44 1)⟩,Z905,Z1787,(R Z2722 u181 181)⟩,⟨⟨(R u7 Z339 7),Z4114,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),Z2011,(R u121 Z3036 121)⟩,⟨Z515,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2264,Z3373⟩,⟨(R Z728 u143 143),Z1569,(R u121 Z2532 121),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,Z1845,(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨(R u1 Z389 1),Z4157,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1149 7),(R u121 Z2093 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,Z3519⟩,⟨(R u48 (R u14 Z771 14) 48),Z1594,(R Z2593 u122 122),Z3928⟩⟩,⟨⟨⟨Z163,Z4060,Z163,Z163⟩,Z982,(R u101 Z1889 101),Z2847⟩,⟨(R u14 Z446 14),(R u120 Z1215 120),Z2148,(R (R Z3232 u59 59) u191 191)⟩,⟨Z596,Z1422,(R u48 Z2392 48),Z3663⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1692 65) 101),Z2642,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1753,(R u120 Z2680 120)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4091,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1023,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z489 u78 78),(R u121 Z1265 121),Z2203,Z3319⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u126 (R u94 Z1533 94) 126),Z2488,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,Z910,Z1813,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1100 u30 30) u150 150),(R Z2034 u56 56),(R u121 Z3040 121)⟩,⟨Z525,(R u94 Z1315 94),(R (R Z2275 u112 112) u124 124),Z3386⟩,⟨(R u71 Z740 71),(R Z1577 u32 32),Z2560,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,Z1852,Z2817⟩,⟨(R u1 Z402 1),(R u71 Z1165 71),(R u121 Z2106 121),(R u121 Z3149 121)⟩,⟨Z576,Z1378,(R u48 Z2340 48),Z3608⟩,⟨Z801,Z1603,(R (R Z2615 u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨Z182,(R Z4067 u32 32),Z182,Z182⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2892 120)⟩,⟨(R u14 Z452 14),(R u120 Z1223 120),Z2156,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u14 Z602 14),Z1428,Z2408,Z3689⟩,⟨(R u65 Z854 65),Z1712,Z2646,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1757,Z2689⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1032,(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121)⟩,⟨Z496,(R u121 Z1274 121),Z2218,Z3324⟩,⟨(R u7 Z713 7),(R u126 (R u94 Z1541 94) 126),(R u57 Z2499 57),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1819,Z2772⟩,⟨⟨(R u71 Z365 71),Z4132,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R Z2059 u112 112),(R u57 Z3116 57)⟩,⟨Z535,(R u94 Z1326 94),(R u37 Z2291 37),Z3424⟩,⟨(R u71 Z748 71),Z1584,(R (R Z2567 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,Z956,Z1859,(R Z2829 u56 56)⟩,⟨(R u65 Z421 65),(R u71 Z1172 71),Z2126,(R u126 (R u94 Z3199 94) 126)⟩,⟨Z585,Z1386,(R u126 Z2361 126),Z3632⟩,⟨(R u1 Z814 1),(R u94 Z1643 94),(R (R Z2620 u59 59) u179 179),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z186,(R Z4071 u32 32),Z186,Z186⟩,Z999,(R u101 Z1901 101),(R u120 Z2906 120)⟩,⟨(R u14 Z457 14),(R u120 Z1228 120),(R Z2166 u122 122),Z3259⟩,⟨Z638,Z1437,Z2427,Z3703⟩,⟨Z866,Z1727,Z2651,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z875,Z1734,(R u60 Z2662 60)⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,Z1009,(R u37 Z1910 37),(R u120 Z2911 120)⟩,⟨Z470,(R u57 Z1244 57),Z2185,(R u60 (R u48 Z3270 48) 60)⟩,⟨(R u14 Z653 14),(R (R Z1470 u30 30) u157 157),(R u48 Z2444 48),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z1763,(R u37 Z2710 37)⟩,⟨⟨Z334,Z4108,Z334,Z334⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121)⟩,⟨Z509,Z1282,Z2251,Z3352⟩,⟨(R u7 Z722 7),Z1565,(R u121 Z2523 121),Z3904⟩⟩,⟨⟨⟨Z87,(R Z4035 u32 32),Z87,Z87⟩,Z926,(R (R Z1842 u44 44) u164 164),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z546,Z1358,(R u101 Z2313 101),Z3488⟩,⟨(R u14 Z759 14),Z1590,(R Z2589 u122 122),Z3923⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,Z969,Z1870,(R u120 Z2839 120)⟩,⟨(R u14 Z441 14),Z1194,(R (R Z2142 u58 58) u170 170),Z3225⟩,⟨Z593,Z1392,(R u48 Z2385 48),Z3647⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),Z2637,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,Z1750,Z2676⟩,⟨⟨(R Z270 u5 5),Z4086,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1020,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨Z482,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R (R u14 Z674 14) u142 142),(R u94 Z1475 94),(R (R u48 (R Z2458 u44 44) 48) u176 176),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4019 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,Z1788,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,(R u48 Z2022 48),(R u121 Z3037 121)⟩,⟨Z519,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2270 u112 112) u124 124),Z3382⟩,⟨(R u71 Z733 71),Z1571,Z2537,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,Z1846,(R u126 Z2796 126)⟩,⟨⟨(R u1 Z392 1),Z4161,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1151 u151 151),(R u121 Z2096 121),(R u121 Z3142 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u48 Z2330 48),Z3524⟩,⟨(R u48 (R u14 Z773 14) 48),Z1597,Z2594,Z3930⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,Z983,(R u101 Z1890 101),Z2858⟩,⟨(R u14 Z447 14),(R u120 Z1217 120),Z2150,(R (R Z3233 u59 59) u191 191)⟩,⟨Z597,Z1423,Z2394,Z3665⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),Z2643,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1754,Z2683⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4092,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1025,(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨(R Z491 u78 78),(R u121 Z1268 121),Z2207,Z3321⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u126 (R u94 Z1535 94) 126),(R u57 Z2490 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,Z911,Z1814,Z2748⟩,⟨⟨(R u7 Z344 7),Z4123,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1101 u30 30) u150 150),(R u120 Z2049 120),(R u121 Z3041 121)⟩,⟨Z526,(R u94 Z1319 94),Z2276,Z3388⟩,⟨(R u71 Z742 71),(R Z1578 u32 32),(R (R Z2562 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,Z1853,Z2819⟩,⟨(R Z410 u137 137),(R u71 Z1167 71),(R u121 Z2109 121),(R u126 (R u94 Z3188 94) 126)⟩,⟨Z577,Z1379,(R u48 (R u14 Z2342 14) 48),Z3609⟩,⟨(R (R Z806 u78 78) u112 112),(R u94 Z1633 94),(R (R Z2616 u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨Z183,(R Z4068 u32 32),Z183,Z183⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2896 120)⟩,⟨(R u14 Z453 14),Z1225,Z2158,Z3253⟩,⟨(R u14 Z605 14),Z1431,Z2420,Z3696⟩,⟨Z859,Z1723,Z2647,Z3983⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z892,Z1758,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121)⟩,⟨Z497,(R u121 Z1276 121),Z2219,Z3325⟩,⟨(R u7 Z714 7),(R u126 (R u94 Z1544 94) 126),(R u57 Z2503 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,Z1822,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z366 71),Z4134,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1129,Z2064,(R u57 Z3117 57)⟩,⟨Z538,(R u94 Z1331 94),(R Z2299 u173 173),Z3425⟩,⟨(R u71 Z749 71),Z1585,Z2570,Z3919⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,Z958,Z1865,(R Z2830 u56 56)⟩,⟨(R u65 Z422 65),(R u71 Z1174 71),Z2135,(R u126 (R u94 Z3200 94) 126)⟩,⟨Z586,Z1388,(R u126 Z2372 126),Z3633⟩,⟨(R u1 Z817 1),(R u94 Z1644 94),Z2630,Z3947⟩⟩,⟨⟨⟨Z187,(R Z4073 u32 32),Z187,Z187⟩,Z1000,(R u101 (R Z1904 u69 69) 101),(R u120 Z2907 120)⟩,⟨(R u14 Z458 14),Z1229,(R Z2167 u122 122),Z3260⟩,⟨(R (R Z646 u69 69) u78 78),(R Z1444 u124 124),(R Z2429 u112 112),Z3706⟩,⟨Z868,Z1728,(R u60 Z2655 60),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1735,Z2663⟩,⟨⟨(R u14 Z261 14),Z4082,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1012,(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨Z476,(R u57 Z1245 57),Z2188,(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u14 Z665 14),(R (R Z1471 u30 30) u157 157),(R u48 Z2450 48),Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,Z903,Z1765,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z336 7),Z4109,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121)⟩,⟨Z512,Z1288,Z2253,Z3353⟩,⟨(R u7 Z723 7),Z1566,(R u121 Z2525 121),Z3905⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,Z932,(R (R Z1843 u44 44) u164 164),(R u120 Z2792 120)⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u126 (R u121 Z3136 121) 126)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3501⟩,⟨(R u48 (R u14 Z762 14) 48),Z1591,(R Z2591 u122 122),Z3924⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,Z970,(R u37 Z1876 37),(R u120 Z2841 120)⟩,⟨Z443,(R (R Z1206 u32 32) u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3226⟩,⟨Z594,Z1393,(R u48 Z2388 48),Z3651⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),Z2639,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1751,Z2677⟩,⟨⟨Z289,Z4087,Z289,Z289⟩,Z1021,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨Z486,(R u57 Z1253 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1499,(R (R u48 (R Z2460 u44 44) 48) u176 176),Z3824⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4020,(R Z61 u130 130),(R Z61 u130 130)⟩,Z908,Z1791,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,(R u48 Z2026 48),(R u121 Z3038 121)⟩,⟨Z522,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2272 u112 112) u124 124),Z3384⟩,⟨(R u71 Z736 71),Z1572,Z2541,(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,Z1848,(R u126 Z2797 126)⟩,⟨(R u1 Z396 1),(R u71 Z1158 71),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨Z573,(R (R Z1367 u59 59) u155 155),(R u48 (R u14 Z2333 14) 48),Z3545⟩,⟨(R u48 Z776 48),Z1598,Z2606,Z3938⟩⟩,⟨⟨⟨Z179,(R Z4065 u32 32),Z179,Z179⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2888 120)⟩,⟨Z450,Z1220,Z2152,(R (R Z3234 u59 59) u191 191)⟩,⟨Z598,Z1425,Z2395,Z3666⟩,⟨(R u65 Z851 65),(R u101 (R u65 Z1703 65) 101),Z2644,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1755,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z319 71),Z4094,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1027,(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨(R Z492 u78 78),(R u121 Z1270 121),Z2214,Z3322⟩,⟨Z705,(R u94 Z1537 94),(R u57 Z2493 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,Z913,Z1817,Z2753⟩,⟨⟨(R Z360 u136 136),Z4130,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1102 u30 30) u150 150),(R u120 Z2053 120),(R Z3050 u124 124)⟩,⟨Z529,(R u94 Z1320 94),(R u37 Z2278 37),Z3390⟩,⟨(R u71 Z745 71),Z1580,(R (R Z2563 u58 58) u178 178),Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,Z1855,Z2821⟩,⟨(R u65 Z415 65),(R u71 Z1169 71),Z2112,(R u126 (R u94 Z3193 94) 126)⟩,⟨Z579,Z1384,(R u48 (R u14 Z2344 14) 48),Z3610⟩,⟨(R (R Z808 u78 78) u112 112),(R u94 Z1634 94),(R (R Z2618 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨Z184,(R Z4069 u32 32),Z184,Z184⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2897 120)⟩,⟨Z455,(R u120 Z1226 120),Z2161,Z3257⟩,⟨(R u14 Z609 14),Z1432,Z2421,Z3699⟩,⟨Z864,Z1724,(R u60 Z2649 60),(R Z3984 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z894,Z1759,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121)⟩,⟨Z499,(R u121 Z1277 121),Z2220,Z3327⟩,⟨(R u7 Z716 7),(R u94 (R Z1547 u78 78) 94),Z2511,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4029,(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1825,(R u126 (R u120 Z2781 120) 126)⟩,⟨⟨(R u71 Z367 71),Z4135,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z540,(R Z1338 u122 122),(R u101 Z2304 101),Z3427⟩,⟨(R u71 Z751 71),Z1586,Z2577,Z3920⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,Z961,Z1867,(R u120 Z2833 120)⟩,⟨(R u65 Z424 65),Z1177,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u94 Z3204 94) 126)⟩,⟨Z587,Z1389,(R (R Z2377 u78 78) u112 112),Z3635⟩,⟨(R u1 Z821 1),(R u94 Z1646 94),Z2632,Z3948⟩⟩,⟨⟨⟨Z188,(R Z4074 u32 32),Z188,Z188⟩,Z1002,Z1905,(R u120 Z2908 120)⟩,⟨(R u14 Z459 14),Z1235,(R Z2168 u122 122),Z3261⟩,⟨(R (R Z647 u69 69) u78 78),Z1447,(R Z2430 u112 112),Z3750⟩,⟨Z869,Z1729,(R u60 Z2656 60),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
