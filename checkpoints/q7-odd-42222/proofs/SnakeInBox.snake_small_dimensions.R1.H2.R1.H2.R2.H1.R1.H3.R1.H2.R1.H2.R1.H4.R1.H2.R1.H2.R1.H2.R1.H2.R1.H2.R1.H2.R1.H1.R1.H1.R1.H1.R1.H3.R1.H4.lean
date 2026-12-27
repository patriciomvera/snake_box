import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 3691405331) (lf 139103053717661) (lf 3416479)) (node (lf 46732801122323) (lf 3959857197) (lf 66528037642281) (lf 125355600674856)) (node (lf 12819095703) (lf 125907840344261) (lf 8121147479) (lf 136351925076026)) (node (lf 101716168319113) (lf 5704933395) (lf 3473717) (lf 17047486560))) (node (node (lf 22541666230281) (lf 11437260579116744491030) (lf 6778806307) (lf 94568200896536)) (node (lf 30238247673875) (lf 11658630516849915559964) (lf 7449976939) (lf 123156845821996)) (node (lf 106113677893777) (lf 40136939708425) (lf 2072701) (lf 14227767363)) (node (lf 130303739125925) (lf 14430027926) (lf 3178821) (lf 130303739125925))) (node (node (lf 11611021453) (lf 106115288719529) (lf 65428391780391) (lf 138548666662936)) (node (lf 10330320810210796666888) (lf 140200686117023) (lf 130307497500845) (lf 125356405981236)) (node (lf 55528894341157) (lf 1794255) (lf 3227907) (lf 14228774996)) (node (lf 12819243183) (lf 5704851481) (lf 3391845) (lf 12819243183))) (node (node (lf 1187857) (lf 7084382990303170461848) (lf 1071983720075411622) (lf 126454307012636)) (node (lf 88521223397525) (lf 869299194036617376) (lf 111225344864161882050265136) (lf 126456051843126)) (node (lf 56628540203047) (lf 647239) (lf 3490065) (lf 14227996756)) (node (lf 62125695639569) (lf 68725718556749) (lf 3441009) (lf 62125695639569)))) (node (node (node (lf 1220749) (lf 1482805) (lf 9298167940976811344028) (lf 10469212167)) (node (lf 10182981046451145187346) (lf 8389091373) (lf 128108608659657) (lf 138549740404776)) (node (lf 53328528744465) (lf 15369576645) (lf 7986667575) (lf 109964048269376)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3473719) (lf 138553766936676))) (node (node (lf 10268844169) (lf 11437512784544503480342) (lf 13134568226422340206660) (lf 105563317338136)) (node (lf 84023517438318590189256710) (lf 35738356211743) (lf 62129722712165) (lf 138550008840236)) (node (lf 123705863905425) (lf 114912455614661) (lf 16980476124) (lf 16912449603)) (node (lf 130304007577741) (lf 8120885333) (lf 3342663) (lf 130304007577741))) (node (node (lf 13758603405) (lf 136901614297257) (lf 108203214782563847118569510) (lf 98966515908636)) (node (lf 720660063086346376) (lf 140200551866543) (lf 130307430383788) (lf 138550545711156)) (node (lf 125905692598437) (lf 7315497029) (lf 3350935) (lf 917583)) (node (lf 16040452267) (lf 8120967193) (lf 3359079) (lf 16040452267))) (node (node (lf 82209907429036952849055752) (lf 1531963) (lf 57731273498697) (lf 17046929436)) (node (lf 720662262378037388) (lf 869299194036617376) (lf 974947) (lf 17047142454)) (node (lf 127005875314855) (lf 1958095) (lf 3375385) (lf 123159664394326)) (node (lf 106114751783081) (lf 123709890977949) (lf 3391859) (lf 106114751783081)))) (node (node (node (lf 1613973) (lf 99517816152213) (lf 6510321745) (lf 14227767303)) (node (lf 12147957909) (lf 8389140533) (lf 128108608430249) (lf 102266124582956)) (node (lf 106113677910173) (lf 1630279) (lf 16712007864) (lf 117660629778496)) (node (lf 102816082665643) (lf 117112082825364) (lf 3277119) (lf 138553901154406))) (node (node (lf 13490135177) (lf 855785096552530070) (lf 130307766132963) (lf 13892780056)) (node (lf 118209782210711) (lf 106115691405495) (lf 62129722662989) (lf 105565196386356)) (node (lf 8265006124671624741008) (lf 1044949476249747592) (lf 16980476124) (lf 117661166649416)) (node (lf 1062944631225090188) (lf 6510272537) (lf 3244363) (lf 1062944631225090188))) (node (node (lf 647199) (lf 136902151184565) (lf 131407277777063) (lf 10469531676)) (node (lf 828750302635262088) (lf 7084410014100092207262) (lf 62129856897071) (lf 12214362166)) (node (lf 12148121765) (lf 14027432077) (lf 3178761) (lf 16912449615)) (node (lf 1450033) (lf 14698569883) (lf 3195245) (lf 1450033))) (node (node (lf 11879456905) (lf 104466155454634) (lf 66527500754985) (lf 102265856147496)) (node (lf 990879889489035404) (lf 680003) (lf 811091) (lf 12482895930)) (node (lf 1384489) (lf 62128917192721) (lf 3326247) (lf 136353804124246)) (node (lf 106114751733905) (lf 123709890928845) (lf 3424633) (lf 106114751733905)))) (node (node (node (lf 188423) (lf 828761849185206420) (lf 123709823778976) (lf 16912449543)) (node (lf 14295474325) (lf 3557138461) (lf 136904835670185) (lf 11543371820)) (node (lf 123708011454623) (lf 117661570236615) (lf 16712007864) (lf 12885819456)) (node (lf 7315267629) (lf 5839052823) (lf 3440961) (lf 2080880))) (node (node (lf 110512261177481) (lf 106115288719541) (lf 8707908163813707907236) (lf 125354526933016)) (node (lf 117659959279767) (lf 106115691372719) (lf 68726792429613) (lf 13893009460)) (node (lf 55528088969251) (lf 876623) (lf 17114710206) (lf 136352864600136)) (node (lf 7449485359) (lf 6510256201) (lf 3244369) (lf 7449485359))) (node (node (lf 1433745) (lf 106115288604825) (lf 1071984270166999238) (lf 116558702215196)) (node (lf 102265185861787) (lf 106115691389105) (lf 139654017433774) (lf 116560447045686)) (node (lf 1368103) (lf 14832738445) (lf 3211535) (lf 117661971955796)) (node (lf 62125695672361) (lf 68725718605909) (lf 3285391) (lf 62125695672361))) (node (node (lf 14027202705) (lf 4362559541) (lf 62129454227497) (lf 13892911144)) (node (lf 10805829783) (lf 55531042054213) (lf 1859763) (lf 123157785346106)) (node (lf 10920940892388331913224) (lf 123709085556881) (lf 3457321) (lf 126458870415456)) (node (lf 3691421747) (lf 123709890863261) (lf 3539321) (lf 3691421747))))) (node (node (node (node (lf 1220745) (lf 12282405043) (lf 139103053652125) (lf 3441021)) (node (lf 29139004497941) (lf 3959857181) (lf 62129453998121) (lf 126455112319016)) (node (lf 1318945) (lf 13758963909) (lf 8121147447) (lf 138550948364346)) (node (lf 128104447385737) (lf 14430150867) (lf 3522869) (lf 126459138850916))) (node (node (lf 40134926016521) (lf 11437512784544503578662) (lf 6913024035) (lf 98966247473176)) (node (lf 30238650343447) (lf 1564735) (lf 7449960547) (lf 125355869110316)) (node (lf 123705863938193) (lf 44535120453641) (lf 8389615725) (lf 14362001475)) (node (lf 130303739125901) (lf 118211594469526) (lf 3227973) (lf 130303739125901))) (node (node (lf 95118293082253) (lf 106115288719513) (lf 108203214782563847118798918) (lf 17046896664)) (node (lf 88520954929301) (lf 105015911309487) (lf 139104127393965) (lf 126455917625396)) (node (lf 10773348927599370608674) (lf 14631420108) (lf 3252619) (lf 14362001487)) (node (lf 16040468655) (lf 8120868889) (lf 3424613) (lf 16040468655))) (node (node (lf 2214731785) (lf 9150449853405433594024) (lf 1908841) (lf 10469900316)) (node (lf 88521223397517) (lf 106115624272048) (lf 13577312605488242360368) (lf 12214730806)) (node (lf 88859811120685952352403462) (lf 909391) (lf 3178773) (lf 136353669906516)) (node (lf 62126769446929) (lf 68725718556701) (lf 3457393) (lf 62126769446929)))) (node (node (node (lf 1351821) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 11543085063)) (node (lf 10537345173) (lf 8389091357) (lf 128108608659625) (lf 17047027752)) (node (lf 53330676293657) (lf 125908377247941) (lf 2039929) (lf 12885549120)) (node (lf 8560118005452542083208) (lf 46734814781461) (lf 3522871) (lf 17047519332))) (node (node (lf 11342585993) (lf 105015777091735) (lf 13134568226422340206628) (lf 10201096216)) (node (lf 100615985504407) (lf 34638576148527) (lf 68726792478821) (lf 17047060524)) (node (lf 123708011454617) (lf 936859236700815496) (lf 2072812) (lf 13422420040)) (node (lf 792728653582860428) (lf 5839167513) (lf 3408201) (lf 792728653582860428))) (node (node (lf 112711552966797) (lf 136901614297241) (lf 131407277777123) (lf 100066027552796)) (node (lf 828750302635278484) (lf 140200551866527) (lf 138554371571884) (lf 17047126068)) (node (lf 12148088997) (lf 14027432133) (lf 3416479) (lf 1695856)) (node (lf 12819226791) (lf 8120770585) (lf 3408231) (lf 12819226791))) (node (node (lf 10805715085) (lf 105015911276699) (lf 57731273498665) (lf 94569274638376)) (node (lf 990879889489084564) (lf 106115221553312) (lf 974899) (lf 105565599039546)) (node (lf 127005875364007) (lf 1712209) (lf 3473689) (lf 125358687682646)) (node (lf 106114751766697) (lf 139103053766869) (lf 3252619) (lf 106114751766697)))) (node (node (node (lf 1613989) (lf 101716973625493) (lf 15101296848) (lf 14362001415)) (node (lf 14295441557) (lf 4362444829) (lf 136904835899593) (lf 105564659515436)) (node (lf 123705863954589) (lf 56630687899719) (lf 2039992) (lf 123158187999296)) (node (lf 11678351531) (lf 990909030104334484) (lf 3350935) (lf 17047535718))) (node (node (lf 13490266249) (lf 828762948696850582) (lf 130307766132933) (lf 116558433779736)) (node (lf 100066162573463) (lf 106115691405487) (lf 62129722662957) (lf 12080144436)) (node (lf 1351717) (lf 1044949476249731208) (lf 2089198) (lf 123158724870216)) (node (lf 1062946280693858444) (lf 8120885321) (lf 3260747) (lf 1062946280693858444))) (node (node (lf 647215) (lf 101716973658265) (lf 131407143526599) (lf 109961632350236)) (node (lf 102815008792731) (lf 1581121) (lf 13503516619794991923246) (lf 109963377180726)) (node (lf 125906229502117) (lf 14832738501) (lf 3211529) (lf 16913129596)) (node (lf 62125695688745) (lf 120960977617050) (lf 3162479) (lf 62125695688745))) (node (node (lf 14026940553) (lf 104466155454618) (lf 57731273269289) (lf 105564391079976)) (node (lf 2214846487) (lf 811075) (lf 811059) (lf 13893058618)) (node (lf 10920940892388331929636) (lf 101553310987325458780586000) (lf 3375401) (lf 138552827412566)) (node (lf 797232803100295312) (lf 139103322218709) (lf 3449251) (lf 797232803100295312)))) (node (node (node (lf 319495) (lf 99517749035156) (lf 1859683) (lf 2080775)) (node (lf 117110136348821) (lf 8389042221) (lf 1117020816129425608) (lf 13892943916)) (node (lf 88521223381137) (lf 126457663258823) (lf 8389615723) (lf 136352327729216)) (node (lf 97318390292645) (lf 14430126278) (lf 3473729) (lf 138555109113976))) (node (node (lf 110512261243017) (lf 101717107974313) (lf 1044961022799544484) (lf 126454038577176)) (node (lf 1253401) (lf 106115691372703) (lf 110016824881924623630434348) (lf 116560312827956)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 17114710206) (lf 138551887888456)) (node (lf 7449468967) (lf 8120967253) (lf 3342673) (lf 7449468967))) (node (node (lf 1433759) (lf 136902151184553) (lf 1071984270166999206) (lf 117658213859356)) (node (lf 119857371906203) (lf 106115691389089) (lf 62129856946225) (lf 117659958689846)) (node (lf 30239321546787) (lf 15906480269) (lf 3244303) (lf 123159530176596)) (node (lf 62126769446957) (lf 68725987057749) (lf 3342703) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 4362559533) (lf 66527500738601) (lf 116559507521576)) (node (lf 12819112095) (lf 55531042086981) (lf 1728691) (lf 125356808634426)) (node (lf 97318121824421) (lf 123709085524113) (lf 3522857) (lf 15033303136)) (node (lf 3959857203) (lf 139103322218653) (lf 3187075) (lf 3959857203))))) (node (node (node (node (lf 1351817) (lf 12550840499) (lf 9298167940976811344076) (lf 3473789)) (node (lf 46732801155093) (lf 8389091381) (lf 66527500509225) (lf 11275206696)) (node (lf 35736342732825) (lf 125908377215173) (lf 7986798679) (lf 17047175226)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 3359031) (lf 15301738596))) (node (node (lf 40134926082057) (lf 11437512784544503578646) (lf 15504023779) (lf 100065759117336)) (node (lf 47832447000599) (lf 35738356244535) (lf 8255299691) (lf 11543642156)) (node (lf 123708011454621) (lf 44535120437257) (lf 8389615709) (lf 15301640259)) (node (lf 97318390243469) (lf 6510272597) (lf 3211591) (lf 97318390243469))) (node (node (lf 112710479126669) (lf 136902151184567) (lf 108203214782563847118798886) (lf 92369446043676)) (node (lf 88520954929289) (lf 105015911309471) (lf 138554371768524) (lf 12080513076)) (node (lf 99517413531813) (lf 5436448837) (lf 3285391) (lf 15301640271)) (node (lf 11745452199) (lf 8120967241) (lf 3457381) (lf 11745452199))) (node (node (lf 3288473609) (lf 9150418326558640242840) (lf 62129454243941) (lf 136349911810076)) (node (lf 121506840682651) (lf 106115624272032) (lf 13577312604388730732592) (lf 136351656640566)) (node (lf 100617059377319) (lf 1712335) (lf 3277079) (lf 138552693194836)) (node (lf 97318524526761) (lf 123709890978005) (lf 3482023) (lf 97318524526761)))) (node (node (node (lf 1613965) (lf 101716973740197) (lf 9298167940976408625308) (lf 12482723847)) (node (lf 99516339658901) (lf 4362510381) (lf 136904835915977) (lf 98967589650476)) (node (lf 87046200935750735069642768) (lf 14295867589) (lf 206716307161192) (lf 13893107776)) (node (lf 8560118009301034123400) (lf 120960574963908) (lf 3277117) (lf 15435956326))) (node (node (lf 13490069641) (lf 105015642742935) (lf 13134550210374361710628) (lf 109961363914776)) (node (lf 118208171548823) (lf 34638576148511) (lf 59930565189677) (lf 100067638165556)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 2072796) (lf 13893173320)) (node (lf 1062946280693907620) (lf 6510272585) (lf 3539273) (lf 1062946280693907620))) (node (node (lf 385041) (lf 106115288703145) (lf 128108608643271) (lf 102265050841116)) (node (lf 828746454143238280) (lf 140200551833775) (lf 1957999) (lf 102266795671606)) (node (lf 125906229469349) (lf 14832771277) (lf 3482023) (lf 16643981391)) (node (lf 16040452263) (lf 14832853203) (lf 3457383) (lf 16040452263))) (node (node (lf 14026940557) (lf 105015911211163) (lf 66528037642343) (lf 98967321215016)) (node (lf 990879889489084556) (lf 565315) (lf 1007715) (lf 12482797626)) (node (lf 100067236446375) (lf 62128917192781) (lf 3211553) (lf 126458199326806)) (node (lf 97318390276241) (lf 121510733455517) (lf 3375481) (lf 97318390276241)))) (node (node (node (lf 882795696851353736) (lf 101167217918116) (lf 15101296800) (lf 15301640199)) (node (lf 117110136316053) (lf 8389140525) (lf 136904835899561) (lf 11543273516)) (node (lf 106113677910169) (lf 98530627489893313900199942) (lf 16712007864) (lf 125357211287616)) (node (lf 12483674283) (lf 120960574849172) (lf 3375425) (lf 16643981424))) (node (node (lf 92919001391241) (lf 855785096552431766) (lf 1062977070778040516) (lf 117657945423896)) (node (lf 117658348617879) (lf 106115691405471) (lf 68727060930637) (lf 109963242962996)) (node (lf 24741763391523) (lf 647245) (lf 17114710206) (lf 125357748158536)) (node (lf 3288719399) (lf 5839069209) (lf 3342667) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 136901614280873) (lf 131407143526567) (lf 10469629980)) (node (lf 120407194837147) (lf 4362592289) (lf 140203773452463) (lf 12214460470)) (node (lf 15369347237) (lf 15906480325) (lf 3227913) (lf 2080847)) (node (lf 62126769446959) (lf 1810525) (lf 3211631) (lf 62126769446959))) (node (node (lf 11879587985) (lf 104466155389082) (lf 66528037642341) (lf 109962437656616)) (node (lf 4228112407) (lf 1613893) (lf 13651140118577370775602) (lf 116560715481146)) (node (lf 10920940888539839889416) (lf 123709085556937) (lf 3408169) (lf 17047404630)) (node (lf 864788446912512144) (lf 123709890928797) (lf 3473785) (lf 864788446912512144)))) (node (node (node (lf 581639) (lf 101167217803412) (lf 6913040483) (lf 85772107743256)) (node (lf 14295670933) (lf 8389042205) (lf 1049465172316979368) (lf 116559775957036)) (node (lf 106113677893785) (lf 126458200178887) (lf 8389615707) (lf 138551351017536)) (node (lf 97318390292621) (lf 14430126230) (lf 3522881) (lf 17047683192))) (node (node (lf 1155085) (lf 101717107974297) (lf 1062975421309026468) (lf 10201464856)) (node (lf 13745439023113) (lf 140200686117047) (lf 139104127590605) (lf 117659824472116)) (node (lf 55528357437477) (lf 1695949) (lf 3162371) (lf 17047289928)) (node (lf 11879702699) (lf 6510256153) (lf 3514795) (lf 11879702699))) (node (node (lf 1695903) (lf 136902151184537) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 119859250970779) (lf 106115691323553) (lf 13577312605488510992464) (lf 123157516910646)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 3260687) (lf 125358553464916)) (node (lf 35737416572945) (lf 68725987057741) (lf 3375473) (lf 35737416572945))) (node (node (lf 1543675923) (lf 4362559517) (lf 57731139051561) (lf 117659019165736)) (node (lf 10671579287) (lf 11953868503918762827842) (lf 15168323762) (lf 126456320278586)) (node (lf 92919941079177) (lf 941365585509941392) (lf 3375413) (lf 136354475212896)) (node (lf 3959873587) (lf 139103053717709) (lf 3219847) (lf 3959873587))))) (node (node (node (node (lf 1613961) (lf 12550856883) (lf 8265136760400524181660) (lf 3383707)) (node (lf 46732801187861) (lf 3959791645) (lf 136904835916005) (lf 136350717116456)) (node (lf 53330676293661) (lf 14295834821) (lf 7986798647) (lf 12885450816)) (node (lf 8560118009301034123428) (lf 14698602707) (lf 3408183) (lf 136354743648356))) (node (node (lf 9740205143287027277830) (lf 11437512780695877238806) (lf 1876069) (lf 102264782405656)) (node (lf 47832446984211) (lf 35738356211759) (lf 1941613) (lf 136350985551916)) (node (lf 106113677861009) (lf 99135754491495030974873608) (lf 1711436586065690716) (lf 15435874371)) (node (lf 130304007577765) (lf 5839167561) (lf 3227975) (lf 130304007577765))) (node (node (lf 11611119757) (lf 101717107875993) (lf 108203214755541699262988326) (lf 94568469331996)) (node (lf 6789122479188201341064) (lf 140200551866551) (lf 138554371768492) (lf 136351522422836)) (node (lf 11611218085) (lf 7315529805) (lf 3326211) (lf 15435874383)) (node (lf 12819226795) (lf 6510157849) (lf 3539301) (lf 12819226795))) (node (node (lf 5435957257) (lf 9150449853405433495704) (lf 66527500755045) (lf 138548935098396)) (node (lf 121506572230805) (lf 106115624206496) (lf 1007735) (lf 138550679928886)) (node (lf 127005338443943) (lf 1695943) (lf 3326231) (lf 17047388244)) (node (lf 106114751783085) (lf 139103322218715) (lf 3359091) (lf 106114751783085)))) (node (node (node (lf 1351829) (lf 101716973740181) (lf 1843297) (lf 12885426183)) (node (lf 117108525703317) (lf 4362510365) (lf 136904835915945) (lf 100067101294636)) (node (lf 88521357631641) (lf 15369674949) (lf 2040040) (lf 116561118134336)) (node (lf 8560118009301034107016) (lf 120960574963860) (lf 3326269) (lf 136354877866086))) (node (node (lf 11342651529) (lf 855785096552530086) (lf 13134568226422339960868) (lf 10201194520)) (node (lf 118209782161559) (lf 11732417495893935505438) (lf 68727060930661) (lf 102266661453876)) (node (lf 8265006124671624773776) (lf 1044945627757707400) (lf 16980476124) (lf 116561655005256)) (node (lf 1062946280693907596) (lf 8120967255) (lf 3195211) (lf 1062946280693907596))) (node (node (lf 647185) (lf 106115288703129) (lf 131407277777095) (lf 105563585773596)) (node (lf 828750302635278472) (lf 140200551833759) (lf 62129856929895) (lf 105565330604086)) (node (lf 15369314469) (lf 15906513101) (lf 3547567) (lf 16644694136)) (node (lf 16040583343) (lf 14832853147) (lf 3539303) (lf 16040583343))) (node (node (lf 10805715081) (lf 102816351084699) (lf 62129454243881) (lf 100066832859176)) (node (lf 990878240020267148) (lf 581699) (lf 1007667) (lf 109963645616186)) (node (lf 126455515512999) (lf 62128917192777) (lf 3227941) (lf 14362214486)) (node (lf 106114751766673) (lf 139103053766813) (lf 3408249) (lf 106114751766673)))) (node (node (node (lf 73735) (lf 101167217918100) (lf 15101198496) (lf 917511)) (node (lf 12147990677) (lf 8389140509) (lf 128108474212521) (lf 109962706092076)) (node (lf 123705863954585) (lf 127008023060679) (lf 16712007864) (lf 126456722931776)) (node (lf 1417261) (lf 1761367) (lf 3408193) (lf 16912449648))) (node (node (lf 110511187435657) (lf 855784546461073558) (lf 1062977070778040484) (lf 123155503644696)) (node (lf 963870386419859607) (lf 140200686117051) (lf 68727060930605) (lf 12080242740)) (node (lf 29139809902627) (lf 745551) (lf 2089150) (lf 13422690376)) (node (lf 4228259887) (lf 8120885273) (lf 3211601) (lf 4228259887))) (node (node (lf 1302673) (lf 136901614280857) (lf 131407143297191) (lf 13892812828)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 131407076245678) (lf 13893025846)) (node (lf 15369412773) (lf 15906611405) (lf 3326217) (lf 2080975)) (node (lf 35737416605737) (lf 68725987057755) (lf 3244399) (lf 35737416605737))) (node (node (lf 14027071633) (lf 102816283967642) (lf 62129454227529) (lf 11274936360)) (node (lf 10805829787) (lf 55530505183301) (lf 1859795) (lf 117660227125306)) (node (lf 10920940892388331929608) (lf 114912724066449) (lf 3424553) (lf 125359358771296)) (node (lf 1466419) (lf 139103322218701) (lf 3506553) (lf 1466419)))) (node (node (node (lf 1122313) (lf 1499191) (lf 7181475939) (lf 92369177608216)) (node (lf 1237015) (lf 8388976669) (lf 1117020816129196200) (lf 117659287601196)) (node (lf 123705863938201) (lf 1646665) (lf 8389615675) (lf 17047224384)) (node (lf 130304007577771) (lf 118211594469526) (lf 3547567) (lf 17047715964))) (node (node (lf 10537279629) (lf 136901614297269) (lf 1892455) (lf 136349643374616)) (node (lf 18143619768329) (lf 140200686117039) (lf 139104127590573) (lf 123157382692916)) (node (lf 55528894308389) (lf 1794253) (lf 3195139) (lf 14227767375)) (node (lf 11879702695) (lf 8120868937) (lf 3375461) (lf 11879702695))) (node (node (lf 113261375897744) (lf 136901614182553) (lf 1071984270166769830) (lf 125354795368476)) (node (lf 1286173) (lf 106115288670369) (lf 13577312605488510992432) (lf 125356540198966)) (node (lf 56628540153895) (lf 663631) (lf 3326223) (lf 126458065109076)) (node (lf 62126769446953) (lf 68725987057693) (lf 3408241) (lf 62126769446953))) (node (node (lf 1220629) (lf 8389140539) (lf 66528037642313) (lf 123156577386536)) (node (lf 12819095707) (lf 117111747322053) (lf 8121147495) (lf 12483166266)) (node (lf 97318121808009) (lf 1008921229322190992) (lf 3391797) (lf 138553498501216)) (node (lf 3691405347) (lf 121510330736797) (lf 3391869) (lf 3691405347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a3d0c3050719 0x18d23d1c759075e 0x1cca3d2c3af0792 0x1cc23d3c7690766) (w 0x1e9e3d383af078a 0x5860b084d10889 0x1ea61f784030685 0xb9a3d5c2550a29)) (q (w 0x44c02f47ad824a 0x9b40d747af8246 0x15fe300857e8f63 0x18042f747b38bde) (w 0x1ede1f985288f6b 0xcec2a085eb0b61 0x16416847b98002 0xfdc1a142d180ae))) (q (q (w 0xff41a147bb87ce 0x153c2ce47bd87d6 0x1f061c383a28f7f 0x16043e1c5e50b89) (w 0x15023e3c42b0f8b 0x15622a0c0010a86 0x402a853f0bfa 0x161630385848a87)) (q (w 0x181c2e447c98b2a 0x1f3611f85108f97 0x144a3e7c24d05c5 0x18042ff47d18496) (w 0x1f4e2a785f88bff 0x1f5608c812d00bd 0x152602a85490abd 0x149a2afc0430365)))) (q (q (q (w 0x13cc11347d787aa 0x86a3ecc507088a 0x179c27a47db8136 0x1f76094805e8bcf) (w 0xe6a3efc2bd0a6d 0x153c2c147e18706 0x1f961db87308fc7 0x1f9e1fc83e90685)) (q (w 0x14aa3f4c15f0889 0xe0c1ce47eb894e 0x1fbe07e80b28fdb 0x1fc6212848b08b5) (w 0x162a3f9c5f30be1 0x121c288454f8a9e 0x1fd615185368b17 0x14b23fbc4010a59))) (q (q (w 0xfd41c747f98f7a 0x15642fe85ae8ff7 0x133c3fec0550676 0x181c2ee47ff89a2) (w 0x200e2c285729003 0x125612a84950a31 0x144a402c4870a1d 0x5340c54807847e)) (q (w 0x1a1a404c49704a6 0x19ca405c25704a6 0x1462406c24f04a6 0x17cc2e1480f8926) (w 0x204624c85188b87 0x204e12982590d61 0x14aa40ac4bf0a61 0x17bc2864817897e))))) (q (q (q (q (w 0x1c622a5c5c10a96 0x61240cc6a503d6 0x206e0f58145049a 0x143240ec4750a19) (w 0x11d416b859d0fa6 0x1f4e1c2838e8b3b 0x1bec40fc2b70a6d 0xa1c38148218f16)) (q (w 0x18042e04823853e 0x17a413c5df104b 0x1ed42e0482983d2 0x20ae2a685808f6b) (w 0x20b60f481650319 0x704417c0fb00bd 0x20ce15c82349063 0xad402f483582ca))) (q (q (w 0x20e60fc8222906f 0x20ee10587c50859 0x82a41ec2bd0a69 0x1794302483f83f2) (w 0x115e22b853a9083 0x1e02421c317073d 0x5a40c548458a6e 0x21261678230908f)) (q (w 0x140434183170cf9 0x12fc21b484b89fe 0x1ecc41f484d82a6 0x17a3d9c5030a1a) (w 0xa8c139484f838e 0xa3414886a890a3 0x2156148864090a7 0x8c242bc16500bd)))) (q (q (q (w 0x20042e448598562 0xafc160805e8b93 0x1a4242dc2e51003 0x199a42ec28d04f2) (w 0x12643d547f98ff2 0x21861fd852c90bf 0x2042431c08f0191 0xb1c118486584be)) (q (w 0x9dc07d884e90cf 0x21a607b884f84e6 0x20da435c1e905c5 0xb1411848378566) (w 0xe0c1c7486d840e 0x23c438c40110df 0xb24165805e90e7 0x21de15b875690eb))) (q (q (w 0x211608b80fb1089 0x21e63bf82950d41 0x9c243dc27b0e05 0x16bc19d487d8586) (w 0x21fe18284348b5f 0x21f2440c25d0a25 0xb14139487d8322 0x220e43e805f01a6)) (q (w 0x221608e811f0e25 0x221e363813f0f0d 0x18e032806305ad 0x222618e84910631) (w 0x78e0f1837109c9 0x210a445c41d0855 0x70c02f488d815e 0xc5c3f041c380ea)))))) (q (q (q (q (q (w 0xf0c3298659111f 0xefc32948918796 0xe841c183170cb2 0x224430e80af073a) (w 0x140c330865b0c96 0x224628684ff0a02 0x224e0188307065d 0x198a44ac0930721)) (q (w 0xe3244bc66108da 0x2ac02f4899870a 0xc140a7843a9137 0x120432f8645084a) (w 0xea432c866308ea 0xcba44ec89708c6 0xf0c30e803b0612 0x197c32287e10cb2))) (q (q (w 0xc5c23184750902 0x22861c3839a913f 0x227432d889f0cc5 0x10ea44bc891112e) (w 0x198a44ec14f061e 0x224444b865308fe 0x225e1c184fc9123 0x109418284890875)) (q (w 0x14f42fd8562913f 0x17a044c0010112 0x17642c8456380ea 0x81410a45918aba) (w 0x229612c82e89147 0x9ca453c12703e2 0x5d2454c2070562 0x5ca455c15f08e6)))) (q (q (q (w 0x61a456c46b02be 0x57c11148af8916 0x122422e48b18a0e 0x8ca459c425062e) (w 0x45c3ee48b5815e 0x62c003843a822f 0xc2421d47dd829e 0x22e607e80dc916f)) (q (w 0x88a45dc1c50329 0x6ca155c15d0556 0x15142d948bd8096 0x3140c245458676) (w 0x14bc1ad80f08b67 0x122c21b435b823a 0x2bc1238230917f 0x230e27f87929183))) (q (q (w 0x143a462c11d01e1 0x2bc11848c78926 0xbe423b842e9193 0x233641285749197) (w 0x1ba22d8c5b10675 0x54c10d48cf8a06 0x534126821491a3 0x15de2f9857691a7)) (q (w 0x22f246ac2510a21 0x15342bc48bd8986 0x235e281850c8a9b 0x85a46cc48d0a1d) (w 0x25410b48db8136 0x237e12f851291bb 0x17122acc55900a9 0x17a2e2c5271082))))) (q (q (q (q (w 0x111a420c1ef03ce 0x20ac2bc48e18626 0x20ae09f883e8af3 0x238e05180a10a85) (w 0xcba472c8d70dd1 0x13ec1c848e78076 0x1fdc3cf48e98432 0x1e7c148871e91d7)) (q (w 0xffc1f6834291db 0x23c613f870491df 0xe44479c4fb0435 0x23de3ab88ee91eb) (w 0x9f433487a90a59 0x72c41747a98eae 0x1b2a417c2330462 0x1eec29648f9851e))) (q (q (w 0x12043cc48fb8eae 0x23fe0fc822691fb 0x11ac45688cd0855 0x11e40bc4901883a) (w 0x81410d4903827e 0x241e1288512920b 0xf243c049098d96 0x243614e86689217)) (q (w 0x1c7a19dc5b50675 0x93410e45b5852e 0x111c3e58572921f 0x244e0f582e29223) (w 0x20d248ac2550439 0x17ac2aa48358482 0x17c42f985e08aab 0x168e2f585a28be3)))) (q (q (q (w 0x14f62fd853d0001 0x17ce021811b01e1 0x14da48bc09f0739 0x5a44594919858e) (w 0x24760b482349237 0x1026206833f0811 0x1dec206c4810a19 0x24861b784e4923f)) (q (w 0x246e31d891b0c59 0x1ea491c2850ce1 0x200429b4925806a 0x33a494c37b124f) (w 0xdec20b492b815e 0xb34167805e925b 0xe7427d8232925f 0x20a60f888289263))) (q (q (w 0x1a02499c7df0c51 0x105a49ac1410276 0xae402f49299252 0xf341cd49378576) (w 0x24ee080805e9273 0x24f608e812b0811 0x8c411780ab10ad 0x524212843890af)) (q (w 0x24fe1dd87128873 0xe2e278838b0859 0x1c3414e87e70c9d 0x15e40b944f1927e) (w 0x79c17345798416 0xbaa4a0c80100be 0x37c205494384b2 0x251e3f3864c928b))))))) (q (q (q (q (q (q (w 0xb9a4a4c2b705cd 0x20dc382494b8546 0x140428186da929b 0xcf41a08404929f) (w 0x254e1e7827292a3 0x25561e7804701d1 0x255e1dd83a90ed1 0x1a8a4acc1f91161)) (q (w 0xf0c31b495b827e 0x129c293495d8776 0x258604580e892bf 0x1ec1a68405079e) (w 0x24f40f780370086 0x258e29083890812 0x259640082851299 0x258c290838912a2))) (q (q (w 0x24f40f782e692c7 0x259e4b185210712 0x1522aec5d90ab9 0x784157c2af0b22) (w 0x24f4173459183a6 0x14841c489630bb3 0x6744b0496989e2 0x1be24b0c0d304ea)) (q (w 0x17c4b0896b850a 0xe244a884090776 0x259c4b481e70a42 0xe24278893d12c6) (w 0xe242ec44098a42 0xeec35045d98a42 0xb92204c29b0812 0x25724a8c1eb04ca)))) (q (q (q (w 0x24f449644098812 0x259e1b2841692c7 0x24f44b388011299 0xa14290838912c6) (w 0xcf41a0840a929b 0xadc3ab8836867b 0x102e18b83a08683 0x25924b1c2850e09)) (q (w 0xcf62908389067a 0x259614e82850c99 0x251a2ecc94d0bb1 0x259c41b894d850a) (w 0x25a62908389127a 0xe2449e896100bd 0x7bc06f89690a42 0x37c4a685d903ce))) (q (q (w 0x14841c4893d12ce 0xcf429b890c929b 0xcf62ec81ef129a 0x191a2ecc69b0fcd) (w 0xcf42ec894d853a 0x17661e18630867b 0x1f9a318c26505d5 0xa7430e49678bb2)) (q (w 0xcf44b389698786 0xcf614d84f10812 0x10261df83bb0e65 0x14ea4b3c3cf01d1) (w 0xcf4204496d899a 0x25243ab87e68813 0x25be2908389127a 0x24f402f883712c1))))) (q (q (q (q (w 0x7bc0f385210712 0x24f640f896f0eae 0x24f44b0c81f0cd1 0x1bcc4a3493d853a) (w 0x13c4204893d128f 0x1f9a278c285053a 0x10244b483bf0e5a 0x1e6219ec4f1067a)) (q (w 0xadc29c44f1903e 0x1a6c3f384088e5b 0xcf44a6829b067a 0x81c441433d8536) (w 0x1f9e09f87848813 0x220e30f813f0c71 0xbaa49ec03b01a1 0x1bcc02f49698486))) (q (q (w 0xaf43ab893692df 0x25ce05783a092e3 0x6ba4bac29d0c9d 0x18d21acc35706b2) (w 0x1aaa4bbc3a90786 0x9b40d549798fbe 0x4cc41f497b81da 0x10c2f9897b00fe)) (q (w 0x25fe02381b292fb 0x3c24c0c3bb1109 0x260419e89838116 0x181c2f34981808e) (w 0x181e1e186288bcf 0x260a4bac9751302 0x13cc1054981808e 0x115c11b49838856)))) (q (q (q (w 0x261600780f088af 0x20c24c3c04312f6 0x11d4340483180ea 0x19bc34287b302aa) (w 0x10ac36f49898266 0x1b8c27981550902 0x160c2e0897d0416 0x17e42f7859f0c02)) (q (w 0x160e021897b0266 0x143423d81550f09 0x25ec4c48583081a 0x1ec425389430086) (w 0x10c2f980ed00fe 0x160e15b8837119e 0x160c1dd841512d5 0x1e122c1c975067a))) (q (q (w 0x5d22e0c47b0902 0x160c173496b82be 0x160e4ba896912ea 0x1bca43bc87705cd) (w 0x25d42c18877050a 0x21de4c388368b07 0x6aa4b4c02b0309 0x21dc173497b832a)) (q (w 0x25ea43bc975067a 0x200415f8043028e 0x14fc000497d92c6 0x25d44be82e68a7f) (w 0x142c104863110ee 0x160c2ec858312ea 0x25d415882e68b07 0x3c4bd45d98b06)))))) (q (q (q (q (q (w 0x24dc02180f10c63 0xcf42ec82e70572 0x1d5a2ecc58312ea 0x160c2ec8369107a) (w 0x2524486458392ea 0x1522ecc9750b06 0x239a2aec5650aba 0xc5c22c4565862e)) (q (w 0x21de20e8444907b 0x160e2c185d912c9 0x13622ecc1c90325 0x255c3d144d986d2) (w 0x135e1b484d68f47 0xdf21bfc36506fd 0xda40e1436586ca 0xdf6163853a8387))) (q (q (w 0xdca054c0190151 0x7418a437386be 0x5e00b8026862b 0x134a013c2ed05f9) (w 0x6c0b142fd86c6 0x134e01d880882c7 0x21f2404c2411059 0x119c445482d840e)) (q (w 0x10e6245843890fb 0x14620b0c50702c1 0x81c11848e784ba 0xd6e201835a921b) (w 0x21a24abc2cf0a6d 0x64471405d80ba 0x215e123885690d3 0x22c8c1df0b21)))) (q (q (q (w 0x156c02a40018a8e 0x1a62b0806880ab 0x173227ac5e909e9 0x17942f145478bca) (w 0x1a62de80688ab7 0x15ea27ac60109e9 0x17ec2e945618b3e 0x167e2fe85d08af7)) (q (w 0x16ba29fc5fd0a7d 0x17ac2d345af8bfa 0x15be2f5856e8b4f 0x159a2abc5930aad) (w 0x164c2b845678b26 0x163e2c9858e8ae3 0xc52000c5930001 0xc6a18ac36105de))) (q (q (w 0xd9c18c431b86ce 0xc761b3831c8633 0x1fe21b3c3671111 0x1bcc49445938cae) (w 0x173638683428b7b 0x8922e8c7410685 0x4fc32f45d383f2 0x13ec1c945e38c8a)) (q (w 0x17c06982748bcb 0x12bc34245e9906e 0x7bc2f445eb8d02 0xac03d45e983ce) (w 0x81c16382708bf7 0xd5c1aa83928bfb 0x180606b88a88727 0x68e0d181a10029))))) (q (q (q (q (w 0x1c361e483c50c59 0x1c3431b83cb0e65 0xecc1e586348e1b 0x1d043f2862c8e83) (w 0x1f961e5873c8e83 0x15fc2c347f98c86 0x1da41db86369113 0x13140d947698f4a)) (q (w 0x2292471c30f0026 0x2ac48648a583d6 0xac412182e11082 0x7b40f2805e921b) (w 0x25d602181aa9253 0x7ca4bec13d02f1 0xa4c348498780ae 0x9ec326498984fa))) (q (q (w 0x13924c4c9890c8e 0x15dc2f0498b83b6 0x764272498d89ca 0x2646128871e931f) (w 0x1cea4c9c5370d95 0xcaa4cac791091a 0x9f43814997862e 0x266e13085129333)) (q (w 0x1cea4cec3110741 0x199a4cfc79111b2 0x77c33149a184fa 0x269613c87029347) (w 0x269e012848302f1 0x216a444c8890415 0x1bba42dc2eb03de 0xf044d4c50f091a)))) (q (q (q (w 0x11ac20e84469357 0x1dca4d6c50702be 0x123428b49af8756 0x26ce17c842c9363) (w 0x116422e81cd09b1 0x8fc101821489b3 0x10942438436936b 0x10ac41384de936f)) (q (w 0x26ee36b83429373 0x26f608581050cb9 0x137c4dfc4cd0a65 0x270e09e842a9383) (w 0x10aa35cc6b90685 0x16024e2c41d08d6 0x4ec4ad49c78a8e 0x123420e86fc92b7))) (q (q (w 0xb9415d88409393 0x14dc3b349cb85d6 0x25b24e7c2a3139b 0x9e435d49d18546) (w 0x15c0fa49d38dea 0x122421a49d580b6 0x107c21543018602 0x1f7c3ce44358952)) (q (w 0x120c49044a98dca 0x275e29b879e9243 0x8724ecc2790e39 0x19e41a149db82a2) (w 0x10bc17d85ae8cf3 0xdc403449dd886a 0x179a034c02103c2 0x1a2178c2f105e6)))))))) (q (q (q (q (q (q (q (w 0x20543c540698212 0x7440b941098d56 0xd7c1b184e293bf 0x874101826693c3) (w 0x8e410b49e38436 0x108c22349e58406 0xbc40fe86d093cf 0x80c11c821485e3)) (q (w 0x27a609c842a8da3 0x27ae0ec81df0d25 0x1ab24f6c2a30a69 0x156c4e049ef8a06) (w 0x27ce0e882e693e3 0x130c3a5c74b0685 0x27de20a895c93eb 0x8ba3a9c7530685))) (q (q (w 0x27e61018239057a 0x10d44ee84b10b5d 0xab615682248963 0x524eec4ff0885) (w 0xf0c3b249fb808e 0x4d40ad817293fb 0x27fe1c384fc826b 0x280628187df0cdd)) (q (w 0x1d1439286150ff9 0x108621089e88c2b 0x27a61af836309b9 0x8e410181570429) (w 0x281604b865c9407 0x137a503c3cb0e5d 0x7f44584a0983a2 0x9fc14286b09417)))) (q (q (q (w 0x283e0a98214941b 0x1ff2508c0970439 0x1d1a509c6090ca2 0xd8420d842513ba) (w 0x28c156474786c6 0x7f415542ad83fa 0x6ec0dc81728557 0xf2420a875a93bb)) (q (w 0x285e13f870e942b 0x18ca50ac3c31429 0x270a4fbca1513ee 0xf0c37a441f883e) (w 0x157e0f7855e942b 0x1ffa50cc2850d89 0x139426f837106da 0x128e25185e68fff))) (q (q (w 0x87250dc0970c95 0x7340b64a1d82ae 0x116622e845902db 0x284250fc4b91385) (w 0x1abc348864d02a2 0x28861488295052e 0x216a511c15f02ed 0x27b41114a2584a2)) (q (w 0x141c0af8445099a 0x10ec27b839093db 0x2544824a27860a 0x7fc100853e9453) (w 0x76425989009457 0x12b420f4a2d827a 0x8c40b5889a883f 0x12b61218937045e))))) (q (q (q (q (w 0xe3a44dc3e50829 0x151c2c44a2f8022 0x28ce07c80b29463 0x156251ac28f0e39) (w 0x89c1148a2b0552 0x5840bb802110d2 0x15ac2c287cb0a9a 0x77c0af85070ad2)) (q (w 0x15ae1e0873a8ad3 0x228a42cc20710b1 0x4040594a37828a 0xe8428985370492) (w 0x28ee12285129473 0xc5251ec2c10a6d 0x28da51fc53f0b4a 0x201c5064a3784aa))) (q (q (w 0x156c2cd4a418dd6 0x288613f8a209487 0x2916148827f0d5d 0xe3a523c3f30a59) (w 0x109422e4a4989f6 0x293618788e89497 0x269a527c6f30685 0x95c2894a5183be)) (q (w 0x22c43e482d694a7 0x1ef637987bc8f93 0x27b252ac16110d1 0x14b252bc5850f96) (w 0x290c26f47bd8f7a 0x16143fa88b094b3 0x171c2b089a694b7 0x14b437987ba94bb)))) (q (q (q (w 0x10ac4e486ee8f77 0x27263e284631196 0x14dc29981cf09ad 0x1442530c70514bf) (w 0xf1c37c4a6384b6 0x299e48386ae94cb 0xbaa534c7df0e09 0x29b60908a6b83e2)) (q (w 0x14dc29982bf09ad 0x29c621f849c94df 0x110a539c25b0a25 0x42c16b4a758b92) (w 0x1eec1dc86f894ef 0x29e61ab852c8f77 0x298253dc52b0992 0x1eec377850f091a))) (q (q (w 0x29863de86f48f77 0x12cc26f47bb8f76 0xdbc24184e294fb 0x2a06247851094ff) (w 0x22524e2c13f1389 0x1c0664a83860e 0xe32542c0930722 0x51410a4a878706)) (q (w 0x2a2e42082e29513 0x2882534ca690dd5 0x10a2546ca45047e 0x124c37d832b05ea) (w 0x118c1b583230dde 0x1bf2547c311003e 0x5dc37d815f090e 0x4fc4e449039206)))))) (q (q (q (q (q (w 0x231c37d84af1056 0x1abc04283c10dde 0x94436686710c4e 0x143c51d825b04ba) (w 0x27263dd87030a26 0x2a46101823f042d 0x1bd2549c2570a31 0x11c4bd4a958fc2)) (q (w 0x4fc0b94a97828e 0x2a345344a9988f2 0x149a534c7bb0e06 0x2a762148a9b89da) (w 0x48408889371515 0x12bc09f888a9517 0x22ac19084469117 0x1baa54fc50702be))) (q (q (w 0x1c0c12e8aa1948a 0x189c28982570f76 0x2a9609f89009547 0xcaa553c8c70df5) (w 0xbd41888aa986d6 0x10a422384e5003e 0x1f0c2a3855b02ee 0x57c28384630a9a)) (q (w 0x12bc0ef8a690d9a 0x1bec20e87bb0e06 0xf5420a4aab8926 0x29dc29381030df2) (w 0x2aac2cd860505ae 0x1bec25781df1546 0x18163dd87030926 0x5dc2238a8f09c9)))) (q (q (q (w 0x20942a685470ab6 0x13bc45885870b12 0x57c28384630c0a 0x12bc0ef8a690d9a) (w 0x1bec20e87bb0e06 0xc5448846058926 0x14fc01085a502ee 0x141c05080a510d2)) (q (w 0x1fc06045a582be 0x156416a80210436 0x169411381f71456 0xa9c1548aab0b12) (w 0x4cc09c85690c0a 0x107455289010d5e 0xc7c24986fb095e 0x1c0c30686ed0de2))) (q (q (w 0x141c2318aa30f76 0x77c53486cd02be 0x8a404f83a08183 0xc4c37b85390546) (w 0x141c2228447099a 0x1f2c382843f0636 0x940bb85730b0a 0x118c0af80c10dde)) (q (w 0x2a8c53486cd03be 0x2941d086f685ab 0xb542798227013e 0x940bb85730b0a) (w 0x77c06086ef0636 0x141c21f84631546 0x1bfc53486cd02be 0x1be41b584168183))))) (q (q (q (q (w 0xb5c53b84e50206 0x2a8c2bb85990bc2 0x121c37d84af08c6 0x1bfc0ef87bb0e06) (w 0x1fea16ac0c10dfa 0x1bd2189c09b11e6 0x193418985698782 0x1c0c53b82970df2)) (q (w 0x1abc52881330f76 0x1b340ef82d51206 0x9423186ff14d2 0x30437e848d0dde) (w 0xf0455145779546 0xc4c14b864c8b33 0xdbc37c85990dea 0x15dc2cd855b09ca))) (q (q (w 0x294448181330d5e 0x118c53486cd05aa 0x2a8c24686ef004a 0x1c0c24386fb095e) (w 0x1bf437f81df0f76 0xd2c20c42d58182 0x14d426a83430f5e 0x26c3fd8395070a)) (q (w 0x1bcc289826107ea 0x15a455180bb14d2 0xa5c32683c70df2 0x1bbc16a82a30e0a) (w 0x1c0c06086fd091a 0xb4c55181710f76 0x40429b40c18a1e 0xaba16ac3a10166)))) (q (q (q (w 0x141c11388b10146 0x272437542af82be 0xed437b8a950182 0x2a8c21f831b0dde) (w 0xc441cf43138dfe 0x1f2c1138447013e 0x222c553439f8b0a 0x2941138587104a)) (q (w 0x2a8c3dd87030dee 0x7e4189815f0a0e 0x15a637f8a690d9a 0x2a9c41587c51115) (w 0x1eec38180850aef 0x29a436683131546 0x15dc38145998dfe 0x29a436683130f76))) (q (q (w 0x161415745778dfe 0x2a942df81e103a6 0xc1437d84af1116 0xe0c2bb807f0722) (w 0x1bfc2b485990dea 0x1c0c30686f103f2 0x2a8c53486cd0f76 0x1bac53383130182)) (q (w 0x11bc37f42af8182 0x2643fd42af855e 0xe0c4b28a650627 0x1eec38189ab0dea) (w 0x1bdc15786fd1546 0x1bac28982510d5e 0xabc37e89a90182 0x5740ad85428183))))))) (q (q (q (q (q (q (w 0x12341da86ee8a87 0x1bf42878aa30182 0x95455040c1855e 0x19c43dd870304b6) (w 0x96c17540c18182 0x3060608512855f 0x15a651082551489 0x15de24784990635)) (q (w 0x11122ccca390a1e 0x1696458815f09e6 0x1432302c0d507a5 0x25ca306c4ff08e2) (w 0x4744a146ed862e 0x19403384e48de7 0x1c043de8a148dfb 0x53450847bb8182))) (q (q (w 0xa7c357864d049a 0x44402f47bd8536 0x4fc21747c58242 0x6e40da84448ff7) (w 0x34407c80cc836b 0x111612388468373 0x14d22dec5bd0e09 0x16f2423c4d5057e)) (q (w 0x16f614786eb0256 0xa7438183bb14c1 0x30438085bd0df2 0x1bbc1df8a608b7b) (w 0x16f606087010b7a 0x16f62de829d0e05 0x189c14e87bb0e05 0x2ac11a45bd8b7a)))) (q (q (q (w 0x7a449b805f0f77 0xb8a479c25903e2 0xc1c47a4903857a 0x250e1b485329223) (w 0x26a6382828b0cd1 0xd0a2b1c0f70ac5 0xd0a4d5c74f097a 0x81413946578cae)) (q (w 0x285614e8a349393 0x28d604380830c65 0x62e0c380710315 0x28e60658003019d) (w 0x2d2528c08f0729 0xeac38840b581fa 0x1074232842a94c3 0x1b9a533c4af14cb))) (q (q (w 0x76c34e4a698fbe 0x76c34f4a8f8e1e 0x52c48a4a958e22 0x2a8e2ec853a9543) (w 0x2882553c0971541 0xa243464aab9146 0xa043544aad850a 0x137a557caad0d92)) (q (w 0x140c645c98b92 0xa2c3274187830e 0x52c27d82189563 0x29d653a84dc9567) (w 0x14ca55ac03f01d1 0x135c29a4ab7889e 0xb8c15f87c49573 0xa443144abb85d6))))) (q (q (q (q (w 0x238255ec6410c46 0x1f12234c469083a 0x238617182e503d2 0x29960a084b314c9) (w 0xe3255fc4fb0735 0xb0c1174a2f945e 0x149a161c20702ca 0x122c5254ac1895e)) (q (w 0x238453689369497 0x25a60a38968926f 0x2b0e1588207045d 0x36a562c1691495) (w 0x9cc03d835d01ca 0x4c002819b0342 0xe0c3b841a18082 0xd2c1b24ac78ec6))) (q (q (w 0x2b2e18283909593 0x866048814b0431 0x89a566c19104e1 0x22260fc80851112) (w 0x11bc567c1df02e5 0xa34084879e95a3 0x1d5c1a141098522 0x2b5602380f095a7)) (q (w 0xd0a380c0c10e01 0x1a6c1a1474f8e9e 0x17602b805c8d37 0xc024fac9f50d49) (w 0x2a345204301884a 0x25a60f689689483 0x284a3dec2890f79 0x11bc4454a138caa)))) (q (q (q (w 0x24de12089369117 0x1692546c4f7145d 0x6c2a145a58a0e 0x238e00688e28a87) (w 0x249a54fc473153d 0x27843ff49279286 0x238e18688e28fff 0x14a24a1c05909ad)) (q (w 0x35c1e94ad787d6 0x2b6e06b80ee95b3 0x57c41589c7088d 0x171a4e3c41d0a0e) (w 0x11ac4e34add8a9e 0x151c54f842c938f 0x161c2c488250a9a 0x7e4283815f044e))) (q (q (w 0x25f254fc13f083a 0x23bc1c7497d88fa 0x14cc227839a91df 0x1502570c4fb15bf) (w 0x1c449d4137826e 0x1c617582e50382 0xfe090803f01e1 0x6aa49dc0d704e5)) (q (w 0xfb44dd4ae38322 0x35c0764ae587fe 0x2ba60a987da95cf 0x872575c30f0bc9) (w 0x3740744aed9436 0x70a577c2dd0582 0x2bc629a82e50222 0xb74577896701e1)))))) (q (q (q (q (q (w 0x1b5c3748abb15e2 0x2bb400582050422 0x25c10b421181be 0x178426f42118422) (w 0x1b5e159827485bb 0x10324b3c2b704e1 0x170c3f9842b09d2 0xff44dd4aef8902)) (q (w 0x81410b4af187d6 0x2bd653c852a95e7 0xe4257bc2551501 0xe3257cc3070132) (w 0x1b2a17fc2ff07fe 0x12bc2174afb8522 0x1e1423e873695fb 0x11e4241873495ff))) (q (q (w 0xa443364aff95fe 0x1a1423286829603 0x11e43c64b038d02 0x11bc3c24b0588d6) (w 0x2c0e5818b050f06 0x19b434482910ce5 0x2c261488712960f 0x26364d3836f1319)) (q (w 0x2c2e33f81df0ef5 0x1c5a586c2910d7d 0xf243cd4b0f8522 0x1e7c57d871e9623) (w 0x14343da887c95f7 0x1e54257879a90fb 0x1f9c3624b138f0e 0xa4436747e78d0a)))) (q (q (q (w 0x14fc2db8372962b 0x1ad41e386be8a7f 0x2c661e08708962f 0x1aea2e2c3d50b89) (w 0xcf43874b1b8772 0x8a42758220963b 0x8a61de87328443 0x87258fc3bd0c7d)) (q (w 0x200c4564b21811a 0x1a142e087949007 0x29b441b88e08b83 0x2c8e57a8ad291c3) (w 0xda61b485330ead 0x11b427f854b14c9 0x80405082268a97 0x1d5e12882148143))) (q (q (w 0x5d243ec46710f9 0x9441714b25827e 0xe8404f8220964f 0x2cae04d89e49653) (w 0x882596c145121d 0x54c4824b2f82be 0x5c2aa80549663 0x80c11e82169667)) (q (w 0x290e52184e2966b 0x236a59bc0910439 0x155400b48db840a 0xe0c04a83909673) (w 0x2cf608e82e09677 0xdbc1b88551002d 0x4d427281790a7a 0x2cfe12788dc826b))))) (q (q (q (q (w 0x3ba2a1c543044d 0x2d0e04b8b41808e 0x2cda5a2c47511ad 0x19c2714b478296) (w 0x230610388c09693 0x1452521ca4305ad 0x1fdc33245158492 0x2d2e148828f0f36)) (q (w 0x195a5a6c2910f35 0x2d3e20083eb07fa 0x199c1ff83ed0ea5 0x10043cd4b518eca) (w 0x1a7a5a9c7630cca 0x1d725aac76b097e 0xe525abc69d102a 0x10043254b59860a))) (q (q (w 0x196a5adc6e70db2 0x23342164b5d851e 0xfdc1f3874e919b 0x270a5b0c52d16bf) (w 0x10aa5b1c4b308f2 0x13a45b14b6588f2 0x8a61e0822896c7 0x11e425787c70415)) (q (w 0x1f1e27484eb027e 0x1fc21585c510dd 0x4fc23c87c7095e 0x13a427387110e2a) (w 0x1fc17a883a8b8b 0x13a4275838d071e 0x1cc03c818c9077 0x2da61e0873296cf)))) (q (q (q (w 0x2dae1f583fd0e9d 0x1fc04188710cc9 0x22be0a788ae96db 0xd0a5b7c2f50729) (w 0x254c57a8b7186d2 0x142c13c87010a5a 0x142c13c8701040e 0x2bd41f78ad296e7)) (q (w 0x2dde296866916eb 0x1c041478b73058e 0x1c025b9c50b04f2 0xb1c3278b798506) (w 0x14b42e6853707de 0x2dee285871f15ea 0x21845bec3e70cad 0x2dea5bfc52d15ea))) (q (q (w 0xd0a5b9c24516e6 0x1d9a5bdc36912a6 0x2b4c1f58b81877a 0x2e0e56983e70f02) (w 0x19641e088d90ca5 0xa0c1f58a6f07de 0x2e0c40f87010686 0x98457a852d0a16)) (q (w 0xda405d820916e6 0x199c148864e96e7 0xc341ca4b83942a 0x24644764b858132) (w 0x27625c3cb73048a 0x276628587011482 0x214c38e829b0d25 0x9145c389d89713))))))))) (q (q (q (q (q (q (q (q (w 0xef43c049d996e6 0xfb41f48767170f 0x9d40c887c501da 0x19a40238ad301ae) (w 0x2e2e1b4879f053a 0x2e3637385090ee5 0x2e3e32585090cb5 0x1d9a5c5c5371715)) (q (w 0x35c07683ed0782 0x1e4c46c873d15a6 0x17c28386690086 0xb6c3cf86e9053a) (w 0x2e2c15b82b50566 0x8244ec826116e6 0x261215ac3690176 0xd6602581ab06b2))) (q (q (w 0x1e041de83930ecd 0x6bc27d87ad001e 0x12c13885e90356 0x1fc3e3439386d2) (w 0x34c4db80e90f16 0x21040cf819b0f32 0xe4c0c887c505ce 0x141c33487930096)) (q (w 0x1a2c3cf86e9053a 0x8244ec826116e6 0x14dc1b482b50176 0xd5c007855e8727) (w 0xd6413680ed01d2 0xa7441b86690086 0xadc16d82d90f3e 0x9845b982b50726)))) (q (q (q (w 0xda405d820913b2 0x3c41e780dc856b 0x1f1431880dd81d2 0x20041b48043108e) (w 0x1e7c4eb82d90582 0x1e4405d820904c2 0x199c1b486e70a0e 0xad438082850506)) (q (w 0xad64ec8b730a16 0xb66355829b0f3d 0xa041c9c81f0e01 0x18c616c850b0d52) (w 0x18c41c9c2850725 0x276413082b505b2 0x142c05d820916e6 0x18c65ba852c856b))) (q (q (w 0x23b441bc28f16ed 0xfbc1a149858e3e 0x26de1b4852d0687 0x275e36785090e21) (w 0x143a4eccb8f051e 0x141c3304b73891e 0x141c38b46618c96 0x19841478b778d9e)) (q (w 0x2bd4296834316e6 0xa444eb434386d2 0x2c5437349d7971a 0x2dcc5878790962b) (w 0x9241a18b150a0e 0x1a6a124c2b504b6 0xf9c56942b587de 0x1eba587c3f70687))))) (q (q (q (q (w 0xda402f47af86d2 0x10261b4840880bf 0x1f52427c369109d 0xda408b47d586d2) (w 0x20be1b4882e822f 0x200242bc36910ad 0xda443a480186d2 0x25061b4894090eb)) (q (w 0x20c2497c369125d 0xda4486483186d2 0x17a61b485e8921b 0x2102494c3691251) (w 0xda44e5484186d2 0x12b61b484ac9397 0x216a512c3691449 0xda43e2485b86d2))) (q (q (w 0x2a2e1b48a8a8f8b 0x23ca49bc369126d 0xda42b148f386d2 0x2aee1b48aba8ac7) (w 0x23ba414c3691051 0xda403848ef86d2 0xda61b488e080e3 0x19aa470c3830f41)) (q (w 0x1b6a49ac93512b6 0x141c3c6495b8a0a 0x141c4ad478d8dc6 0x14dc115839c92b7) (w 0xf541ca4b8b8706 0x2e3e3f5842a971b 0x1b7a5c8c3fd0b99 0x19ba3c1c7830a0e)))) (q (q (q (w 0x250c4974b938a0e 0x1d7a5cac5370a66 0x1b9a5cbc6d90a0e 0x1b725ccc7910a0e) (w 0x2e325cdc7790a0e 0x19e25c6c07f05ea 0x205c3554b9d87de 0x2e861f785d0973f)) (q (w 0x19645d1caf50a5a 0x1e041fd8668974b 0x1d6c1fd8658974f 0x1cf424c868a9753) (w 0x2eb61e087649757 0x144a5d7c7df0db9 0x1f1c3cc42498492 0x2ece3b380851763))) (q (q (w 0xe4a5dac7af0829 0x250c02f4bb78a16 0x14dc1638a409287 0x1a0e5c986829483) (w 0x2e4e124890b0f39 0x1e2c09f847b1075 0x1dd41c183f30f42 0x9243ce88ed0a02)) (q (w 0x4265d381089773 0x1d9c12483c30f39 0x1f943ce4bb99772 0x1a2c5c98bb90492) (w 0x130c1c2874e9773 0x2d4c29886a71076 0x92423c828f051a 0x1d3a5ddc5210712)))))) (q (q (q (q (q (w 0x130c10382c71276 0x9e429886a70e02 0xa3c3328b53051a 0x142437285210492) (w 0xe24124871b0ee2 0x1e825dec0bb0ed2 0x1e525dfc38316d6 0x2efc3c388871776)) (q (w 0x2ef412482090e36 0x223c5de4bbb9772 0xf243bc4bbd9772 0x1de65dd84ff177a) (w 0x140442587e10cf9 0x1de612487790d0e 0x1df4425c3c70e71 0x120439b4bbb8492))) (q (q (w 0x1c345dd4bbd890a 0x19c23bcc7790176 0xffc3a74bbb84f2 0x2d3438d4bc187da) (w 0x2f163bc82491787 0x1c0c5e3c20709f9 0x2f261488279162a 0x1dfa506ca0d0dd5)) (q (w 0x2f143bc83c91612 0x2c2618383948ef3 0x1c4a5e2c4af0e31 0xa443444bcb8792) (w 0x100c1f7874e979b 0x1d8a5e8c665179f 0x9243be8bd3877a 0x100c5d04bd58ef2)))) (q (q (q (w 0xf245ea4ba18cb2 0xb1c2018b7a97af 0x1be45ecc815040e 0xa3413c865d0d42) (w 0xf0c3ad4bdb851e 0x1de45ea8bd717bb 0xa3c43086648ef3 0x1c6c3bc824917ab)) (q (w 0x92438d8b4d0492 0x1d643fb865a97af 0x19645d48bb497bf 0xc5c3f082d5059a) (w 0x164a5dac537081e 0x21843274be18fee 0x81c4334be38506 0x1e44447877290cf))) (q (q (w 0x291c3af4be58eca 0xa3c5f28bdf176a 0xf0c28084ff0176 0x1cbc523873a8ebf) (w 0xa441e583c30ebe 0x1d7e5dc877917ae 0x1c44387888f0e11 0xf0c1e5875f0e2e)) (q (w 0x1d7e5eb850109fe 0x14b23bcc2c71775 0x2ed6124888f96d6 0x1d3c5c2c3ff1709) (w 0xa1433287010c02 0x1dc428486e5053a 0x1d7c5da879b0492 0x11e45c74bb98492))))) (q (q (q (q (w 0x16043e1879509d2 0x2db43c388870416 0x92410484eb177e 0xe4404c866496db) (w 0x2c225c7c305053a 0x170c301852707aa 0x1f1c23c807f0856 0x2e3c3c388871626)) (q (w 0x1e6c10484e909ce 0xe0c5b687950492 0x2ee442582490ec6 0x1f1e124877d0ec6) (w 0x1a9c1f782990cc9 0x14b429588171356 0x1df41de87c6910f 0x100440a47c78492))) (q (q (w 0x2bd41f58ad29627 0x258a5c7c52d16db 0x1f1a4b1c4fd040e 0x12f4294490b9216) (w 0x1d7c1e48bae9773 0x1f1e48587c70a06 0x1e6a485c29d0cb9 0x1362443c249110e)) (q (w 0x14043ba8489062e 0xa645cf44d9884a 0x2e7e3cf88610cd2 0x2ee25ddc7df129d) (w 0x3641e94bbf87ee 0xadc4dd83e7070e 0x2eec29b82bd0582 0x29a42818861177e)))) (q (q (q (w 0xa0c33340d98a06 0x221c06c8b9e9777 0xfcc1c1883a81b3 0x221e1e187669077) (w 0x4fc23d87751076 0x1e743cf878b0a02 0x1d7c3e380d90492 0x14243ef86e481b3)) (q (w 0xc5c16a4b9f8492 0x1b9439c85070f1e 0x14dc3b182bd0782 0x1e6c5cf8771148e) (w 0x1b4a5cfc2490176 0xf043ea805f125a 0xaf416082bf0db2 0x29a42818a470a6e))) (q (q (w 0x1d7c06c8b9f0a06 0xe0c4b140d98f8e 0x1dd44618425119e 0x258e124879d0a02) (w 0xa74334812513ed 0x2ec4b18767067a 0x3643e3875f05a6 0x2dc24b1c2490f3a)) (q (w 0x105444dc89b07e2 0x29a629b82bf0faa 0xadc5cfc2850e01 0x258c1c980d8977f) (w 0x29a436c4bd78ebe 0x140c534c537057a 0x2f9629b896297bf 0x2f9415f87d513ed))))))) (q (q (q (q (q (q (w 0x258c05d8bdf0712 0x2f7e5eb875f0f8e 0x2f7c534c33d14d1 0x1f1c4b180d905a6) (w 0x258e5eb85030ebe 0x19a41a581250831 0x2ec403f8083072a 0xc5c3fc4bd795a6)) (q (w 0x230c05d8bd71142 0x9243ce85010eea 0x1e2c5d980d897af 0x20c5d84bb392c6) (w 0x2ecc5eb83f50cd2 0x3643e3875f0f16 0x2ec629b896392c6 0x2ec415f87d50829))) (q (q (w 0x1f563af87c712c6 0x1f541c9850314d1 0xb4c3e380d912c6 0x28043af40d98ebe) (w 0x92406c86870d16 0x2641ff803e81b3 0xbfe1c182fe807f 0x19a21c9c3ef0a59)) (q (w 0x8da3afc283126e 0xb1c1038273016a 0x5a413c8701016b 0x2ec3b885090dca) (w 0x92438d8b9301b2 0x130c56c874e8f8f 0x2d4c35387010a62 0xa3c14682790cca)))) (q (q (q (w 0x1f1c1c187d58f36 0x1f1e124871b0712 0x1e3c2828ac70fa9 0x1c6c3e382490712) (w 0x92438d82910492 0x9e405a86f68f8f 0x2ec4a7876d02d2 0x140427f8b9301b2)) (q (w 0x2d3c5a840b58f8e 0x81c11b476d8712 0x2b644dd4237858e 0x2d6c34785310986) (w 0xe2437386cd0c96 0xf243e347d58706 0x130c06b8b70926f 0xb1c103853104e6))) (q (q (w 0x164c35086f90802 0x9e43ea89370efe 0x140c5c9828f051a 0x2dc205ac0b50f8e) (w 0x109444e493787fa 0x2f2c3e349638916 0x1f1c5e58291016a 0x1f145e080f0816b)) (q (w 0x51c02381ab0322 0x1c0435381eb0132 0xa74142829b0cca 0x92406c8bb50f36) (w 0x5a40c347c7816a 0x2806578852c830f 0x140c5d783c90f8d 0x2d605a8b930f8e))))) (q (q (q (q (w 0x1c0435381eb1291 0x1d3a3e3c2850536 0x27c4ce49498986 0x1df405a8bd2933b) (w 0xef43be40b58492 0x1bac141864e94d3 0xfbc20189ba958f 0x2d4e1e480b495e3)) (q (w 0x2d6e38782910ec9 0x1c724d2c2911349 0x2dc24d2c9a5141a 0x35c0a381ed117a) (w 0x22f610382730812 0x1dfc35086f9058e 0xa4414682790cba 0x2d4c36e8713051e))) (q (q (w 0x2d42818b9301b2 0x1d9414286f4941b 0x1dcc14286f69763 0x2e4c5a98bae9767) (w 0x2d650680b50a06 0x35c2fd837915a5 0x48c0f6804301da 0x2e9c35587050812)) (q (w 0xa3c14682790cd2 0x19322fdc40f0e3e 0x2b1c506c28f04f2 0x14dc1638861158f) (w 0x17ee05a80d90bf6 0x24644d2c2091349 0x17ee2fd8b5391da 0x1c6a5c9c8cf0f39)))) (q (q (q (w 0x192a5d3c24917aa 0x140c367828f10c2 0x2e9e2fd80b5174e 0x2e9c58a85031785) (w 0x116a2fdc2490bf6 0x281a1b3c46106ce 0xa0c33244618786 0x14dc15b870110c2)) (q (w 0x4943324a078f3a 0x281c3cd87c7053a 0x2d4124879d01b2 0x1d7c38242498bf6) (w 0x230c0b482411586 0x9242fd80d9119e 0x2184141864a8ebf 0x1f7c29b82b70d9a))) (q (q (w 0xadc0f587ac8f8f 0xa74366868f0c96 0x1f1c37382850536 0x92428180d90fbe) (w 0x2d62fd80b50ebe 0x102206cc5f30811 0x92635587050236 0x2dc22fdc8550c51)) (q (w 0x14b43afcaf507de 0x1f1e147861d0f5b 0x2156274847d1365 0x17ea3eec48b0fb9) (w 0xdc02f49b3816a 0x2e9e01480d0940f 0xeb63ac83ad0e5d 0xeb41d283b90e61)))))) (q (q (q (q (q (w 0x1f4405a87c6875b 0x2ebc3e889b2975f 0x2ebc3e88628975f 0x24bc42b4baf816a) (w 0x1a9c06c8700976b 0x2f3c045828d04f2 0x2d431f828f0cca 0x2d365d7871b169a)) (q (w 0x17c27c84d506cd 0x266a5d7c169176a 0x1eb44ec499b8412 0x14a456b893693b3) (w 0x275e4ec89d695af 0x1c9c370815b0a79 0x6c00b84410aa2 0x5e40f184df0102))) (q (q (w 0x15842f0820b1532 0x77c2e385c30fc6 0x2e5c5cd878d0856 0x21cc4308463094e) (w 0x2e64330850f0a56 0x13a42758291051e 0x1e0c09f831f016a 0x275c4cd8b77118e)) (q (w 0x78e5a688d90d06 0x112c220c9ff16e1 0x1912275cae10a66 0x2bd4275453d973a) (w 0x23c47744eb8a1e 0x2d6c4cd89d70706 0x13ac5c1873b0772 0x1d4a2a8c29113ae)))) (q (q (q (w 0x21d420a837907d2 0x1dfc29b811f082e 0x3042758b830aa2 0xa444cd89d704f2) (w 0x13ae0f18985169a 0x1546287838715bd 0x1732330c95515b1 0xe422a8c55115ea)) (q (w 0x1a0e1c1808f061e 0x1a0c393c3b916b5 0x171439346839706 0x1c7433983970d06) (w 0xd341f48b708b8b 0x1c4c4428417082a 0x275c2a88b830b8a 0x26145a687191336))) (q (q (w 0x297c0f184eb0e12 0x13ae5b981e3930a 0x154631285090c69 0x17a2e2c11b00bd) (w 0x32c06880ad006a 0x1894283863a8d07 0x78c27588df0c77 0x1d3a0f1cb4d016a)) (q (w 0xee439c44eb8982 0x1d3c1c3839b062e 0x22c4fd47278986 0x1c9e393852a8f07) (w 0x2d2c3cd86a70ec6 0x1e3c38d8291051a 0x1b9428487710a0e 0x28ba3c6c1e3169a))))) (q (q (q (q (w 0x10524aac38316d6 0x14cc26a811716be 0x275e29989849337 0x1d3c1f4829d0cc9) (w 0x45c20b8415069a 0x266c3cd89d709aa 0x141c3c7878d0efa 0x2d431f8b4d0dca)) (q (w 0x190a0f1c1e3130a 0x2bc42c478d84ba 0x1e363c6851290b3 0xa0c0604985816a) (w 0x26143ef855093af 0xadc4eb4551816a 0x1fdc227861d0a6a 0x18da4ebc0b50fc2))) (q (q (w 0x28d41dc861d10c2 0x21542e387e31056 0x18b428789d70c66 0x154431c898511b2) (w 0x201412d88830c3e 0x154605a82450c4a 0x15443208bb71309 0x15464408513016a)) (q (w 0x154431d87df0f19 0x15460f18881016a 0x18ee093811500bd 0xc3c3c6c1550879) (w 0x5a4479818c90ab 0x26162a8879c9107 0x14b24ebc1e30fbe 0x25543b849d9979e)))) (q (q (q (w 0x15444eb86e50a12 0x27ee29b898492ab 0x1df414087270d4d 0x1b9428487711336) (w 0x1d8c05a863f13ae 0xadc380855112aa 0x1c9e0f1898513f6 0x1c9c3cd8bbf13f5)) (q (w 0x1c9e2a881e30f3a 0x2122479c16911e5 0x141c25448498156 0x78c2a887270f1e) (w 0x426147810883c7 0x1364254c3c50e79 0x109c08444d983c6 0x154618788948213))) (q (q (w 0x23b2393c0af0fd9 0x21cc3b341098212 0x190c14783bb0cd2 0x78c2808775016a) (w 0x2256123891c8f1f 0x28e226cc4d90f01 0x1c7a48ec68b048e 0x42626c840f0212)) (q (w 0x1e04148878f0f3d 0xefc205873c89b3 0x4fc3cf883b0ece 0x1dd446780af0522) (w 0x11d405a86430a02 0x24740f1878b09b2 0x1dd446780af0212 0x1c7c05a86430a02)))))))) (q (q (q (q (q (q (q (w 0x28e2084c79903c6 0x42426cc0af0486 0x2d432185010eea 0x922084c1e3119e) (w 0xa3c334828d04f2 0x42405a8643119e 0x20ca124c1e30e3e 0x1e3e121863b02d6)) (q (w 0x1dd405781090492 0x233c05a86430a02 0x9e4313410983c6 0x18a43e389b28493) (w 0x2c4c34f47c7816a 0xa3c14687730cb6 0x1d640f185010522 0x2832419c1e30a02))) (q (q (w 0x13f43ea8873040e 0xa3c14682791792 0x78c28183830522 0x2d5a41dc4250f8e) (w 0xa3c1468b5b1742 0x20ce21388331076 0x1c4436787270e1d 0x78c28185011066)) (q (w 0x2f6437b48338f8e 0x9e43b9865b0d3e 0x1c44148828f051a 0x78c0848501129e) (w 0x247657a869a9077 0x2f6c4aac3bb03c5 0x46c06449858212 0x266e204808b0052)))) (q (q (q (w 0x275e4d28b831712 0x20cc41d80af130a 0x2bc440a483b8f8e 0xa3458a864b0d1e) (w 0x78c281883b051e 0x20ec4aa87129077 0x100406c48339066 0x196c34f86f7011e)) (q (w 0x1404147828d04f2 0x1dca41dc1e3129e 0x140441d89858522 0x1f1c0f187a303c6) (w 0x1cbc43986528f47 0xa3c0f186ed078a 0x21cc32e483b8f8e 0x1f5436c49fb8eb6))) (q (q (w 0xa3413c89fb1076 0x1f1c0f18503051e 0x3623eac5210f46 0x26945c4808f16a2) (w 0xa3c5ad8b151706 0x78c28187d50522 0x2b3c33147d58f8e 0x17e423d81590ac2)) (q (w 0x224432f85e3046e 0x8de1478171141a 0x2554350899b0df1 0x78c1468279046e) (w 0x1b7211bc0af0212 0x78c28182370776 0x1f543d188330f8e 0x1e8e05789d6846f))))) (q (q (q (q (w 0x1c4428187270d9d 0x1c3a393c1e30a02 0x1f1c39387d58776 0x8de11b81e30e26) (w 0x14044a789190ded 0xb1c4a3852c8e4f 0x20ce29b8279051e 0x192c57881170829)) (q (w 0xa3c29984d51066 0x20ce08481e30a06 0x2dc241dc7c7046e 0xe1c08b841507ee) (w 0x14044c24117873a 0x1e8c58a494783c6 0x1354166853a8f47 0x20ec3d1894692ab))) (q (q (w 0x20ee3e381e30a06 0xb1c3758be31349 0xe741d084fb08ae 0x20ec38886cf015e) (w 0x140c28087c7046e 0x17ca11bc1e30212 0x9e439347c78806 0xb1c124472783c6)) (q (w 0x3c241dc5370493 0x1b62022c403008a 0x1b7450089478776 0x8dc0f185030fbe) (w 0x1f7c11b49858212 0xfc319499b8212 0x10243e288410b06 0x22a44168b7101a6)))) (q (q (q (w 0x189c30e86210c02 0xb4c142829d0536 0x18944c2803f8c82 0x2d40f182370a06) (w 0x1a7c08e890c8c03 0x2ecc14e829b0cb6 0x2bc51c49d78ee6 0x275c057878f13f7)) (q (w 0x140411b89850486 0x1b623c7c60103c6 0x11c078833d15ca 0x192c347811d0116) (w 0xb4c281829d0536 0x1e3c37381e3046e 0x26140f185030c02 0xd341f389ba8c03))) (q (q (w 0x18940958417082a 0x78c28180b51336 0x1b623c7c2370c02 0x4ac20a833d1136) (w 0x140c05a86250dce 0x8dc30082d303c6 0x189a11bc99b0f1e 0x9e430e8621117a)) (q (w 0x8dc30f828f051a 0x2d40848249016a 0x92608480b51266 0x11d425981411371) (w 0x13343b58a950d3e 0x2ebc1b387dd12d2 0x225411780ab09f2 0x5a4123810909d2)))))) (q (q (q (q (q (w 0x78c28082370cfa 0xb1c13c86f686cf 0x1404388876f06ce 0xd9e124810903c6) (w 0x102404587c70cf1 0x19c4103827301ae 0xa3413c86450cd6 0x8dc44a8673051e)) (q (w 0x18061248367015e 0x19cc11b87790211 0x2a123bcc601046e 0x25a44b7478f815e) (w 0xb3c14682790d22 0x91c08482cd058e 0x24fc38742cd82d2 0x8cc27d878f059a))) (q (q (w 0x18043bc824702d2 0x9240f18367015e 0x26ea124c1090fbe 0x1594198834b1142) (w 0xb3e18b803b0922 0x1b4c36e83c503c5 0x19bc05a8625059e 0x140c1b3c94f046e)) (q (w 0x1c42124c24903c6 0x140412487730522 0x2b0c5d9460183c6 0x19f412381690c02) (w 0x78c28080b50c6a 0x248a300c249046e 0xa44339824310b2 0x8dc05a861f0d12)))) (q (q (q (w 0x26ca3bcc6010492 0xee438747c78492 0x1e3c16687130e12 0x225411984fb111a) (w 0x18043e380af048e 0xfa119c77902d2 0xaf41208235015e 0x2d43bc81690466)) (q (w 0x1804124810903c6 0xfe0f1850306ce 0x115c08b82bd0f45 0xe841ce84fb12aa) (w 0x2d430f867d015e 0x4240f185030a02 0x1c4208bc03f046e 0x4240f185010e4e))) (q (q (w 0x229c0558bae8467 0x18d411982bd112a 0x4240f18501016a 0x20ec0844233822e) (w 0x1f7c05a8629016a 0x91c49841098212 0x5a41198109015e 0x20cc58a4109822e)) (q (w 0x1b3c05a8625007e 0x45e0f185030212 0x105c1a68a6b06c9 0x45c12c812b082a) (w 0x253c312866f059e 0x2d411b803f0212 0x1b8201fc1e30a06 0x140c01f88c3172a))))) (q (q (q (q (w 0xcb201fc1e309fe 0x1ae205ac0050026 0x1b22084c3ed07fe 0x3c208bca45134a) (w 0x1a32024c4030092 0x78e42e86af04f6 0x1a32119cbcd0cd9 0x8de42986c9052a)) (q (w 0x5ba124c2970f3d 0xfbc07541c5838a 0xb3e1478646859b 0xcb634682930c91) (w 0x8ba1b3c10f01d1 0x7161038271038a 0x1c0222bc8dd0ecd 0x43c2e2460184fa))) (q (q (w 0xd408d80c68b8b 0x31c087805e8dc3 0x1c9e017808b0dc2 0x7940a381650309) (w 0x1af2017c02f0e4e 0x9e4324472796ba 0x2d3c32c477984fa 0x32c037882e8f1f)) (q (w 0x1e8e05780cd819a 0x1f1e20e846b143d 0x2e421b3c0d306cd 0x125c19747dd87d6) (w 0x53c2224833860a 0xe943b144458916 0x91c10c43a5875e 0x5543c148538406)))) (q (q (q (w 0x1e041dd879c8f07 0x2176009839090b3 0x13f2446c1570435 0x35c166489b840a) (w 0x22f60488216859b 0x57c23448c3840a 0x23761f5893688d3 0x88a491c08b1681)) (q (w 0x54410d41bb8376 0x13ec48b82249263 0x544482491783ee 0xa5438086a7126f) (w 0x57c43b493f84fe 0x11244ce87d890ef 0x2bca4a7c15f08e2 0x2a4a4aac08d04ae))) (q (q (w 0x95c10b4969891a 0x261604889da92df 0x1a424cdc0310029 0x2dc24cec6a904fe) (w 0x2bb24d9c385170a 0x81410c49b98296 0x794571421984a6 0x275e0a5821c83cb)) (q (w 0x248a500c253168d 0x262a491c0d707de 0x262e23b84b306de 0x87251ac1451641) (w 0x2bcc5104a39828a 0x28e651c88789443 0xa5c51c808d0cb9 0x14ba51cc2530efe))))))) (q (q (q (q (q (q (w 0x2a4e2018a858986 0x1aac382892315a6 0x19a438f828d04f2 0x22c254ac71f051e) (w 0x57c56848039006 0x2b3e09989049587 0x23d242cc8590ecd 0x227a568c30502ae)) (q (w 0x2e3c42c4ad982ae 0x54413d86aa90b3 0x2344aa821d0e0a 0x24450e495584ae) (w 0x2bcc13e870495bf 0x2444aa866904ae 0x85c27d885c92ab 0x2162570c095043a))) (q (q (w 0x1c7c54a86cb12aa 0x25561dd876690b3 0x21644764a958f02 0x1c140a88a2895c7) (w 0x2b9614a827f0d56 0x1e7c54a8ae30d96 0x19a254ac71f10b2 0x95c14b8a21011a)) (q (w 0x2a543ce8ae30d96 0x216638f88590f3e 0x2a561e4895d0c65 0x165c2bf88251305) (w 0x165e0ef847905ae 0x2b9a4a9c953080d 0x2bd44a9498387de 0x155c2dd49538a5a)))) (q (q (q (w 0x2b8e26185cc8b77 0x2b9e101823b1511 0x2bb6101823b042d 0x2ee2578c0970c89) (w 0x25c3324b138806 0x1b9c11d86889683 0x87404b8666968f 0x52c0a8866a9697)) (q (w 0x2d5e0a58644969b 0x110a5aec14b0d0d 0x29f25afc2ef05e6 0xd40684b6b83b6) (w 0x286e50d890496e7 0x2dde0758043109d 0x1d4a5c2c097126d 0x940bb4b919276))) (q (q (w 0xbb41798428972b 0x2d3457889049733 0x2bd41f386b895e3 0xa3c5bf4b9b8a5a) (w 0x2e761fb8a8496ff 0x2dc25becb7d0a59 0x2ebe2968af507ce 0xdca5d9c4bd0d35)) (q (w 0x13225dbc0170b76 0x130435c4bb9832e 0x2f0614b8662977f 0x1a9c3808b411661) (w 0x28d25e1c2970d8e 0x2c402f4a3584a6 0x138c1a383728163 0x12040bb434789be))))) (q (q (q (q (w 0x22f611e88bc9793 0x120430f4bcd8d8e 0x93c5904bd38c7e 0x45e16981169643) (w 0x20e254ac40f1529 0xfc2e94839807e 0x24b6094892c8ba7 0x2a7a444c03f1111)) (q (w 0x13fc43e4a9f88e6 0x14f61ab853c90fb 0x21da234c50908d1 0x904441487788d6) (w 0x68602b81a09107 0x15925eac205141d 0x141c43b45658922 0x2bbe2578aee90ef))) (q (q (w 0x6824a7c507129d 0x2d3410a41a1867e 0x1b1a5ebc23d0406 0x2f66343863f1402) (w 0x8725edcac70c91 0x2341298b4d969a 0x2f8e0a2890497bf 0xbcc39284750859)) (q (w 0x3c4ba42f385da 0x2bc320472584da 0x15c42ed49758ee6 0x7400d84468ae3) (w 0x189c59886208037 0x2dc25f2c27f052a 0x2c225f3c2071276 0x5145084be98126)))) (q (q (q (w 0x2fb64d9831297d7 0x2cc25f7c09901e1 0xa545e14bf1812e 0x2ba61018ae89787) (w 0x2f0e13f82911785 0xf4a5f9c2050fb5 0x196a1d1c3a30fde 0x2dfc5cd47ef876a)) (q (w 0x140018a2697eb 0x14b2513c305065e 0x5141334bf791ba 0x80c11e88c897f3) (w 0x2fee14786c89193 0x1b0e36183170d79 0x2ff63268b571145 0x94c5fe808d13ad))) (q (q (w 0xa5c04b861c97fb 0x190455e8be517ff 0x9fc3384abd85a6 0xa5443d4be58d12) (w 0x2fea4cec99d10f7 0x2ddc0774bfb852e 0x286e4da8a1a96ef 0x184e39186130ff9)) (q (w 0x19a250dc1511435 0xa5c3fa86ab170a 0x25c4984c01852a 0x300e13f87009263) (w 0x23c660087f511e1 0x184a275c4eb0d4d 0x67c03d46138e86 0x2b54008800306ba)))))) (q (q (q (q (q (w 0x1ebc35c83f906f2 0x20b420480431276 0x8dc2fe8649040e 0x67e2908297148a) (w 0x148447887f515f5 0xfe43bf435d85a6 0x4f40b947af8cce 0x72426b48f188f2)) (q (w 0x300657a86b895f7 0x85a602c5e116d5 0x30025fcc21b17f2 0x2d843be4c018726) (w 0x1be415286dc96c3 0x265e4cb8ab8980f 0x1e7a55cc4990a1d 0x23ee3fa835d11f6))) (q (q (w 0x27244a980d71645 0x20dc3654953840a 0xe2447d8953106f 0x1c141ae879f0546) (w 0x2c8e3fa86e9054a 0x23ec4a987a90e09 0xd743cf83890546 0x81c5bd48fb8fea)) (q (w 0x9e42968af50e0a 0x1e7c15188fb0d96 0xd763fa8b2306ba 0x29a247dcb0f0f01) (w 0x113c4a149538786 0xb5416582c90a66 0xc6a4a1c5370a1e 0x26b2534c8c7100a)))) (q (q (q (w 0x2a424d6c8b11462 0x250c4d74a31812e 0x2adc3c84b0f8176 0xc445348789135a) (w 0x1b9c05d850f05aa 0x126413047918d12 0x2df2534c50f0a26 0x27c42cd4ab795ea)) (q (w 0xe8e1c383a28b37 0xd0a26bc43f09ad 0x24fa1a1c52d173a 0x5249fc2971682) (w 0x250a015c02b028e 0xeac34f49438176 0xeac32d49f1970a 0x27c614a829713e2))) (q (q (w 0x27c2591c3bd0cb9 0x25c10d49f19286 0x1c044f8893e9683 0x286c32349f184fe) (w 0x24fc4f8821f1462 0xa5c14a827f0e02 0x51412a8b4a93e3 0x1e461ae87909437)) (q (w 0x26ba4dfc9bf10ed 0x9f40fe8a1b0f22 0x1b9c587899d0e02 0x1e6c40389f10f36) (w 0xef435f49f193e2 0x250e4a181169437 0xa444a183ab0d79 0xb1c0cf8a1a8757))))) (q (q (q (q (w 0x45c14886c70756 0x16644d7419f93e2 0x7e43c843ab8176 0xc0c4cb45998dce) (w 0x24ec3a9802d06ee 0x81c163882d0812 0xeac2b589af0b32 0x67c3cd86c90cce)) (q (w 0x27c408b823717f6 0x17fc54d842a833f 0xf0439c43ab904a 0x16664ec819e8ad7) (w 0x297c22584550311 0x130c3a789ff0a66 0x21d40f680390a56 0x1a9c0a282050a6e))) (q (q (w 0x199413e87010526 0x6241d887708313 0x67c363859916c2 0x21844a941898ad6) (w 0x67c0c4828f0cca 0x67c43082288313 0x12643d58c008453 0x8a60cf81890452)) (q (w 0x2c5a22ac2550a25 0x125426445999736 0xcb62958af5065a 0xcb61968a370b31) (w 0xcb424c87ab14d1 0xcb616980bb1232 0xcb438084550ef1 0x6260cf81890452)))) (q (q (q (w 0xa3c5bf87ad1645 0x2d820c4c19f0312 0x67a114c19f077a 0x2ebc0cf432d8f5a) (w 0x10c4225849c8933 0xf3428785331136 0x6241c48499080e 0xcb4295852d15ea)) (q (w 0x297a218c19f0452 0x8a6114843111b2 0x67c1148bf51435 0x11e42cd82d68453) (w 0x198c32f89bd03be 0x9f440b8ab70c8a 0x6241ae87011312 0xcb40cf852b094e))) (q (q (w 0x178c2cb865e8863 0x191c4de88170cc6 0xa3c1468b7f0c8a 0xcb42188229010a) (w 0x67c0c4852b094e 0x1ac075418986ba 0xf0c0c4406b81de 0xa5c13f864c8313)) (q (w 0xa4c1468648833f 0x8a4167868c8453 0xb3e14786628453 0xcb63228ae70c8d) (w 0xd7629784030e95 0x10c63488ae70ce1 0x1e7c14a89310d55 0x2e1a24cc189040a)))))))))) (q (q (q (q (q (w 0x126624c88610312 0x1e7c14983430d55 0x62424c8669052e 0x1e7a1a1c189170e) (w 0xd0c382827f0f52 0x21845c343438312 0xa3c33482d311da 0x6260c483430d96)) (q (w 0x1a9c1a1c2950f35 0x12760a58a108933 0x19aa2cbcaa7046d 0x12642cb8689052a) (w 0x6243fb87628933 0x2a9c33d45978932 0x1aea2ccc52d0802 0x165c2cc828d0fee))) (q (q (w 0x1a722cbc1890932 0x62424c85970fee 0xffc1f68b708933 0x126414986648b2f) (w 0x15dc3f045998d4e 0x115411445778a1e 0x1a7222ac5990932 0xa4c33545998526)) (q (w 0x115624c84550c8a 0x62424cc88f0ec5 0x178e1f586788b37 0x1b1a3c8c93f0f35) (w 0x1e463cd87910522 0x7b454b459b8b36 0x12bc3ae47a980b2 0x9540a28aaa8f57)))) (q (q (q (w 0xb4c5ad81890d76 0x1d9433d859b08aa 0x9545f547ad8312 0x20b44d08700905b) (w 0x1922416c6c9146e 0xec435f8bed052e 0x115451b85770d7a 0x115441685690b36)) (q (w 0x522b4c59b0f5a 0x23ba2bbc04711c6 0x1eb63d680991366 0x2e0a416c3ed15b5) (w 0x15a62b482d30f5a 0x2bc23d6c2970c89 0x11543d6819701be 0x15a411985690d12))) (q (q (w 0x15a62b486891806 0x28dc3d6c28f0d75 0x18040c48ba30cb2 0x2fdc0c48ba30cb2) (w 0x11562cd856908aa 0x19ec57a85e30a59 0x11560c4856908aa 0x6243b282950d39)) (q (w 0x191c0a587da8ad3 0x267414a8297040a 0x2fca2cdc2370ad2 0xa4c33385e38296) (w 0x166c3548569133a 0x8e41174569846e 0x18ec42c459b8406 0xa2437547db8252))))) (q (q (w 0x267438e869310c3 0x23be55182709137 0x24c4101889b058e 0x24fe3fb8b2b0406) (w 0x19ca4a1c2a51415 0x265e38a8693027a 0x1432478c1d911e1 0x11e42e187f316c6)) (w 0x133b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(11,1188989885655154697),(13,13208400238713586335751),(19,1459212463857270853),(21,7231902892548345176204),(23,55617339989819574537363606),(31,974901),(34,9334975827192111595665),(36,1139523416405287060),(42,14610172612439680614406),(46,102816283893919),(47,11678236816),(49,1441187619047350281),(52,129661463554701342867070988),(53,990878240020267153),(56,869295893890916489),(68,207993875130472238561800372230),(80,11437512780695071825939),(84,10256777031044749778962),(88,968374536876777616),(90,1044949476249747621),(96,16711630906),(102,6789226075723727552660),(108,66497819985342022083092628),(110,6862909458232288379020),(132,995412627718119476),(139,138550948823105),(154,2256054939973788867966351809606704656081112894124824084486),(155,119988322805682997972582406),(176,108203030288100962167349295),(177,10847144912193109418018),(182,131403854708903),(195,8560329682882506653865),(196,5704785945),(197,8560118005452542083217),(207,102265051390017),(208,4219248810406530769808042983989393),(209,8744639491584524714120),(218,108203214755541699262816303),(220,828749752879448200),(221,93696104951668803683893295),(225,131403519107230),(226,8486358060652280864936),(241,102266662387777),(242,6899870508621260685452),(264,7121271974851029213238),(268,102816485286041),(272,1396149973036613654),(276,98967590502465),(281,1135006073418686504),(283,138550546104385),(292,139654888693789),(341,11437512782895236112425),(342,11437512782895235981337),(343,1121502421899878560),(346,9335047908976412041260),(353,842274297670394025),(358,9335038892430503157908),(359,85769423691829),(360,864796144299327633),(362,1148536115768508568),(364,139654889570357),(366,15495773989154304360496),(376,15237830327094399754299),(377,13135108667724278554660),(382,1648378493627318318),(383,968391031631978653),(384,1062976521022054601),(393,123709354033309),(394,179226167279687),(396,14362935495),(397,15436677319),(398,15436792007),(406,6752323568275110035484),(413,15053020595190753755202),(414,8154023897059201384501),(416,106115691405456),(417,1135043453592805421),(419,7464758664006427647793953608433680),(428,7563957798874498990237),(429,9334975845334053494932),(430,1139540462727831664),(434,114912656949392),(435,6899798442230055862412),(436,869297544769118365),(441,12396644407632368042000),(446,140203705983159),(447,123159329734800),(453,107598235323379625314517013),(457,16980336797),(463,68625756520431550696725227137252343846),(465,8117553798961385881752),(466,136353669718103),(469,126035128867289459990429732),(470,117661972889697),(516,842273747243344016),(517,127008023060630),(518,1693419988264558633),(527,13134563722822712401961),(528,13134568226422339739683),(536,6863013053661456990248),(538,13134590746069945851940),(540,8707903660212067082409),(544,124259244015794),(546,8523427186985137283208),(554,65975060070425),(555,9371774751293637337172),(556,8560329705973257519272),(560,116561655308313),(564,108202661339699891323461673),(586,136904567070889),(588,139104864895060),(590,101167217844381),(593,124826092412250233525387314),(596,139651399491681),(598,8523265057399155925136),(600,65305546110558776927524043133746167844),(617,8449514108801221181593),(619,16040444007),(620,968380035038970009),(629,9150652539580336504876),(632,12953542768),(634,15385134061506068627506),(650,136904768413865),(670,9335119975916029411356),(671,1947311891209171793384306588647430),(672,1787965338231652358),(673,421969742677092895998300686406304982515728),(674,14794766178158820032578),(675,3481959),(676,15089787958356128956422),(677,4464621029227231617069),(678,3481897),(679,3547447),(680,125908377288857),(682,3252489),(683,3350793),(684,14462598659850004201478),(685,3481969),(686,10293634499191645536262),(687,8707732492637753811089),(688,3547433),(689,97318457319579),(690,8523364146487770816665),(691,3350807),(692,1135001675439284249),(693,1117002666804420633),(695,3252517),(696,3006759),(699,623986161593759264404499759240),(700,257507548283359593711190442004),(701,3187055),(703,3416373),(705,435807185773673309542933856309),(706,3383607),(709,136904701681848),(711,3350845),(712,279798025256529416402686427142),(713,117108458356764),(715,14832803997),(716,954857684640210973),(717,869299193969549478),(718,299617156988159718045254025248),(719,3219821),(721,3252549),(722,886458763938104537795170590761),(723,3252551),(727,14499618272979467206722),(728,14610298737421724516418),(729,455615133428830169469295992983),(730,139650862653469),(733,2760969),(734,102258474131485),(736,1117018063188656233),(737,3449189),(738,95668317429913),(740,13245271212161739063344),(742,119860459208768),(744,119860996178004),(745,1396149973036736534),(748,16040427691),(753,959369537115201693),(754,990909029164671124),(755,15237560108916392214578),(756,7121285482900595490973),(757,1026913082406707240),(760,3088753),(761,8117346601489669456017),(765,1135012669414613016),(766,140200283398314),(767,3416445),(768,102262634979357),(770,990912328638914717),(771,864774699459715136),(774,206716307038249),(777,529870376669163829950157144080),(778,564532698138107373520033136656),(792,17047724189),(797,106114550341785),(811,119860458913820),(816,66196437098680154139631764),(828,119860459012136),(833,64986551989824697889136788),(845,119860459044908),(860,119860459110452),(865,7416487432919978786868),(872,106115154485412),(875,869297544165146778),(880,55616823408919120069165201),(886,1040449724912951449),(889,869291496448434329),(894,13577312604388730216457),(896,12483231802),(902,123158725329017),(914,472949618783115371928746107025),(915,963869286773473345),(918,140203706032315),(928,117661167190137),(931,13208900205893397577807),(933,14631403632),(935,136354073247864),(937,138553096503420),(939,1121502422235496612),(943,16980353181),(948,123159664853113),(950,121510330073116),(956,98966516015163),(961,8449491586404232405128),(966,1062975421309026477),(967,1139532212229275676),(968,138555109081153),(976,1031445275242807497),(977,7932928714643803938964),(978,117657945710689),(979,123159665246329),(980,837764649789399185),(981,8412670129459619012692),(982,954862082686722077),(983,9298154421375527026716),(984,71333670855769177309012108),(985,4464580470439084851220),(986,3088741),(987,139104060448981),(988,262470492037476332791580999686),(989,7010591510957521100953),(990,8449478082752980951085),(991,3547457),(992,120410953269398),(993,3481957),(994,106114550341789),(995,13134644787066249257001),(996,255035295425001064963810598944),(997,3383655),(998,136904768413877),(999,869299193835290793),(1000,16711606425),(1001,120960977641620),(1002,954868682239778880),(1003,1711489362825265260),(1004,886458763938104537794700689430),(1005,1144009973669503121),(1006,1139532216055365696),(1007,17114341559),(1008,14430150854),(1009,3547445),(1010,139651399491609),(1011,1026919682362179621),(1012,886400735498763035597200613417),(1013,2072685),(1014,14430150806),(1015,963856087063429145),(1016,1071983720276500646),(1017,3449209),(1018,2089023),(1019,16980287645),(1020,139651399745657),(1021,107598382910851808959569961),(1022,2150158270771006118235229424582662),(1023,500914421643819640010762882085025894088710),(1024,140200686117008),(1025,255046175757377596626382954532),(1026,16711999717),(1027,16711606453),(1028,8560158545546373832840),(1029,833265447134494760),(1030,833265447134036008),(1031,136904567234744),(1032,136902688047273),(1033,833258850064269364),(1034,139103590645933),(1035,16980418733),(1036,797230050293841964),(1037,7121258459103539544200),(1038,1693419988264558693),(1039,17114341563),(1040,125357278396474),(1041,138550947717149),(1042,3416421),(1043,3023205),(1044,106114751733918),(1045,11363649243207575085076),(1046,8080633273820288024716),(1047,6789226075724264423568),(1048,12819243169),(1049,8449568162993812086920),(1050,869295345141883030),(1051,139654956744769),(1052,1396149973036736550),(1053,9408663719890926346264),(1054,8781695141208057897161),(1055,1387138925356941332),(1056,106114751766686),(1057,1040449725517078678),(1058,88521357598816),(1059,140203236270255),(1060,9408668240540568117401),(1061,1117002666804518937),(1062,9335097462319832539309),(1063,842270997658943632),(1064,102816283836479),(1065,100617462030489),(1066,1062975421309165741),(1067,7010587004609315938448),(1068,139653010686105),(1069,1148524020201005216),(1070,117112082571412),(1071,136902688022697),(1072,864793391425650733),(1073,7859033637662579933320),(1074,136902687924377),(1075,1148520721666203798),(1076,193138595433891996649931333648),(1077,869299194036609193),(1078,842274297670262934),(1079,120960709206164),(1080,1139528917520195732),(1081,1139528917520195737),(1082,140200551866512),(1083,13208364209366676987945),(1084,1135030262943187009),(1085,138550947881005),(1086,544994935452770340),(1087,8707908163813708046537),(1088,16711688345),(1089,70126220802705890684903560),(1090,725165861937872960),(1091,139652204797977),(1092,25691703047370651400871958),(1093,107599010140683813456879657),(1094,125906229543060),(1095,139104865656952),(1096,206718655995932),(1097,1044952225028817049),(1098,8523251546599669833878),(1099,124259244089522),(1100,120960977641668),(1101,138551351525548),(1102,1044961022799683753),(1103,1040457422299799716),(1104,14698602694),(1105,102816686710948),(1106,7121298991500185829529),(1107,869299193029795985),(1108,106115422937242),(1109,89464311009554755215458312),(1110,89464311135655545251635236),(1111,8523427187535362990246),(1112,11437445230550093021225),(1113,1040457422434017446),(1114,7932928714643804045465),(1115,1044961022799585444),(1116,119859250946199),(1117,12483649703),(1118,100617462104217),(1119,8707903660214080315556),(1120,7932955738440927092889),(1121,102816686710937),(1122,8117436673482216865932),(1123,16711983305),(1124,968378385771700377),(1125,107598567396306945705582628),(1126,10957834409676634619940),(1127,139650191532151),(1128,1031423832416952468),(1129,1031430429688086697),(1130,136904768495797),(1131,206716307046455),(1132,16711999689),(1133,959369537316626589),(1134,16980353237),(1135,16711491737),(1136,1031445275377049801),(1137,1135024217307611309),(1138,1693493110082838632),(1139,136904768495769),(1140,7859195782094451409044),(1141,139652272201852),(1142,139654889734197),(1143,1148522371134931116),(1144,10920981453922304860198),(1145,8523265057399088947353),(1146,959374484917485716),(1147,139652809531549),(1148,139650056855581),(1149,139654957080672),(1150,139646097760297),(1151,11437512780696078565398),(1152,32644797613767974040444964),(1153,1148524020201087152),(1154,102816485245076),(1155,16711688373),(1156,139654688415796),(1157,1008892086827352117),(1158,7121285486199130292377),(1159,869294245227561108),(1160,959377233696555156),(1161,869299194036592809),(1162,1121495824360308884),(1163,11437949698034016698423),(1164,17114292407),(1165,567041524507777975106390261784),(1166,139102852055084),(1167,13872960416274486919209),(1168,111225344855148633400934441),(1169,9335038892431375573145),(1170,62870636635070971071570060),(1171,17114341520),(1172,97318390276254),(1173,7932928714642595979400),(1174,123708548259985),(1175,140200551833744),(1176,99517749108893),(1177,1148518520494489624),(1178,1026915284315185189),(1179,102816485318804),(1180,121510733471942),(1181,986392784549593245),(1182,7416419872882147139732),(1183,1148535015250239645),(1184,9408708767438448345232),(1185,11437445232199628939305),(1186,9298154428528259072029),(1187,954863184681639990),(1188,9335169524311380041848),(1189,106114684551231),(1190,774704906203734060),(1191,886458767811997358318883889193),(1192,5030515483991470279207996773105816),(1193,136354474926105),(1194,139652204798049),(1195,17114259615),(1196,11437445230550093045801),(1197,117659958960231),(1198,123155503849557),(1199,1711498158918287452),(1200,106115422715932),(1201,127008962683049),(1202,102265051390005),(1203,1148524020402372778),(1204,1121523314298626201),(1205,89464348038150891455676424),(1206,17114316911),(1207,1121495824964198548),(1208,106115691372688),(1209,118210789040281),(1210,9297983254902872915992),(1211,117657945710677),(1212,106115154411564),(1213,6862981524623493202060),(1214,89464237222574612355031048),(1215,1062946280693858461),(1216,990887036516016281),(1217,9335038892430503157900),(1218,101167217877145),(1219,797232803100295327),(1220,102266125385793),(1221,111225344823623436009480237),(1222,2292179711696774707165239630397465),(1223,111225344855152482161369129),(1224,1144051206966386752),(1225,12752158772),(1226,9298280537558256238664),(1227,8412580083309285474341),(1228,1135009369000779805),(1229,7416473913328426713228),(1230,15532703507747539623977),(1231,1135044003617357896),(1233,702597279286370332),(1234,138551351525429),(1235,89464679944432381115793433),(1236,139650460254333),(1237,9335169524312118607992),(1238,31133566412665653045903401),(1240,136904701452472),(1241,14295916701),(1242,136901480063140),(1243,16980213917),(1244,6789221573774440579100),(1245,119860459126838),(1247,13209017231312645709865),(1248,13577952118284865044528),(1249,107598382910851810972770345),(1250,13134568225872584024105),(1251,31133566412661804620914708),(1252,104466155479194),(1253,869295895434600608),(1254,14228635732),(1255,14227767359),(1256,17113669695),(1257,954865387664212033),(1258,105564995911839),(1259,101167217844372),(1261,101167217877140),(1262,10920972448372451778596),(1263,10921269685947455553572),(1264,1657386792259280944),(1265,74960485181075215837495444),(1266,106115154485396),(1267,108203214755541697383677987),(1268,1657386792527921231),(1269,864785694038827049),(1270,7261870238004513334668136271986729),(1271,819754096349077556),(1273,106115624075313),(1274,1139541012483276844),(1275,990908476992716921),(1276,1148524020133961894),(1277,968375087236645017),(1278,1135023662652399641),(1280,12148088985),(1281,125907034890421),(1282,1008905832333312028),(1283,905319193217540233),(1284,13577600837514064396392),(1286,102265050898485),(1287,1031425481885761709),(1288,101167217803421),(1289,386269332112014665571836854288),(1290,138551350435869),(1291,954868682508107835),(1292,98964436025403),(1294,125906430894228),(1295,107599010100150317097525289),(1296,828761847171620929),(1297,89464348038150891925479432),(1298,9408960980014106779808),(1299,1044961021927170246),(1300,959369537115160729),(1301,1769950941131726854),(1302,4169428086949006385193),(1303,14765695186),(1305,100066363900055),(1306,815246651652546713),(1307,1121499123700572329),(1308,76170591592311111440662593),(1309,16711688375),(1310,17114341535),(1311,25994561772653001140486150),(1312,1148554807063535741),(1313,279807698175818435469571915808),(1314,102266662002753),(1315,16980386005),(1316,120960574709908),(1317,1040457421292904614),(1318,8449568153646822359188),(1319,119860459159610),(1320,990909029164490905),(1321,16711590041),(1322,3991987215448883082573285674564727771005902864),(1323,1022615545308111231649531183145),(1324,11843318662559813140528),(1325,15238159079417609338921),(1326,107900798693555476030062617),(1327,2089190),(1328,963875879078330393),(1329,136904768495785),(1330,13134590743870720876589),(1331,13134644792563942072356),(1333,869295894494970001),(1334,869295894494945425),(1335,17114644673),(1336,1049464070926041191),(1337,16711688361),(1338,2393604140929220610521119094079558),(1339,11806353092076257017881),(1340,16980484301),(1341,16980410540),(1342,111225344864159682825420845),(1343,111225344864155832655675433),(1344,136904701313193),(1345,117112082866329),(1346,139102986543277),(1347,120960709206212),(1348,828761849185280169),(1349,7121271975400248189085),(1350,15235514581),(1351,7822284272946888998961),(1352,136901480063124),(1353,139101979648157),(1354,116558434082913),(1356,89464680070535919931039782),(1357,1711436585126092892),(1358,940942028867007175288410570820),(1359,31133566426172603503026198),(1360,136901345747092),(1362,32644797613767974376046633),(1364,905332389907071057),(1366,98967590248507),(1367,138550546104379),(1368,864776898751234107),(1369,950360688593019028),(1370,720662262378037393),(1372,16711753897),(1373,1148524020201029789),(1374,1135033010379825176),(1375,14430027955),(1376,14020088513050473963612),(1377,89464680079549716725309476),(1378,1040457421293019305),(1379,105565599793205),(1380,114912388489360),(1381,1031441426750709908),(1382,855786745484402861),(1383,102816485113893),(1384,1031441426146566292),(1385,17047437516),(1386,990887036516016276),(1387,16980476117),(1388,1040457422299799733),(1390,2924855),(1391,125906430894233),(1392,117110337872025),(1393,9335119974268373672000),(1394,9371905355681153130561),(1395,100617462063273),(1396,8449568153097066619037),(1397,1031445275242553492),(1398,100617462030484),(1399,127244054745455832122859556),(1401,102816686710932),(1402,2072781),(1403,136904701288617),(1404,117112082866333),(1405,16040902827),(1406,107599010140684363212816420),(1407,125357748199465),(1408,810740300292562984),(1409,126459139391593),(1410,126450884452393),(1411,1135012671294603304),(1412,120960574890132),(1413,1008898681950707761),(1414,1008905280966885441),(1416,1135043453861503001),(1417,139103590523037),(1418,1135012671427887157),(1420,900825484295143449),(1421,954862083559202868),(1422,66800973817955370804969525),(1423,1116976278525452373),(1424,869294244891959449),(1426,89464348029142592689324040),(1427,1121502422839500976),(1428,11437949708475619008550),(1429,959372835784401053),(1430,869294245496037524),(1431,11437445230550092947478),(1432,1031427131153162388),(1433,193140408490507962174721302534),(1434,100617461899412),(1435,101167217803417),(1436,1787968636095430665),(1437,968391031027835033),(1438,7121298997547969519769),(1439,959372835650158745),(1440,99517749035165),(1441,990891435434942618),(1442,1693419987928916023),(1443,9297992278594801811496),(1444,111225344864159679268397065),(1446,828761847170957352),(1447,139103053717532),(1448,1135028610454421532),(1449,138551351500853),(1450,9335119972063175688236),(1451,815242252732661788),(1452,1031445275242733716),(1453,1135023667215499317),(1454,1116992224464142376),(1455,13208400242012188368963),(1456,139104864895072),(1458,107598567396306946577735716),(1459,8560230603689764896913),(1460,1008916274136915993),(1461,111225344864159682825560109),(1462,139654957080789),(1463,120960574455877),(1464,1786060),(1465,6789163015433339699345),(1466,139654957080733),(1467,66497819962824023946248340),(1468,102262634881053),(1471,139103320940597),(1472,139652204601369),(1473,138551351279669),(1476,138551351410741),(1477,1148536116775166135),(1478,117104230047765),(1479,17047724245),(1480,76169853763090456987803772),(1481,139654621216887),(1482,89464347903039054343880729),(1483,1035944474742546516),(1484,1603340847951945795),(1487,102262970974261),(1488,1139532215987372060),(1489,139102449279060),(1490,139102448680988),(1491,828750302635262097),(1492,9335047913369357680668),(1493,1144051210186719272),(1494,1135023662652006425),(1496,1135023666812846133),(1497,9335119980317432447020),(1498,9408663734191557648528),(1499,29017208385604196849811465),(1500,130307430383661),(1501,1134992876326314037),(1502,109959283810345),(1503,8744788135111843749940),(1504,85770296492097),(1505,1117018610058854465),(1506,864759855247564864),(1507,124258908332215),(1508,89464975272481545563455496),(1509,1008911877767954457),(1510,9150409317158549913652),(1511,1139547059998924920),(1512,1139547059998621724),(1513,9150341748867803717656),(1514,1031427131354554541),(1515,824258247879131176),(1516,1116958681775538200),(1517,864793395117391900),(1518,1008922872884494361),(1519,6678482549341814095912),(1520,139102516117532),(1521,842272647731814548),(1522,1135009371953569832),(1523,918838790139076765),(1524,120960574890137),(1526,15101239453),(1527,990909026748571788),(1528,1031427131153162397),(1529,959369537115160733),(1531,2072789),(1532,614076294640320210781328310420),(1533,138550545227805),(1534,6678482547136415465500),(1535,6678405983748223410200),(1538,126941380519149862096740397),(1539,8264979114614571147327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c2d0857b05f9 0x132619f84c88af7 0x20722d0c03f0a19 0x1f7429649a1807e) (w 0x21dc26d88ac8fbb 0x1c2446c8716935f 0x1d9c0c486428e2f 0x276625e8b70937b)) (q (w 0x2bf24f8c58b14bd 0x64436b49ff88ea 0x2fcc30e46d78f8a 0x286e1c18a2e9417) (w 0x28c61388afb0a69 0x16e2534c43f14bd 0x12ac2934a978b46 0x74c3fe44ab8a36))) (q (q (w 0xc84216451b83c2 0x4fc20e89c71156 0x16043e1854d08fa 0x11cc5ca43219056) (w 0x7f415685429547 0x11f446688aa8a87 0x173223ec41d05f2 0x7840bb48ab8982)) (q (w 0x2a9e5f68b82919b 0x2aae01f85010d79 0x2ade364828b0c91 0x2ade55b89651775) (w 0x28ca44ec4971139 0xb2429b4a338186 0x88c07a80a895b7 0x49c1a040a9844e)))) (q (q (q (w 0x22fa578c2eb05c6 0x6f40ca48bf884a 0xcf41fa870e961f 0xffc1f685cc962f) (w 0x22c56a833d0e1e 0x171456d88589647 0xa6c3498b23023e 0x10ba42cc71d134a)) (q (w 0x17bc4128bc516de 0xf0c387803f0a1a 0x2f2a56dc47b027e 0x1c3c04c8adb162e) (w 0x1c7442c86290786 0x2b6e4c08b8890b3 0x2c5c2078629110a 0x22ac21e4b178e3a))) (q (q (w 0xf0c553870e9157 0xe0c5654aa7962e 0x1c44384808f162f 0xf241d783c50c52) (w 0x2a9c38983bb0e1e 0xe4242cc8590e2a 0x1c24553c383060e 0x26c1d783c50e22)) (q (w 0x175a42cc8590d62 0x21643ea45d79672 0x1c7c48c86ce8fab 0x2c8e36b80ec90b3) (w 0x1e4a59cc04717dd 0xaec414479394be 0x87252fc2eb05ca 0x79c1714b4b813a))))) (q (q (q (q (w 0x2dee102896696c7 0x263a5bec00500f5 0xf5c2934b85896e 0xa8c11243d78a3a) (w 0x2e56048821a970f 0x6ba5cdc00b1059 0x1f1436b819101c6 0x2e7612c8af0835f)) (q (w 0xbac17281ef0681 0x2eee07086d6975f 0x63e01d8259031d 0x18ea5e2c14703c9) (w 0xec057892b106a 0x15c62b882fc9257 0xb945e5c1f10681 0x138a5f5c25915e2))) (q (q (w 0x944b54bed88ea 0xd461a8836492d7 0x1e4a1b2c95105cd 0x10fc24f458b8b16) (w 0xc6e21f831a893f 0xc7224dc43f0935 0x10943c9431d887e 0x112e2258792884b)) (q (w 0x1e4a226c44d0f25 0x116c3c9445d88ba 0x117e22f879288b7 0x1e4a0b7c43f02dd) (w 0x12343c944898912 0x12462488792891b 0x1e4a247c48f0f25 0x121c3c9448b8916)))) (q (q (q (w 0x113e2278792890f 0x1e4a0b4c1690f25 0x13543c9445388a6 0x1146228879289ab) (w 0x1e4a18bc3170f25 0x5ac3c9416782ce 0x2016402879282d7 0x1e4a421c8430f25)) (q (w 0x227c3c948b39166 0x10e621c8792913f 0x1e4a46cc8d90f25 0x12b43c943018602) (w 0x116622c8792895b 0x1e4a4a8ca810f25 0x20f43c949b19362 0x29be21f8a6e907b))) (q (q (w 0x1e4a423c8470f25 0x2bdc3c94a4b9496 0x2bde21f8b029503 0x1e4a581c43f1609) (w 0x102c3c948af915e 0x220e44187928817 0x1e4a2b2c5650f25 0x22543c9496392c6)) (q (w 0x61e0c38792912b 0x1e4a582c43f172d 0x1bb43c947f18fe2 0x23ce47987928ddb) (w 0x712222c4450f25 0x2b643c941c5887e 0x2b16562879295b3 0x1e4a518c43f1461)))))) (q (q (q (q (q (w 0x25a43c948bf917e 0x10fe21f8afa8f27 0x1f224b4c7f51485 0x137a521c1fd054a) (w 0x68402f4afb83b2 0x6cc3d8819104de 0x34c072884106b2 0x1ec61a68357008e)) (q (w 0x279a3d5c7ab0ec1 0xfcc54349e7862a 0x1094243843a87e7 0x14dc4968800972f) (w 0x2fbe40f8718925b 0xfbc3a54bf58dfe 0x131c42085769803 0x2641878013000e))) (q (q (w 0x300e1028756898f 0x30261fe83eb0e95 0x21025facbf50f31 0x2ebe5d78af1022a) (w 0x6d459280210a91 0xc543e5854d0b52 0x294051857d0b02 0x222441f89c70af2)) (q (w 0x10740fc803f010a 0x19459941b582be 0x3d44568b25036e 0x7e401f822712b2) (w 0x14ac3cb488982be 0xe2c25385e70a46 0x15cc2ba8825138a 0x1d2430b85891112)))) (q (q (q (w 0x82421387e7007e 0x1a14581841d03f2 0x154c2cf84ba8bcf 0xd2427a80170a46) (w 0x66403285870942 0x2714216838b10ee 0x151c4568b251112 0x185c2f3854d0f86)) (q (w 0x109c3f3803f0e92 0x2c0c20e81f90412 0x2a2032c68502be 0x22b407a81b70aba) (w 0x1f2c2b0895908d2 0x8c2df85c70b0a 0x2a7c17c847d085a 0x57c20e81f9007e))) (q (q (w 0x1d2430b808100ca 0x2c0c10484270fce 0x153444440238d0a 0xc842be85810b0a) (w 0x1d2430b8023107e 0x2c0c10484270fce 0xf040da40238d0a 0x1d2430b8b030046)) (q (w 0x82421387e70d0a 0x3e403a805e8047 0x2aea032c2e5037e 0x21ba0dfc2d31032) (w 0x115431e4321812a 0x142c12d825f0e32 0x2e121a4c51302e2 0x2fdc3bf438b86d6))))) (q (q (q (q (w 0x11a612d8950885b 0x6d223ec8170d41 0x128646c81b59606 0x18dc53788d916d1) (w 0x10b43c087130eb6 0xa3425dc7131102 0x1a8454989b689eb 0x1576147865c8a47)) (q (w 0x1dfc25d84f50a46 0x13d6055805e8977 0x22141ad82cd16e1 0x20fc03f80870cba) (w 0xb3616987df0dba 0x3ac2f980d51281 0x22141ad8b7107de 0x1a8403f80870cba))) (q (q (w 0x1be40fd82810416 0xb3616987e3059a 0xb3401f85f90a19 0x1e0431b84810eb6) (w 0xb3625d877d0efe 0x4fc09d847d0eed 0xb363bd877f059a 0xd6e1418af10df1)) (q (w 0x197223ec97105d1 0xd6e12c86f306b6 0xd6c4148a3d0f01 0x2f7431b82cd0cfe) (w 0xb9a166c4bb0efa 0x2ce059810101f2 0xd6e3bf84c3136d 0x157225dc2a31461)))) (q (q (q (w 0x148e389852f0ebe 0xa3432e835b0d41 0xb342918713051e 0x215a166c42d0efe) (w 0x13ec31d81270572 0x148e1f5852c86b7 0x52c04e830711d1 0x18dc1e1870d0eb6)) (q (w 0x167e12689d68abb 0x6aa2f3c2cd0d7e 0x25743ad46f39176 0x1afc126855c8e1b) (w 0x24435f455d859a 0x179c2ae87e7859a 0x179e149865c8abb 0x7560ea82a705ad))) (q (q (w 0x1dfc0c48bf70eb5 0x18dc2ae871310af 0x94c3f389d68abb 0x15762ae82cd0d7e) (w 0x99c0c488db0eb5 0x1dfa45dc2d30c6e 0x109c4a0c19714f6 0x13f446e8a8c92a3)) (q (w 0x28f613d86f892b3 0x814546c0911119 0x1ddc16686bf153f 0x1d6c0c4863712a2) (w 0x23744374b03947a 0xb3435f80950efe 0x24fc45d47a78f4e 0x28f428580bb0bce))))))) (q (q (q (q (q (q (w 0x157458182cd0d7e 0x179c54686368bcf 0xb3435f8a3d040a 0x179e3c089510eee) (w 0x20563bf88dd1029 0x2d1436e820312b1 0x1da41c188150eee 0x18dc0c4875b0ef6)) (q (w 0x1afc3bf85e70d42 0x24459a4769859a 0x247c28186dd0eff 0x1afc2ae867f0ed2) (w 0x1f9c59a4769859a 0x18da40ac2cd0d7e 0x22ee3ad81890fce 0x1afc2f386a1126e))) (q (q (w 0xc406445e7859a 0xb5c1128103013e 0x179c37c8c0703fa 0x1efc2f685851176) (w 0x157458587690bf2 0x18dc40a86dd0a06 0x2e522aec75b0312 0x10b42ae45e782a2)) (q (w 0xefc3d3875a8abb 0x18da2aec55d0e66 0x276a2aec55d10ae 0x1f9c50e47698fce) (w 0x1e9e16686bf049e 0x25023f3c19714f5 0x1e9e2ae87130f4e 0x93c3d387690d41)))) (q (q (q (w 0xb3435f855d0e26 0x1576216875b12ba 0x1df23b4ca5d1195 0xb3435f855d120e) (w 0xb3452986be8f4f 0x1e9c38981890c6e 0xb363ad855d0efa 0xb322aec17108a9)) (q (w 0xc6c3f042cd885a 0x1e9e14b865c885b 0x24da16ec4cd05b9 0x9fc3808815813a) (w 0x1c4c43c82cd0e26 0xb34290851304a2 0x66c2ec48578a16 0xadc5bd82e30a6a))) (q (q (w 0x1c4a2ecc2511806 0x215c3ad8189120e 0x81414480c090af 0x2440a882170d42) (w 0x215c31b8257059a 0x215c31b8257166e 0x6740698b228183 0x2c8a42bc5e91082)) (q (w 0x10c09080f10e4a 0x1a82392c65d0682 0xcca45dc2cd0536 0x2cf248fc353069a) (w 0xec441493784b2 0xa2437c48838922 0x254609384ac9283 0x259c17081bd0325))))) (q (q (q (q (w 0x81415b8885049e 0x21e437c865d0e26 0xb342908289053e 0x1e0445d86bf0d42) (w 0x25660938800910b 0x22da4aec12716e5 0x1fcc2864967892e 0x2a3618b839a947b)) (q (w 0x1afa581c0d300bd 0x2502599c8bb0436 0x1a845028b33040a 0xa7c16688bb0d7e) (w 0x18da4a0c6a1059a 0x1afc060888512a6 0x2a5c1b949539176 0x1dda1a2c345004e))) (q (q (w 0x841a289ff02ae 0x20942ad8179170a 0x17e42f785f50ac2 0x2cac36e85030a1a) (w 0xf2c24089530eb6 0x250409986a103b2 0x1df444286370cfe 0xb3445d86bf0182)) (q (w 0x21e432e87130ef6 0x1a841668521053e 0x22ec35f89410296 0x15a629085688d43) (w 0xb3243cc27f0df1 0xa5c16647a78f4e 0x22ee14882cc910b 0x22ec35f8bf310f1)))) (q (q (q (w 0x1e9c16681890eb6 0x1e9c0a28b0c8f4f 0x28e23d3c6a1059a 0xb343d386370a42) (w 0x1e9c45d86be8f4f 0x81c1638a308f4f 0x1ac42780ea90f3 0x2cb406f8a0480d7)) (q (w 0x213e35087a70e26 0x213c4a0c2850d7d 0x165c59c484f859a 0x1c4c0f585830eb6) (w 0x2f124a9c2cd0d42 0x1a843e286d701c6 0x1a845028b2c9473 0x254c157877c940b))) (q (q (w 0x1be451c8a050d7e 0x1c4c0f580df109e 0x242c157c6a10f4e 0xadc3c0484f859a) (w 0x213c35f824d05c6 0x1e9c38986a103d6 0x1f3e0f587ce8f4f 0xb343d3828b0df1)) (q (w 0x1972157c2af0cba 0x16cc41a47a78516 0x11f20b2c63b02ca 0x25c4171447d806a) (w 0x213e13f82cc8b67 0x1c36060870d0ef9 0x1c34485c24f1309 0x2504350884f0e26)))))) (q (q (q (q (q (w 0x66c2f4470d859a 0x1be440f87808337 0x221438945e98e1a 0x2cc4586484f8bd2) (w 0x213c32e808b059a 0x18dc350870d0df2 0x1d6c2f487130312 0x1ccc023899a910b)) (q (w 0x10a409982f505f2 0x17fc29384ed16ca 0x22c157867f104a 0x1c4c0c486370d42) (w 0x1dec257875b0bd2 0xdf436e42f9859a 0x17bc26f88d7099a 0x1ddc25782f90bbe))) (q (q (w 0x1be4427865d110a 0x1c4c58587810e1a 0xabc33f877b0902 0x1afa17cc2cd0bd2) (w 0x6441388291040a 0x21d4023836700be 0xf8c32e808b0be6 0x1e0435082f907aa)) (q (w 0x18dc166870d0df2 0x1d6c2f487130312 0x1df40608b0c85f3 0xb342f4871305f2) (w 0x1be40a88bf285f3 0x1afc14b865d04fe 0xbe435082cd1176 0x19742cb82f886fb)))) (q (q (q (w 0x9c22cbc2cd053a 0x6bc26381910bca 0x215c59c81110f8a 0x165c42b8725098f) (w 0xa1432e86f90132 0x1a841668521053a 0x165e1be871305f2 0xbe42cb88150d7d)) (q (w 0x26c3d345e98d42 0x1be42cb86bf05f2 0x257a31bc2cd0bd2 0xc3c2f2843d07aa) (w 0xb7c471430f89f2 0xf5432e85e51672 0x1ddc25785270516 0x148410d821d061e))) (q (q (w 0x17fc2f486f90a3e 0x1b74281840d0bde 0x1c4c350863713ca 0x3043be82f906fa) (w 0x19fc16685970d7e 0x165c35f8151055e 0x28ba060c77b0d42 0x2a3c3b042af9366)) (q (w 0xb7e5348754859b 0xbe6257841d14e9 0x142c12d84550e15 0x144412f862f02e2) (w 0x3021bec2df091e 0x1952247c3b916fe 0x123c39f828f0fee 0x1c2c16f88d90e56))))) (q (q (q (q (w 0xa443a8448f84ba 0x144c12e870b091e 0x165e16f88d8891f 0x18bc2cb83b50e55) (w 0x2bf43a845e9891e 0xe4432a82f510e2 0x2094415807f0106 0x18bc2d685ab0fc6)) (q (w 0x1d241c186d5091e 0x1d1409f850f08c6 0xb7c2f48743100a 0x1d422d5c37d0cee) (w 0xc4c1f98655053a 0xf1c19380c105ea 0xe0c28784630b56 0x1cac012836106be))) (q (q (w 0x18bc1be86770b2e 0x9142f48743091e 0xf0439f43138a26 0x123c317872b0626) (w 0x2e2c3a143138b2e 0x144c1048261076a 0x1cfc46c872b0eaa 0xb7c189870b0312)) (q (w 0xc4e247862f06fa 0x77c385812b05cd 0xa8c3a489e103a2 0x27c05786d50ba6) (w 0x16143a18383073a 0x14342fa855b0bda 0x1cfc01f83130e9a 0xf141d983bf0182)))) (q (q (q (w 0x1d341e5862f090a 0xf143a643278626 0x52445f437d8626 0x12bc3db875087e7) (w 0xefc39f83f30e8a 0x278425381db0d32 0x14342fa855b13d2 0xc9c33b82df007e)) (q (w 0x1d2423f837d0182 0x1bc20edc3130e9a 0x1d443aa8285103e 0x1c2c1be80c10f6e) (w 0x28f42f041db83b6 0x11fc01f89e9064f 0x129c189874d0e92 0xefc3a641db83b6))) (q (q (w 0x76c39f831306fb 0x22841818b7083b7 0x18bc16f83170aca 0x291c39f870b0312) (w 0x1d0c49681db0e56 0x1cfc1e183a90c5e 0xc4c3a68755148e 0x11721f9c1db0e56)) (q (w 0xe0c5464485862e 0x165e2f884dc891f 0x1d0c39f83070ac9 0x18bc16f83af0776) (w 0x1d341f980c10792 0xfce0ed872b0626 0x302180c4bd0601 0x2dc22d5c3e70776)))))))) (q (q (q (q (q (q (q (w 0x77c5f645ad87d6 0x17d42ad87490bd3 0xd7c01f847b0a1a 0x17c61f9867706c6) (w 0x30231bcbf70e7d 0xfec0604125824a 0x48e09180c087f7 0x30208fc11f0181)) (q (w 0xdd406043f587ea 0xfde1fb80c086eb 0x3021fcc3f90181 0xdec06043f187e2) (w 0xde61bc80c086f7 0x302095c12b0181 0xf9c06043e587ca 0xfa61f480c087cf))) (q (q (w 0x30208cc1190181 0x4b406041138226 0x4a609480c0825b 0x30220cc4190181) (w 0x105406044138826 0x30620b80c0882b 0x10121bfc40f06fd 0x103c2034405881e)) (q (w 0x4c62078130880f 0x2ea2097c40f025d 0x9a455b440f91ba 0x197602c87da882f) (w 0x24aa120c24114bd 0x9644ae467f8486 0x1afe0b88bde8d43 0x59236ec17117f9)))) (q (q (q (w 0x11cc4b5416584b2 0x20fc12186d488e7 0x284c095808705d6 0xeec1e183fb0c5e) (w 0x205c2978745027e 0x129c0e881d90d32 0x1f8c2ad84dd09c6 0x120428685f90bea)) (q (w 0x144027836306be 0xce419b833500a6 0xfcc33b8637007e 0x1062043c3130e9a) (w 0x21c3a443f38256 0xe0c42e821c810f 0x184c39f8095049e 0xf241d783bb0c5e))) (q (q (w 0xcd40298051009e 0x2dc2378c339066e 0x1c361fb86f987ce 0x1adc37887138a5a) (w 0x123446a46f1810e 0x1adc378874d0e4b 0x23643a64087810e 0x1cce46e8b088de3)) (q (w 0x19dc34c82531511 0xd8c1af85e916d6 0x8f43d1475b88ea 0x17843f98b450daa) (w 0x1d2418087450eb6 0xea4309838716e2 0x14c028804f09f6 0x1bc419c8337066a))))) (q (q (q (q (w 0x21c38581890c5e 0xea454686128eb7 0xcd40298051009e 0x1d6c3788339066e) (w 0x18ba3adcbf70e7e 0x2fdc39f81890122 0x1d6e3ad80870e16 0x1bc43ad85f10d6d)) (q (w 0x2dc2043c0870e16 0x228404386150602 0x1bc41d48613062e 0x14c0288335066e) (w 0x21e31b8339009e 0x21c39583c50e25 0x18de529862e8be3 0x1cfc0ed86b70782))) (q (q (w 0x1cac57a852d0b5a 0x6243174087810e 0x17c43a645ad8e16 0x1ada043c2df010e) (w 0xfdc29745f1920e 0x1d6e0e784d68de3 0x41420a83f50ca9 0xd7c4b441058206)) (q (w 0x1dc209477786c6 0xf945b8477b882a 0x1dec3c0c3f10efb 0x14cc08081cf00be) (w 0x1d541c1839d0a6e 0xd841af82f88203 0xbe6043875106c6 0x1d321cec32709b9)))) (q (q (q (w 0x21fa2d0c3130b42 0x18543d1c489084a 0x14402784a7095e 0xce419b833500a6) (w 0x1cac16f80870ea2 0x165c2d047a783b6 0x18522cbc36306be 0x120423a867712c6)) (q (w 0xb7c3a687a70b2e 0x14c028804f0626 0x168619c8337066a 0x11fc33b8a810e99) (w 0x1adc56c872b0906 0x125433b46158b42 0x1854236846f0e9a 0x1caa30ac5a10d6e))) (q (q (w 0x11dc232874d11b2 0x11de30a874508ea 0x77c08287770ea9 0x19dc529870b0c5e) (w 0x168435b8a81120e 0xe72082c74908ee 0x1d0c1b1835f0a02 0x1d2425784770202)) (q (w 0x1c2a1cec0870ea2 0x256c17c4615920e 0xe743a68807020a 0x168435b81010e8a) (w 0x1852082c74908ee 0x1f2c2ee89e103be 0x256c33b815f0892 0x201c24a88050daa)))))) (q (q (q (q (q (w 0x168435b836306c2 0x1b4060436188ee 0x10fc29c8801025a 0x1a640a981ad0366) (w 0x278425384b703a2 0x1d441b1835f09ba 0x1adc1938749010e 0x1d0c28084770b42)) (q (w 0x40408283610e9a 0xecc39543278e92 0x1adc1938ad9073b 0xd843a687430b42) (w 0x1d543a48101020a 0x10dc24b839c864f 0x77c34c867702a6 0x13744f084a7096e))) (q (q (w 0x17d43e5855b0e8e 0xc9c385850d0bda 0x168435b836306be 0x1d343a1850108ee) (w 0x1d24080810506c2 0x1372080c0870ea2 0xd8c1af84af08ea 0x1caa082c0870ea2)) (q (w 0xc9e0808305078a 0xf243098b3b0c5d 0x14c028804f075e 0x40419c8337066a) (w 0x5b2193c32706bf 0x121441e85650dda 0xebc1e486130c5e 0xcd40298051009e)))) (q (q (q (w 0x10940808339066e 0x1cac18282df0912 0x5b619386b703b6 0x11d42cb835f0d6d) (w 0x1d140438751095e 0x1caa0b6c74902da 0x4040b683c5060e 0x1d3418985f082db)) (q (w 0x1f3436a41db82da 0x1adc2828509091a 0x26c55343278626 0x76c38582970caa) (w 0x14402783270c26 0xce419b833500a6 0xc4c35b80870ea2 0x1d22043c16d0e9a))) (q (q (w 0xe420edc46b05f2 0x1adc18282f9813a 0xe0c0b6874d0626 0xc9c0ed8744864f) (w 0x1adc42f8677091e 0x21c0b6874d0626 0x21c1d88742810f 0xc4c35b86370202)) (q (w 0x18ba043c16d0e9a 0x1adc0808a53078e 0x1cac0b6874d0626 0x95c2d64087810e) (w 0x1adc043873f04a2 0xdea080c5130626 0x17c50383310776 0x21c39f840b015a))))) (q (q (q (q (w 0x73418b81010e9a 0x12244598425107a 0x21c1d4873e82db 0x4043a6816d0e86) (w 0x21c1e1873e82db 0x4043a6816d0c5e 0x1cfc080837c82db 0x5b60b6872b010e)) (q (w 0xc5c4b98b450da9 0xefc309862f0e56 0x14402783a90786 0xce419b833500a6) (w 0x17843f980870e7e 0x1d340b68745020a 0x13e16f87490202 0x1461bd812d0181))) (q (q (w 0x14e31081890d25 0x13f2043c27f0c4d 0x2a2c4e5410187a2 0x5b602d8986820b) (w 0x1f44289825d0d9d 0x76e0958414839b 0x164216fc04f10d1 0x13c02a4313809e)) (q (w 0xc9e02785b080ab 0x152219ac04f0ab1 0x13c19d4337809e 0xcee02785ae8673) (w 0x12c21afc04f0a89 0x13c3fe4361809e 0xdf60278a5486c7 0x150a1cec04f0f71)))) (q (q (q (w 0x13c28d43b1809e 0x6d602781b487a3 0x128221fc04f1111 0xfdc2e6404f809e) (w 0x12863ee870e88ef 0x12c61da87e10d3d 0x1432282c4030ba1 0x26e435645098bea)) (q (w 0x9c2d183268a37 0x1c145ea86aa8a87 0x1d9c24787748a8b 0xedc1e180bb0ff2) (w 0x156620687988a93 0x1e822a4c60d0a91 0x102a2c8c38507ca 0x165e46780af09fe))) (q (q (w 0x1686467823d13f5 0x14043ba85970951 0x224a254c5490c86 0x1834286831708c6) (w 0xebc39e87670eea 0x190c25483c50776 0x2e4c2ac44a98a92 0x93c06545598a16)) (q (w 0x4ac26c4597812a 0x1b2c2d087748b5b 0x20ba2d0c03f0a02 0x4a4101823d015e) (w 0x14042d086cb0eea 0xfd452845a1807e 0x168428645af860a 0x152432184a90ab2))))))) (q (q (q (q (q (q (w 0xf9c2e844a991fa 0x1ae06b806a8a93 0x158a207c40f0a59 0x17a2acc831159a) (w 0xd540c881a300de 0x17442ac81b30356 0x5445a1804701a6 0x81404b806b15aa)) (q (w 0xa4429687648347 0x1d9a1aac7c50e1e 0x1aec13883550592 0xa3c5d243558346) (w 0xcca2acc70f16b6 0x14ac3b24333891a 0x16c60e3805e8b43 0x1bd22f8c4b910f9))) (q (q (w 0x2bd42a4460d84fe 0x2fe434e45498a5a 0x814169850b052a 0x9fc37a82910d76) (w 0x14141aa8ad48c27 0x1d94136826b01ae 0x374072852c86ab 0x1d9407f804706aa)) (q (w 0x52c13340ff8c26 0x1aec1358af30436 0x1a7413d828d0dea 0x3fe28582d301fe) (w 0x9fc1aacba30ec9 0xb1c3b345058dea 0x2fe230ac5050c27 0x3a2317c50b05a6)))) (q (q (q (w 0x1d9c43a80430236 0x141410280970c5e 0x2e8c5ad45058c2a 0x141616985050d76) (w 0x141413b80590325 0x1d7458985d08327 0x1d84166810b0b3a 0x1a7414a8765081e)) (q (w 0x18cc07f80e70346 0x140c15182d301be 0x1742073c0d70db2 0x35c14a8765008a) (w 0x64c07385c5011a 0x1a72022c059040a 0x11610280451262 0x1742073c8750a6d))) (q (q (w 0x2d9207fc76515ea 0x139c276881d0f6a 0x12bc57786030a4e 0x464096805e8327) (w 0xf9c52c8a768347 0x3fc2d0852d094e 0xa8c29984cd0eca 0x85412b86330a6e)) (q (w 0x1c3c0ef820502a2 0x1d8c51b867b0bb2 0x28dc33d8479052e 0x25c32c85d90e1e) (w 0x1d8c10281510436 0xa5c3b242778ec2 0x196413b875d102e 0x1c3c0a8821b012e))))) (q (q (q (q (w 0x9de10287630bb2 0x139e15b82970e1d 0x205c5f887650cb2 0x86454a45058a6e) (w 0x41c2ce81df0cf6 0x1d9407f852d07ce 0x1d7428182a309ce 0xadc38782770a0a)) (q (w 0x1d8429b82c70db2 0x116022865881ff 0xadc163870f01fe 0x3fe13b853710ea) (w 0x1d9a13bc3e70a59 0xc5c49c40ff81fe 0x41611c810489cf 0x14ca19fc33f0989))) (q (q (w 0x3fc306450589ae 0x4740d382ea8b3b 0xf420d3c24f1642 0x211c43b87ff099e) (w 0x1f1409283d707ba 0x1c84126867b13ee 0x1d9c3ae84750c22 0x167438781050db2)) (q (w 0x1bd428f852707aa 0x21021e8c76101fe 0xf4442d8abb0222 0x1f2c2ff855b055a) (w 0x17b42f785f50b0a 0x41436c85030a1a 0x167438780ff0dea 0x1d9c3ae876108ea)))) (q (q (q (w 0xa2c32c43d18176 0x3fc37a83d1099f 0x18ec15f8b6287a3 0xf44319824f10b6) (w 0xf462ce870f0ece 0x544301ca11099d 0x1c3c1e8876304a2 0xf4607f86f50b3a)) (q (w 0x3fc37a82510c05 0x3fc37a8a1702a6 0x934387460387a2 0x19641268a108c1b) (w 0x185613f828b0e1e 0xf544fb82db1399 0x196429381a71422 0x9fc14585ff0e1e))) (q (q (w 0x185433d840d0bde 0x3fc37a851f0a06 0x1d84301876302a6 0x1b4450b41a787a2) (w 0xf440a981a70db2 0x1c3a0d3c0ff0dea 0x242c38743d184fa 0xf42301ca9504fa)) (q (w 0x95c4c243d184a2 0xafc418897a8c2b 0x7d40d5462f944a 0x1c3c16881950aba) (w 0x14dc299862f039e 0x26d410e80090ece 0x18cc3b180ff02a2 0x185407f86f507a2)))))) (q (q (q (q (q (w 0x1d945d186590ec6 0xf9c32c8603034e 0x130c2e8852d1746 0x3fc37a81a70eca) (w 0x22fa0fac52b034f 0x11b433d875d028a 0x16c21e8c48108ea 0x140c36c40fb81f6)) (q (w 0x1d9a2d8c2390a1a 0x234462460392ae 0x49408e8a948c2b 0x1bd4175828b0cb2) (w 0x69c1e885b101fe 0x1b622d8c1f50eca 0x16c442088d70c06 0x18522d8c1a707a2))) (q (q (w 0x1f144fb8b21034a 0x93c4fb41a583ce 0x10d43ae460385d6 0x1d9a30ac13302a6) (w 0x18540d681c90a6a 0x1c8401e806906c6 0x5440d9403d8c22 0x4943e282db007a)) (q (w 0xf632c811d0c66 0xab401e8abb0ecd 0x4741eb83dd0c66 0xaac0d28603024a) (w 0x16142fb81a707a2 0x149c1ea88250bda 0x196408286d90a06 0x16c42f785ff0516)))) (q (q (q (w 0x1bd40fa87650a3e 0x3ec175403d81fe 0x1f3c0f58a6d035a 0xf433d8145049a) (w 0x1bd40d3828b0cb2 0x1d840fa876501fe 0x1bd40fa8765142e 0x9fc3b2403d81fe)) (q (w 0x3fc37a81a70a56 0x79c3e284ce80d3 0x3ec55d84ce81f7 0x1a43878251144a) (w 0x3fc37a852b0eca 0x1d9c01e8763034e 0x210440082e2807b 0x10f2034c119025a))) (q (q (w 0x1d5c4ed84f90022 0x1eac50b815304a2 0x3fc37a852b0eca 0x10f207dc03d094e) (w 0x1eac082c425001a 0x46601e84a70366 0x46608c81ef124d 0x4640d2c1530f55)) (q (w 0x1bd413f870f0ece 0xf208cc03d01fe 0x13e446941a5834a 0x3414b843d0e1e) (w 0x183450841c98cb2 0x7240d941f584fe 0x196414b870f03d6 0x296c2f641c983ea))))) (q (q (q (q (w 0x72433d840d0ece 0xf425387610f56 0x140c07f86f503fa 0x69408c80fb0ec6) (w 0x167438740fb8db2 0x8e450787aa81ff 0xf407d820301fe 0xf601e84a70b42)) (q (w 0x1a741448a7b0ec9 0xf453d40fb807a 0xc941a240ff8eca 0x5e421784e50dfa) (w 0x2094259813d03b2 0x17e42f785e10ac2 0x46623a850d133a 0x3ec37a86131399))) (q (q (w 0xdbc1b6857a834b 0x137c4ee841f085e 0x17842b0882509ca 0x267408c85f90bde) (w 0x140c23a84b311ae 0x72651681d9027a 0x14dc43a82930089 0x1c3a022c03d0d3a)) (q (w 0x20a2022c045103e 0x81417182e500ba 0x1143b341f5849a 0x11607d86f5034a) (w 0x166432c829506a9 0x1a7207dc03d0d3a 0x1bd20d2c03d0512 0x1143b181a50bb2)))) (q (q (q (w 0x3fc3b380fb0e1e 0x3fe1a680c0808b 0x9c20d2c2031091 0xf5420c42ad8682) (w 0xd1604b89e4864b 0x1121aac8070ec5 0x1121b1c763092a 0xf463b18251101e)) (q (w 0x15cc2c289cf0445 0x7f41e8872f1546 0xf434e81d9160a 0x1d8c128858b02be) (w 0xd8c33d8761008a 0x228a1b1c3550db2 0x9441b186f502ae 0x18ca1b1c0450ec6))) (q (q (w 0x114128836315be 0x144c3b143638ec6 0x1f2c1be822087a3 0x13cc0ff85950b0a) (w 0x21d43e48a7700c2 0x42c237815f0546 0x2ca2085c2051462 0x1d642b985850fea)) (q (w 0x1cbc18d83b51546 0xf4166815f118e 0x11424a867b0ece 0x18cc1b183550db2) (w 0x20143b183d104ae 0x2b7a022c0450ec6 0xa5438741ff849e 0x139c1d28758859b))))))))) (q (q (q (q (q (q (q (q (w 0xf1439743558a16 0x2bd42e8835506c7 0x1d9a1aac0450a5a 0x1d9414486f5103e) (w 0xb3401e869d06aa 0xf434e83550eca 0xf414f869c86ab 0x1d941aa854886fb)) (q (w 0x103a1bec65906fa 0x207c37a43d181be 0x1d9401e869d0512 0xb341aa837d07a2) (w 0xf443b2803d0d3a 0x17a01ec35506fa 0xf43b342cd8246 0x1c3a01ec76714de))) (q (q (w 0x274c01ec03d01f6 0xd5649c83a281f7 0x14b21bec52d0f3d 0x144c3ce43a391f6) (w 0x62438f824d0786 0x1e621e8ca010c86 0x2db43cf440f968a 0x19a45b68248892b)) (q (w 0x9261e887670136 0x2f8c35582950929 0x1e7a24ac3d10ece 0x12543828b6d04fe) (w 0x1c7c1e887670492 0xdf613f837c8493 0x1d9c2da85e30cd1 0x1c14296879f07a2)))) (q (q (q (w 0x92638f824906fa 0x9341bec14b1695 0x9261e887670492 0x23321e8c11f0831) (w 0xfc47f40218042 0x22a402786e8892b 0x220432182830e0a 0x186c09f83b90e7a)) (q (w 0xf3c1f388170f16 0x2dd43348af515a6 0x13e484879f0a5a 0x133e3458bab14c5) (w 0x133c5c7804f0ecd 0x1b2a027c79f063e 0x94437481d9154a 0x1e2c2898a3b0f32))) (q (q (w 0xc7c26788c711b2 0x14ac253804f0d56 0x6bc173404f8f3e 0x1ec4569419b8336) (w 0x3c07444cf81ae 0x1b5c0cd83410086 0xef41fc419b899e 0x2b4c1de83e88a93)) (q (w 0x3a404586430a92 0xd044bf8275033a 0x23dc3b3819b0abe 0x190a0cdc4cf0dae) (w 0x23dc3b3808b077a 0x66c1ab8ad307d2 0xd5c56983cd0cc2 0x66e26786d70336))))) (q (q (q (q (w 0x2b4c26184c71701 0x1f1432180d70566 0x47436b8125035e 0x6760cd885715aa) (w 0x6441a7807b00bd 0x3c1ac80030366 0x6be02580ed01a6 0x2b4c06b80471645)) (q (w 0x215c0ce8bbb035e 0x13c39e419b8336 0x6761e18642809f 0xe720d7c63b01a1) (w 0x149c276842905f6 0x2872159c4ab0842 0x169c4f34341812e 0x294051805505be))) (q (q (w 0xe7617e84e086b3 0xb64382819b0cd1 0xb662908285053a 0xadc0f78aad0e01) (w 0xf3617582e51002 0x84635682110c95 0x216a263c1511695 0x77451144cf80d2)) (q (w 0x157e21284368a93 0x187a2bdc14f12cd 0x16664068629049a 0x2cf20f4c1e90c75) (w 0x236c33d459d849e 0x18ca2d0c6710c8a 0x1f5432745b19416 0x180e04c861c8bef)))) (q (q (q (w 0x198c35288570dfd 0x2d5c048890e8c1b 0x17945a046118c8a 0x184e04d800b001a) (w 0x1d2a30ac2910f2d 0x125230dc3f707ce 0x12142058159013e 0x18de1f2874a8c5f)) (q (w 0x19563b087f70cc5 0xd72330c75b0a6d 0x62431e892313ea 0xb3c35287f70ec2) (w 0xb3e30a82790dfe 0x3021aec37b0831 0x19de094861586f6 0x17a167c28d059d))) (q (q (w 0x18da34cc129108a 0x90c05c463787e2 0x1cc06880c910de 0x15e1ca8ac900ae) (w 0x91c0c2816508f9 0x30c1c883ac80e7 0x220c12382e90256 0x4c44a80af11e6)) (q (w 0x616256897109f6 0xeb6093824701a1 0xeb21d3c3a70ec5 0x61a0c2c185001e) (w 0x23cc12381850306 0x1ce0b488f300e6 0x91c35084f50195 0x7a40b241858c76)))))) (q (q (q (q (q (w 0x25c411a41658482 0x594123817d006a 0x20d431d80cf030f 0xe9a1d6c247046b) (w 0x5943b880130722 0x9041d680c306b6 0x2bc11a40c39476 0x31a061c2470186)) (q (w 0x8d612388350c76 0x91c00782c30309 0x1b1c3328b7902ca 0x6160b8816516ba) (w 0x20a449b82bd0f39 0x1ce401d82350156 0x61404581850186 0xd6e1238810830b))) (q (q (w 0x30c12389030e79 0x2ac414818506b6 0x30e0b2800f046a 0x30c0b281830a29) (w 0x4ac06840c3830a 0x5940a7849a8307 0x53e03980c30a16 0x1a84195834d06fd)) (q (w 0xe920c2cbe90306 0x4ac49e435b8a16 0x3c0c2875906b6 0x1dd20c2c31d0026) (w 0x19fc0c2431d875e 0x30c0b28247029e 0x8b4453407380e6 0x53e414805f031a)))) (q (q (q (w 0x53a0c2c2bb0f75 0x91c00782350156 0x3e039880902ca 0x3c1dd812b0481) (w 0x31423e400f8186 0x3c0bf8247030e 0x17b4286400f82ca 0x1a7a061c7cb00e7)) (q (w 0x9ec35e865b146a 0x2dc2062c27904fa 0x24ec06c814f86ae 0x51c39381b30116) (w 0x1a7c5eb89290082 0x81c5da82c702e2 0x31437b88670156 0x1dd4123800f0e22))) (q (q (w 0xa3446186bc82cb 0x1c4406286f702ca 0x17a062c00f048e 0xb0c436808b0dc2) (w 0xa4c36e81e30452 0x59612380af032e 0x1974063808b0cd1 0xb0c02f803510ce)) (q (w 0x91c05788c1058a 0x91c057886711f2 0x78c0178a0c82ff 0x91c057817f0d5e) (w 0x924433843082ff 0x91c0b8816502fe 0x1afc1964165815e 0xbc0f1417f82e2))))) (q (q (q (q (w 0x9f413d817f0ef2 0x91c057816504d2 0x2b1c017869282cb 0x2bc00782690502) (w 0x1c7a017c165048e 0x1ac401786eb10ce 0x594057800f048e 0x4a4067402f9402)) (q (w 0xbe01780c4819f 0x1ad2062c3f116e1 0x261435541298766 0xb14382827b02cb) (w 0x80c118823d034a 0x332055c23d0156 0x336048823d0406 0x33405783a90ee9))) (q (q (w 0x33a057c8070f3a 0x8b40e5805f140e 0x80c0578456819b 0x113c29940af847a) (w 0x5fe1f38418819f 0xf4a0c3c2810e01 0xa6c311418d8202 0x90c11c86210c82)) (q (w 0x72e46f86a6834b 0x1a9a0f1ca53046d 0x78c35342298a1e 0x8d6290862103c7) (w 0x1a9c11a88810d25 0xfac44c42358c42 0x1aa2120c4330d36 0x8d611a824797ee)))) (q (q (q (w 0x294c34689791711 0x27ac57887008577 0x1a34552828503a2 0x1a9c15d868f14a6) (w 0x1aa425781cb0cd6 0x95c11b86928397 0x188435281cb04ba 0x9745c441cb8d4e)) (q (w 0x12343c985170d1a 0x1a9c1dc86970396 0x72e11a869d0c42 0x95c34982910d19) (w 0x1a9c354862104ba 0x1aaa11ac6a70a22 0x1a8c11a848714d2 0x1aa20e5c6a70396))) (q (q (w 0x974529812b079a 0x78c34986ab0d4e 0x14b20e5c6210396 0x1fac55241e387f6) (w 0x14b457a82b4846b 0x29ec5378804856b 0xaee35381cb0d56 0x191a161c5130d4d)) (q (w 0x1a4c0e5828f056a 0xb0c12b868d0576 0x1a7a0e5c6210d4e 0xc6c25842b5876a) (w 0x1a8c4638697100a 0x72c05d80530d3a 0x2fdc34e42bb8d4e 0x72c05d8053058b))))))) (q (q (q (q (q (q (w 0x2bf452e8696865b 0xe5448082f511b2 0x2fcc1fa809b0266 0x9fc38082970c8e) (w 0x118c289823f0d1e 0x2ec029869d0a1e 0x157433589eb0d4e 0xaec25786930396)) (q (w 0x1a4c11b832d0d52 0x1a7215dc6a5065a 0x72c3f0832d8782 0xfd450d435b8d3e) (w 0x1a7415a868d129a 0x72c15d82510782 0x295c2df42b58d4e 0x1a8c20e888b0d56))) (q (q (w 0xad434b8493091a 0x19ac352822908c6 0x94434681f904b6 0x1a9c15d82450d1e) (w 0x6d416242298586 0x1aa40e5860b063e 0x944346813f0452 0x1a9c15d825b0cd6)) (q (w 0xc6c1da835a856b 0xad60e582b50d2e 0xcb456b84bd0481 0xad435184930d2e) (w 0x1a3c0e5850f0a26 0x1a9c11486a91476 0x9dc5d942418576 0x72c1e082c4856b)))) (q (q (q (w 0x1aa412088d90d2e 0x1a5a114c6a70452 0x231c0e58229078e 0x191a120ca7b0d4e) (w 0x42c34742bb8fee 0x8dc13f823f0e02 0x1a5434b88d90a26 0x1aac11482410d52)) (q (w 0x157433581df0d4e 0x8a40e583c70396 0xcb60af84948217 0x8a60e583c70451) (w 0x57c4458add0929 0x1aa446388d90d46 0x19ac11486970482 0x1a34122868f04b6))) (q (q (w 0x1a4c35382c304a2 0x7843e583590216 0x12bc48085bf03a6 0x24d4232815f1116) (w 0xfc46388d90d46 0x944335868f0d1a 0x1a5c161825b048a 0x182c08586930452)) (q (w 0x1aa40e586a70d2a 0x218a085c6a50482 0x2e601b811b0172 0x99a0e5c2ff0d35) (w 0x1a4c05c86210ad2 0x142c16582b710ea 0x23bc49f88db0216 0x8140e587f70d52))))) (q (q (q (q (w 0xe5205cc09b1736 0x2e435541cb8026 0xe0c1d9869e8173 0x1a5c04d810b10ba) (w 0x2ac06640b98172 0x1aa414b86468157 0x8a6101821a819b 0x1fa2032c06505c5)) (q (w 0x42a120c50308e2 0xf9434d42c3877e 0x135434c841507e2 0xc7c3f0831b0a66) (w 0x1a7c1e58621078a 0xb0c34e810b0766 0x15c20c42ff8d56 0x1a3405c8bf280af))) (q (q (w 0xaee13e82ba8173 0x1a740f1c3bb03c5 0x9a44c482bb0216 0x24f215dc27f0d52) (w 0x2f221acc09504a6 0x1334504435b802e 0xad4264891c86ff 0xa9c0dd42b58a56)) (q (w 0x42c1dd82b48377 0x129425142b5858a 0xe9e33b8874858b 0x3321d6c3bb0215) (w 0x2e434840cd856a 0x23ba05cc0cd0576 0xad43558237040a 0x1aac1d382bb0d22)))) (q (q (q (w 0xb0c02983ad0d2e 0xb4c5c480b90d3a 0x14e15a82bb0d22 0x6ba05cc30705f1) (w 0xde1278095006e 0x42a066c4fb0171 0x33459f86210792 0x2002066c0530d26)) (q (w 0x1aac0d7c53700a2 0xaee0298693056b 0xa7412340cd819a 0x91c066868c848f) (w 0xe0c57c40cd8c8e 0x7a45f540cd819a 0xeb415a41e9973a 0x14c34980cd0d3a))) (q (q (w 0x1a7c1d782ba80a7 0x1a5a029c10b00a6 0x18fa029c05305fe 0x1062066c3c7078a) (w 0xdfc173410b80da 0xad63fb8ba2848f 0x11da15dc1130599 0x146c33742c387ce)) (q (w 0xb3412986ac859b 0xa0c2de42cd8c4a 0x244c4ac82ea85f3 0x1924140805303d6) (w 0xbfe0b882590c22 0x19621d6cb4f0a59 0xbfc30e83ad0786 0xb0441442ff8cd2)))))) (q (q (q (q (q (w 0x19a21e6c2e505d6 0x131c32c83bb099e 0x105c126828900a6 0x14b217fc2ff0cce) (w 0x29bc33443d38f1e 0xbfe17f866508d2 0xf3431d82bf10d5 0x147415943eb84b2)) (q (w 0x172443b42b38a4e 0xb2429a84cd09aa 0xb24138443188f2 0x8be497822e8867) (w 0x1b2c33085330d95 0x1aea22bc6b511b2 0x1ae2084c3b90212 0x3c406b810907f2))) (q (q (w 0x10c2e2808b01d2 0x8dc16488750c92 0x148422b8a45052e 0xdac20c41098d96) (w 0x42444086b08593 0x11961f386b88213 0x2c6a234caf50a5a 0x11a457a86b90a46)) (q (w 0xfdc232446988ae 0x42423486c888cb 0x119436441099326 0xe82234c6c90a5a) (w 0xc6c1da86bd0166 0x91422b831f0c46 0x11de0c486228167 0x144c1308a4108d1)))) (q (q (q (w 0x142c358855d0176 0x115a234c457078e 0xd5435c447d876a 0x143c28980b3089e) (w 0xd3415e85330176 0x4b406080790ef6 0x11f435e85371002 0x2ce22b83c708d2)) (q (w 0x188a1aac85b00a5 0x1b2c059c0b30212 0x115e4e580528213 0xd72234c78d00a5) (w 0x21d429d435d8246 0x13341ae811708fb 0x14342f687cb0886 0x23843608467083a))) (q (q (w 0x13fc3f0831107ea 0x19221aec1090d8e 0x1b0c35a835d17f6 0xf2c35a83c90fc2) (w 0xf0c35d83b70d7a 0xd7636581090d8e 0xd7435881af0d95 0x1b1c1e586b50792)) (q (w 0xca4209435d8212 0xd7446e8a870fc2 0xf2c35e86bb0d6a 0x1b1c1e483b70786) (w 0xf5454e435d8212 0xe461c8838f05ea 0x1ac2221c5ed11ad 0x4ac1744487852a))))) (q (q (q (q (w 0x1d4c1fd8656892b 0xfec1fb87ae87f7 0x247c227832a87f7 0x294c314444f86a6) (w 0x115622a861e8937 0x1c04251c81500a5 0xe7e283839e894b 0xc4a258c533171d)) (q (w 0x107400d8aa5050a 0x12f6257850708f2 0x7440ef8b270e21 0xc7c538850e899f) (w 0x4e400085a9062a 0x12f405984cf1202 0x1614050842702e2 0x141c22382ef0036))) (q (q (w 0x57c3e58479083a 0x605280a3095e 0x12c438881890089 0x7e438080b3056e) (w 0x142c29a89ed03fa 0x1dd423c841d0b0a 0x6e3e58877099a 0x1c440c488150eb1)) (q (w 0x7e438080b30bb2 0x2022c50b03fa 0x14c02282230546 0x1dd400d8773145a) (w 0x57c28380a50b0a 0x74c26884de8003 0x84257842105be 0x1c4200dc15f08f2)))) (q (q (q (w 0xaac3808c0303aa 0x1af405f81330a9e 0x2a640bb81730b9e 0x11e428581d302c2) (w 0x57c2ca841d0a0e 0x11605280010ae6 0x26b435e82a3164d 0x1c4405e83151056)) (q (w 0x2b0c0ba847303a2 0x28ac2d38139115a 0x11419a805505be 0x42b9857d0042) (w 0x1c8c051801902be 0x1d62000c479014a 0x18e2022c6350312 0x54402940a38312))) (q (q (w 0xa5409cc21b017f 0x2d641c2814e82c3 0x62455e414f9596 0x88e447879a83ab) (w 0xaae28c8ad904c1 0xfea16fcaf30e01 0xea43b042ef87d2 0x125c0a4818e866b)) (q (w 0x63e14a86408293 0x2f4c23f891b0c71 0x13fc285863d08ea 0x62a223c5010c6a) (w 0x12441178b67016a 0xc5c101823b02d2 0x4c002832e816b 0x62e115821482d3)))))))) (q (q (q (q (q (q (w 0x5a429b82031086 0x18d418b845d09ee 0xfc31186430a02 0xc0c195416989fe) (w 0x140431a831706ee 0x110410ac02d09fe 0x80c2258537125e 0x188c32185010c6a)) (q (w 0x5a60b484ff007e 0x8545b8818b0f81 0x188c3218203125e 0x140431a8317007e) (w 0x190c0b4853509fe 0x178455484e482d3 0x1402984b3133a 0x111c0b4801302a2))) (q (q (w 0x77c4598639062e 0x2d430f89f90c52 0x188c32185010c6a 0x301205ac4ff007e) (w 0x122445b4151933a 0x1144198416982ae 0x2c429d802d06f6 0x5ac18b840b045a)) (q (w 0x123c32180b5152a 0xb627f85010c6a 0x140431a84f70735 0x2c422985328163) (w 0x18ca058c64309fe 0x140431a8897077e 0x18b401f86230406 0x14a016c0b1005a)))) (q (q (q (w 0xb431e40b182a6 0x2d65498be6805b 0x1c4c30e893f1529 0x205454a418b8c86) (w 0x189c14980530e26 0x62e0c5827d0316 0x8560c582790c45 0x14c05a828f0c39)) (q (w 0x85431382c7051a 0x24cc321818b0c46 0x12cc4c740b58c86 0x8560ec8a7c8317) (w 0x18fa115c81700a5 0x188a116c0b50a26 0x18a4321823f1076 0x2d431f822d048a))) (q (q (w 0x8b60ec8052816b 0x11241cc894f0c69 0x17b42c287cb0fb2 0x11c4281863d081a) (w 0x1f2c221422f82be 0xc0e23888770477 0x1f2c4a7432b8f0a 0xcc61e18760865f)) (q (w 0x6421183cb147d 0x1f645af82410892 0x17b42c287cb0142 0x8bc0af84710a06) (w 0xedc23885030a1a 0x4cc4ef4019845e 0x137a117cb210b3a 0x8b625384bf045a))))) (q (q (q (q (w 0xd6a1bbc26917e9 0xc541b885a90aae 0x10da1b8ca7f09c6 0xdbc24f84dd094e) (w 0xcdc2d48315063e 0x142c1b881b703c2 0x1dba0dbc47102e2 0x16142ad8371129e)) (q (w 0x2ec46b85ed0bea 0xebc0af84710032 0xdc41d0876e8733 0xc441cc87cb0bba) (w 0xcdc238815f03ba 0x2ec04f801d054e 0xc542d482a90032 0x1ca0eec3c5075e))) (q (q (w 0x1ce23885030b0a 0x1f2c2b081dd0fb1 0x57c23885ed0bf2 0x11c4281850d00e6) (w 0xaa62aa805483bb 0x140c0ee80c30891 0x1692061c15f08e2 0x1cc06181dd8476)) (q (w 0x11c40ee40c388e2 0x25458b41dd80e6 0xc4623884428477 0x93c04a815711d1) (w 0x4cc0db876e86e3 0xc141b886bd107e 0x1dac38887590e62 0x106c43b80c30776)))) (q (q (q (w 0x1f8c0ee80f5003a 0x17d42ad85f90ac2 0x159c054807d11ae 0xf1422483150b52) (w 0x13cc28180190176 0x1f2c3ec83af0482 0x1cc0af84710622 0x1cc18887cb129e)) (q (w 0x30e604852c8153 0x1af20dbc03d0d75 0x186c29641298252 0x10fa18ac0a90623) (w 0x4fc2e7854f0ac2 0xc543cb439990ee 0xe8627b8a82862b 0x1cdc2d7829d0cc5))) (q (q (w 0x185c1cc87850152 0x11c400c80bb0766 0xe6618a876f066a 0xcd404a81571499) (w 0xcac00c86c5049e 0x2f0219ac76f0732 0xa540298b31011a 0x1b1438c827f0dfe)) (q (w 0xcd41cc83150032 0xaa41ad43158656 0x138c0bb80670646 0xa9e00e82a703be) (w 0x1c3c18285911155 0x1ac40a982a98752 0xc4e4f58313050a 0x138c25a80670a7d)))))) (q (q (q (q (q (w 0x17d42ad831309be 0xc4e3848503081a 0x5dc09982a913d5 0x29c384831302ea) (w 0x2a438887150766 0x108c20d8b5f0606 0x3d4153801d0482 0x1f2c22480730fb2)) (q (w 0x15842fa855b0bda 0x774281840d0bf2 0x57c00c80bb062a 0xdc45df42a988e2) (w 0xc4e1828591087a 0xc4e18981ff0d75 0x1b04195c24f0929 0xc4c1958128866b))) (q (q (w 0x29c09b83a9066a 0xa8c18180a90032 0xaa4120841b16be 0x14c0e881750266) (w 0x3d40f0805503b2 0x74c0ee80730fb2 0x742fc856102ee 0x10342f687cb0892)) (q (w 0x140c238815f062a 0xabe1fa82ae8253 0x160c14e87590cb6 0x1542b781290286) (w 0x7640f081d300a6 0xc0c0ba817703a2 0xa9c00e82410846 0x112403987d901ea)))) (q (q (q (w 0x17d42ad85ed0f96 0x140c20685f90ac2 0x57c05d831503ba 0x2a4154812b08e2) (w 0x7845a441298032 0xdcc2dd835a8287 0x137c27184b50646 0x4ac4a542418286)) (q (w 0x17e42b0824103a2 0x112400c80bb0152 0x17b43e585f50ab6 0x57c2388503081a) (w 0xc54154812903ba 0x1dcc5aa852a8253 0x7444a581dc8483 0xa9e00c80a90256))) (q (q (w 0xa9c38e88170e29 0xc540ef81d900a6 0x1422154c3030252 0xc4e23885030a9a) (w 0xd1a195c47111ad 0x138c191835b0b76 0x1f2c2ad84490286 0xaa419585ed0bea)) (q (w 0x2ec0af84710a06 0xc4c18a80a90032 0x1c540488ad08153 0xa9c358870f0e12) (w 0x29c02a81370752 0x11243ec801d01ea 0x140c2f687cb16be 0x5d40ee80730032))))) (q (q (q (q (w 0x9041d981d303c2 0x2a40bb81d903be 0xc54189847102be 0x140c28681290606) (w 0x53c21e401988e2 0x14b41f38ae280ab 0x93c42d40a78a56 0x3d61a687528153)) (q (w 0x1cc46b832f0bd9 0x1c7a00cc01908e2 0xa143654073854a 0x1cc094c669045e) (w 0x57c2fc856108e2 0x7f42c288b10546 0xa8c29c828b0bda 0x7f42f685851162))) (q (q (w 0x67209bc019099a 0x6426681370a72 0x7f42c288b10546 0x274445841378bda) (w 0x50e2f681fd0b0a 0x6c3c588e10fc9 0x2943ba83f50f32 0x50c32187671352)) (q (w 0x17e42b082690032 0x17d42ad85ef104a 0x7f42c2815f044e 0x87c28f85ed05e2) (w 0x322052c1370a06 0xfd40478395000e 0x1c2cb8648800f 0x1a0a1c1b70256)))) (q (q (q (w 0x50c387864f023e 0x1614113809f050a 0x29414581fd0bda 0x16140af8943026e) (w 0x62003c5030bda 0x22c415180a592da 0x4de0fe85ed0b0a 0x1c29c83a30f3d)) (q (w 0x22c41518019099a 0x50e0fe85ed0b0a 0x50c09b83c90c85 0x1584145812882eb) (w 0x11c40af82a30bf2 0x1614458807302ea 0xc72094c1fd0bda 0x50c1dd876710e6))) (q (q (w 0x4a6094879f02ea 0x93c4c2828700a5 0x7f445880730d96 0x4a433482830b0a) (w 0x1ce09b81750bda 0x152094c35d0c45 0x54c04a83050742 0x148416c88ec80ab)) (w 0x1b3c0178672826f 0x287 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5050849863802034966606782434320407),(3,933444573017615673815497891881),(7,106115154387097),(11,1188989885655154697),(12,544996034964021289),(13,4103821727804101499462470208742725524325081111),(16,89464680084040121072164881),(17,50779016958413228938289205),(19,1459212463857270853),(21,7231902892548345176204),(22,824242302813659160),(23,100616656592982),(27,64382716354890880355868817),(30,14228562004),(31,974901),(34,963886878691082305),(36,1139523416405287060),(39,1144051207502790728),(40,110513871790176),(41,1409068),(42,8449568162992671269017),(43,544757999965028712142270005344),(46,102816283893919),(47,11678236816),(49,1441187619047350281),(50,869299194036543639),(52,9408708773486634737760),(53,8117553783566880710804),(56,869295893890916489),(57,13909390023760722452521),(67,837753101963763736),(68,207993875130472238561800372230),(80,11437512780695071825939),(81,1026904284635766849),(82,9408695228048437862441),(83,1139516270451621952),(84,9408708771837367287961),(85,4077237279046332796325680749740097),(87,139650259132569),(88,125906229436460),(89,140204444123188),(90,139100503080984),(92,117112082866357),(95,12148056108),(96,13959954528),(97,16980287600),(98,121510666346592),(102,136349643186249),(103,140203370537062),(108,66497819985342022083092628),(110,6862909458232288379020),(115,17114292368),(122,1135028616763678844),(125,116560715481153),(127,121509793497184),(128,124259512238235),(130,1062975417147826278),(132,16711581748),(133,990879888683671648),(137,88521357631584),(139,138550948823105),(140,299617156988159735089160626217),(143,88521223381088),(145,88521223315552),(146,106113677893728),(148,12080840756),(149,106113677860960),(150,106113677795424),(151,7084274890716363227233),(152,7084274890716094791777),(154,2256054939973788867966351809606704656081112894124824084486),(155,17046675509),(156,99517748903980),(161,7084238822330750910504),(164,69218419633346648208646297),(167,1067479020064022676),(168,299615645720218265906821046313),(176,815249399022067777),(177,10847144912193109418018),(178,1144015472569819180),(179,96218610196582),(180,1031448572972146790),(181,100617059360870),(182,97318323159199),(183,95668787273831),(186,113946866853869391140282409),(191,1139531116207931488),(193,7121271958905895845984),(194,7121271975399778410649),(195,102262634881069),(196,5704785945),(197,111225344837136434384445481),(198,1017934476763349170),(199,1134990673343520792),(201,37783396483985288825479204),(205,1144020420774961309),(206,139648178266197),(207,102265051390017),(208,4219248810406530769808042983989393),(209,106114550341728),(210,9298028309594804420632),(211,8744711553576743043156),(215,140201223004256),(218,17115859179572330054997606062190960646),(219,14227767348),(220,828749752879448200),(221,93696104951670452951334959),(223,77076142272400312480170028),(225,131403519107230),(226,7010605022307299950695),(228,36574175462412936437669929),(229,120960574595220),(230,136899465838646),(234,1135033010379989057),(237,120959232319584),(241,139098757996629),(242,6899870508621260685452),(244,106115422822553),(250,869299194237984937),(255,125907034874009),(264,7121271974842505527324),(266,111225344864159682825396265),(268,102816485286041),(272,1396149973036613654),(273,136353737048184),(276,100617461989524),(277,16980418604),(278,911200342216918585003840700457),(281,1135006073418686504),(282,76468358574798281959145513),(283,138550546104385),(285,8449577176790338019481),(291,911196109353060840768545849448),(292,17047134377),(315,16980336736),(341,41376927454874474440723904247404626022),(342,869297544366473360),(343,14295474272),(345,4237626170582692005162320154660061527287152646),(346,16979828820),(349,95668317429856),(353,1139532214645293120),(354,15237542090670196015154),(356,120957017260113),(358,55012360035185511142490136),(359,7516725301),(360,864796144299327633),(362,1148536115768508568),(366,15496341444356620484656),(367,828761847171579962),(375,995381837633945628),(377,13135108667724278554660),(380,12482682909),(382,1648378493627318318),(383,869287647284518940),(384,1139536613565079654),(391,940903648719181156347041259642),(392,16979460192),(395,118210990497894),(396,14362935495),(397,13423403111),(400,990910129817165977),(402,114359947493469),(403,1783483732595408962),(406,11437445226701668032534),(408,116556353634329),(409,9187415407943922810982),(411,1841997538375368710),(412,1837526928123854914),(413,1769972933713297474),(414,8154023897059201384501),(415,138554371768539),(416,125906430894237),(417,1135043453592805421),(418,106115154485405),(420,16711491696),(424,114912388055181),(426,1148524020200898604),(428,7859218298442515480729),(430,12080021529),(431,1806001730732261442),(432,7971868421699069449160649796501540),(433,954873080286290004),(434,614076597166927524317113876632),(435,6899798442230055862412),(436,869297544769118365),(441,12396644407632368042000),(442,114912724066400),(443,12550275136),(444,114912723607648),(445,114912455172192),(446,117110337872041),(447,13577880095875534782568),(453,111228886706580777473515561),(456,7708197127078654145447116806094949),(457,16980336797),(462,61151911447828160451754000649919266862),(463,8377167543997475515068426043670566),(464,124808865587353),(465,17047724128),(466,136353669718103),(467,9408744806132883857504),(469,126035128867289459990429732),(470,16980287516),(472,51509978324424639842968570866671173648),(486,1148524020200972448),(488,990906277768142944),(489,139098690584604),(491,1711436585126076507),(498,121510733455456),(499,139103053766752),(500,121510732996704),(501,140200685936793),(504,121510330736736),(505,990906280184062048),(506,121510330343520),(507,139103053652064),(508,121509793472608),(509,995415372738592796),(514,9298154428528259072097),(515,8154442781860312612961),(516,842273747243344016),(517,118210990096486),(518,1693419988264558633),(519,1693493105989034039),(521,14765654112),(522,14765260896),(523,138550545973307),(524,120960239009888),(527,13134563722822712401961),(528,13134568226422339739683),(530,15369789542),(534,118211795812455),(536,5172477491400542749074334887051305),(537,1148520721263485098),(538,13134590746069945851940),(540,8707894634869326946406),(543,3457018417376734261557510067379293882989871110),(546,8449433037409784758374),(550,128108339978342),(551,72241472119716108735414374),(554,756688308335550504),(555,869295895434493996),(556,8560307172580884021350),(557,1071984269830963302),(559,1071984267951915110),(560,116561655308313),(562,1139532213839986740),(564,1062975421309026348),(571,810731501515186228),(574,140203705983120),(578,8560307181928007909478),(579,864790092890669101),(580,128108474212454),(581,128108473950310),(582,136904835670118),(583,118211795820646),(588,139104864895060),(589,1121501872478748696),(590,101167217844381),(591,1117020814115668071),(592,139101106503744),(593,117110539198508),(594,959366234485768236),(596,206725232664617),(597,1711436585059000412),(598,7121267469050499432550),(605,1148520721262895167),(611,117110337872045),(612,130307430506668),(617,8449514108801221181593),(618,140203772993638),(619,16040444007),(620,968380035038970009),(627,995415928602173542),(629,9150652539580336504876),(632,12953542768),(642,17114185831),(657,16980336853),(670,9335119975916029411356),(672,1787965338231652358),(673,32039855012065095822385218),(674,9371977414926336999468),(675,3481959),(676,732891939128577146498091982856),(677,4464621029227231617069),(678,3481897),(679,3547447),(680,125908377288857),(684,116561118134325),(685,3481969),(686,92916786143257),(687,1062977070777532518),(688,3547433),(689,97318457319579),(690,7933005282983690838118),(693,1117002666804420633),(696,1328622920084013102),(699,623986161593759264404499759240),(700,257507548283359593711190442004),(701,125909249630377),(703,3416373),(705,435807185773673309542933856309),(706,3383607),(709,136904567095398),(711,3350845),(713,117108458356764),(716,833265441161150488),(717,869299193969549478),(719,106115020169364),(720,55617266180278545673420828),(721,3252549),(725,1139532216457437269),(726,968380035038912608),(728,56523960527012504185045016),(729,869295895434625168),(730,139650862653469),(734,102258474131485),(736,1117018063188656233),(737,3449189),(738,95668317429913),(742,119860459208768),(744,119860996178004),(745,1396149973036736534),(747,1652860647274315785),(748,1148554807130677429),(753,959369537115201693),(754,990909029164671124),(755,99517749108889),(756,911160443089542837006366154793),(757,1026913082406707240),(760,4612231010613926928420),(761,8117346601489669456017),(763,76169410730434827995389980),(765,1135012669414613016),(766,140200283398314),(767,3416445),(768,102262634979357),(769,959350293513076760),(770,990912328638914717),(771,864774699459715136),(774,66498041319215767084171292),(777,990909028157857933),(778,110511657197664),(791,767592950393370124673956110389),(792,17047724189),(795,121510329974880),(797,106114550341785),(810,139095737794588),(811,119860458913820),(827,110511187435616),(828,119860459012136),(833,64986551989824697889136788),(844,95668317397088),(860,119860459110452),(878,815244451554738204),(888,139104060285024),(889,6862981524073334734988),(892,139103053643872),(894,13577312604388730216457),(896,12483231802),(902,16980353120),(905,2072672),(907,1121501867177214016),(914,1121506821087338598),(918,140203706032315),(921,139102516748436),(928,117661167190137),(933,14631403632),(935,136354073247864),(937,138553096503420),(941,16040583271),(943,16980353181),(948,2292179710789637620596498720129049),(950,121510330073116),(957,14765138016),(958,121510330728544),(959,12282405017),(960,14832803936),(961,8449491586404232405128),(968,138555109081153),(977,1062975420436652134),(978,117657945710689),(980,837764649789399185),(982,954862082686722077),(985,4464580470439084851220),(986,3088741),(990,8449478082752980951085),(991,3547457),(993,3481957),(995,13134644787066249257001),(997,3383655),(998,136904768413877),(1001,120960977641620),(1003,1711489362825265260),(1007,17114341559),(1008,14430150854),(1009,3547445),(1010,139651399491609),(1011,16980410413),(1013,2072685),(1014,14430150806),(1015,963856087063429145),(1016,1071982616738316390),(1017,3449209),(1018,2089023),(1019,16980287645),(1020,139651399745657),(1021,107598382910851808959569961),(1025,255046175757377596626382954532),(1026,16711983206),(1027,16711606453),(1029,833265447134494760),(1030,833265447134036008),(1033,833258850064269364),(1036,797230050293841964),(1037,7121258459103539544200),(1038,1693419988264558693),(1039,17114341563),(1040,125357278396474),(1041,138550947717149),(1042,3416421),(1043,3023205),(1044,106114751733918),(1045,11363649243207575085076),(1046,8080633273820288024716),(1049,8449568162993812086920),(1051,139654956744769),(1052,1396149973036736550),(1055,1387138925356941332),(1056,106114751766686),(1061,1117002666804518937),(1062,9335097462319832539309),(1064,102816283836479),(1065,100617462030489),(1066,1062975421309165741),(1068,105565666148406),(1070,117112082571412),(1072,864793391425650733),(1074,136902687924377),(1079,120960709206164),(1082,140200551866512),(1083,13208364209366676987945),(1084,140200283398247),(1085,138550947881005),(1086,544994935452770340),(1088,16711688345),(1091,139652204797977),(1093,107599010140683813456879657),(1094,125906229543060),(1095,139104865656952),(1096,206718655995932),(1101,138551351525548),(1102,1031448573777617065),(1103,1031441426146426982),(1105,102816686710948),(1106,7121298991500185829529),(1110,89464311135655545251635236),(1111,8449437544858776813670),(1112,11437445230550093021225),(1114,7932928714643804045465),(1115,1044961022799585444),(1116,119859250946199),(1118,100617462104217),(1119,1062975417483559014),(1123,16711983305),(1124,968378385771700377),(1125,107598567396306945705582628),(1128,1031423832416952468),(1131,206716307046455),(1132,16711753830),(1134,16980353237),(1135,16711491737),(1138,1693493110082838632),(1139,136904768495769),(1141,139652272201852),(1144,10920981453922304860198),(1146,959374484917485716),(1152,32644797613767974040444964),(1154,102816485245076),(1155,16711688373),(1157,106115020202137),(1158,7121285486199130292377),(1160,959377233696555156),(1162,1121495824360308884),(1163,11437949698034016698423),(1164,17114292407),(1168,111225344855148633400934441),(1170,62870636635070971071570060),(1172,97318390276254),(1182,7416419872882147139732),(1186,9298154428528259072029),(1187,954863184681639990),(1188,9335169524311380041848),(1192,7121267469051036377190),(1194,139652204798049),(1200,106115422715932),(1201,125908376952934),(1202,102265051390005),(1207,1121495824964198548),(1208,106115691372688),(1210,9297983254902872915992),(1211,117657945710677),(1214,89464237222574612355031048),(1216,990887036516016281),(1217,9335038892430503157900),(1218,101167217877145),(1220,102266125385793),(1221,111225344823623436009480237),(1222,2292179711696774707165239630397465),(1224,1144051206966386752),(1226,9298280537558256238664),(1227,8412580083309285474341),(1228,1135009369000779805),(1229,7416473913328426713228),(1230,15532703507747539623977),(1231,1135044003617357896),(1232,1693419987928916021),(1233,702597279286370332),(1234,138551351525429),(1235,89464679944432381115793433),(1236,139650460254333),(1237,9335169524312118607992),(1239,7261835532766731215143489757323300),(1240,136902688047206),(1243,16980213917),(1245,119860459126838),(1246,139652205051969),(1247,13209017231312645709865),(1248,13577952118284865044528),(1249,107598382910851810972770345),(1250,13134568225872584024105),(1251,31133566412661804620914708),(1252,104466155479194),(1258,105564995911839),(1259,101167217844372),(1260,139104127590618),(1262,10920972448372451778596),(1265,74960485181075215837495444),(1266,106115154485396),(1269,864785694038827049),(1271,819754096349077556),(1272,140204444524728),(1273,106115624075313),(1275,990908476992716921),(1276,1148524020133961894),(1278,1135023662652399641),(1279,107599010176718108034105380),(1280,12148088985),(1281,125907034890421),(1283,905319193217540233),(1290,138551350435869),(1292,98964436025403),(1293,14765711573),(1295,107599010100150317097525289),(1296,828761847171620929),(1298,9408960980014106779808),(1299,1044961021927170246),(1300,959369537115160729),(1301,1769950941131726854),(1302,4169428086949006385193),(1303,14765695186),(1305,100066363891861),(1309,16711688375),(1313,31132238197548901296578592),(1314,102266662002753),(1316,120960574709908),(1317,1031433177661751398),(1319,119860459159610),(1321,16711590041),(1324,11843318662559813140528),(1328,963875879078330393),(1330,13134590743870720876589),(1331,13134644792563942072356),(1332,2089063),(1333,869295894494970001),(1335,17114341479),(1336,1049464070926041191),(1337,16711688361),(1339,11806353092076257017881),(1340,16980484301),(1344,136901345747046),(1345,117112082866329),(1346,139102986543277),(1347,120960709206212),(1348,828761849185280169),(1352,136901480063124),(1353,139101979648157),(1354,116558434082913),(1357,1711436585126092892),(1358,940942028867007175288410570820),(1359,125906632220825),(1360,136901345747092),(1365,117659824758903),(1367,138550546104379),(1368,864776898751234107),(1369,950360688593019028),(1370,720662262378037393),(1372,16711753897),(1374,1135033010379825176),(1375,14430027955),(1376,14020088513050473963612),(1377,89464680079549716725309476),(1378,1031433178601300070),(1380,114912388489360),(1383,102816485113893),(1387,16980476117),(1388,1031441426146566246),(1389,76170444067893170131902517),(1392,117110337872025),(1394,9371905355681153130561),(1395,100617462063273),(1396,8449568153097066619037),(1397,1031445275242553492),(1398,100617462030484),(1399,127244054745455832122859556),(1400,869297544769175705),(1401,102816686710932),(1402,2072781),(1403,125355600715879),(1405,111225344864161882049978409),(1407,125357748199465),(1408,810740300292562984),(1409,842268798367260816),(1411,1135012671294603304),(1412,120960574890132),(1415,12483698859),(1416,1135043453861503001),(1418,1135012671427887157),(1420,900825484295143449),(1422,66800973817955370804969525),(1423,1116976278525452373),(1426,89464348029142592689324040),(1430,869294245496037524),(1431,11437445230550092947478),(1432,1031427131153162388),(1434,100617461899412),(1436,990909027621011613),(1441,990891435434942618),(1442,1693419987928916023),(1443,9297992278594801811496),(1445,117110337872036),(1446,828761847170957352),(1447,139103053717532),(1448,1135028610454421532),(1449,138551351500853),(1453,1135023667215499317),(1456,139104864895072),(1458,107598567396306946577735716),(1463,120960574455877),(1464,1786060),(1466,139654957080733),(1467,66497819962824023946248340),(1470,7674638258918038577292),(1473,138551351279669),(1474,111225787599528249327460393),(1475,11437841578103627202582),(1476,138551351410741),(1478,117104230047765),(1479,17047724245),(1480,76169853763090456987803772),(1483,1121522214451314790),(1484,1603340847951945795),(1487,102262970974261),(1488,1139532215987372060),(1491,828750302635262097),(1494,1135023662652006425),(1495,869297544769151129),(1496,1135023666812846133),(1499,29017208385604196849811465),(1500,130307430383661),(1502,109959283810345),(1503,8744788135111843749940),(1505,1117018610058854465),(1507,124258908332215),(1509,869299743993766057),(1510,9150409317158549913652),(1511,1139547059998924920),(1512,1139547059998621724),(1514,1031427131354554541),(1516,1116958681775538200),(1517,864793395117391900),(1520,139102516117532),(1521,842272647731814548),(1522,1135009371953569832),(1525,869297543762411673),(1527,140200282816576),(1531,2072789),(1532,614076294640320210781328310420),(1533,138550545227805),(1535,6678405983748223410200),(1536,1139532215451099248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a0a9cbaf00a5 0xe0c54141ab8356 0x1b6c36c86d303a7 0xf241e283bb0c4a) (w 0x64402941dd875e 0x16c08a86828323 0x22043ca405b84b2 0xb3c4eb86c483c3)) (q (w 0x1c6416786c4845f 0xa9614d87968483 0xa9e38c83eb0f31 0xb3c153422f845e) (w 0x8be117808d0d8a 0x8bc12982590481 0xd241db8794845f 0x21bc3b7822f0c7a))) (q (q (w 0x6243b0809b07ea 0xb3c362822f0c7a 0x1ea407b8130854f 0x6243b08b391686) (w 0xb3c362822f0c7a 0x9ec02941318e32 0x100415386ff0262 0x18f438c81890ec2)) (q (w 0xb3c36285e3045e 0x8bc31e81890ec2 0x2f8c37f41318e32 0x1e5c14a805304fe) (w 0x1b143b0809b0262 0x18f438c82cf0312 0xd4420c4131845e 0x13c4098410b8216)))) (q (q (q (w 0x4c41268a18854f 0x3002153c2a70dfe 0xa9c3cb852d0806 0x492154c49d054f) (w 0x1b1416787190792 0x18f41a487950552 0xa9c0df42a9845e 0x6fe3fb87970512)) (q (w 0xa9c0df83690dfd 0xf3438c41318262 0x18f409887610312 0x1e6415382a9045e) (w 0x198c13e87188263 0x206a0dfc6ff0262 0x51400180090de6 0xa1c0298819165a))) (q (q (w 0xb4c37f81310cc6 0x198c14186c5037e 0x2fbc001c6ff0262 0x30c3b040098f32) (w 0x22061c0090312 0xa7c0294009859e 0x228c0988663028a 0xc0618797049a)) (q (w 0x6fc14b8718837f 0x30c3cb81310cc6 0x1b1416783768187 0x1e62001c0030186) (w 0x280436240c3835e 0xe001863d0012 0x94c5788bcb03e9 0x4c615881c48013))))) (q (q (q (q (w 0xc42035c3ef00d5 0x14a0d7c7610776 0x135429c41bf9216 0x22d40558718838b) (w 0x80c11e88c90b5a 0xc05286848157 0x281c2278418814b 0x1d2c26a83750d32)) (q (w 0xe6c05683870a76 0x29605283170816 0x1e5c13f83a70dfd 0x2ac3718799014a) (w 0xefc39b83a90ede 0x18f43b081af0776 0x30c38c40a58662 0xeec1df8737014a))) (q (q (w 0x294c31e40a58ec2 0x1d8448387190312 0x1e52055c0a50f2a 0x7bc02940ad920e) (w 0x5160a280528187 0x14a0d7c1ed00a5 0x51c029415582aa 0x7b625f8052828f)) (q (w 0x14a0d9c1b300a5 0x130c02941ad835a 0x8be260805283df 0x14a025c04b00a5) (w 0x65c0f941b18362 0x7ae0f5805283e7 0x132a023c04700a5 0x79c02942a7832e)))) (q (q (q (w 0x6a60d4805283cf 0x14a020c04100a5 0x102402940438086 0xac62f980528553) (w 0x262216cc58300a5 0x243402942f1832e 0xc1642080528607 0x27aa189c8a500a5)) (q (w 0x21340294315832e 0xc8e5128052863b 0x14a195ca8900a5 0x234402941a18342) (w 0xcc65988052865f 0x2e2206cc0d900a5 0x1e0c0294335832e 0x8de0cb8236868f))) (q (q (w 0x14a1a4cae700a5 0x2f5402943519526 0xda64c0805286b7 0x14a1b8cae900a5) (w 0x2524029437596ee 0x7960f2805286ef 0x14a015c02b00a5 0x2fe402943878aee)) (q (w 0xe6e0cb89968733 0x14a1d3c1971135 0xd9402943cd9672 0xfae21c805286cb) (w 0x14a200c92900a5 0x179c0294409930a 0x5b60cb816c8817 0x14a0d3c1a700a5)))))) (q (q (q (q (q (w 0x131c029442390aa 0x10e65428052886f 0x14a220c197155d 0x1a4029419b8336) (w 0x6960cb81a480d3 0x14a0cbc1970991 0x5240294443977e 0x29e05380528293)) (q (w 0x14a054c0a900a5 0x27c40cb405380aa 0x14b457a852b080e 0xfd404d838e80ab) (w 0xe54009821a888f 0xfd404d84fb0893 0x9fc5584447888e 0x113e5fb879e8897))) (q (q (w 0x26f42238669052e 0x1146289899104ae 0x114412880690645 0x28e051871480d3) (w 0x7060e381c10355 0x232c2e185e11381 0x77c48088d90c5a 0x143c23180ab095e)) (q (w 0x114409980b10146 0x187c03486290712 0x190411f862504aa 0x24120e3c51304ae) (w 0x142c13f870117fe 0x144c12b80690c52 0x71c28982570c82 0x33e0678abe838f)))) (q (q (q (w 0x1a40c488d91631 0x88425d87008647 0x2094010801b0762 0x153c2b085dd0142) (w 0x26fc2e785cb0f96 0x11bc0af85070a16 0x231c18d82d48043 0x11442898257047e)) (q (w 0x177400d82268143 0x7dc2a78561104a 0x842e785cb0f96 0x114405080a3137e) (w 0x141c383871904ae 0x8fc367832302be 0x95403481890ce6 0x62438e8a610a26))) (q (q (w 0x23d200dc069038e 0x10a409982f5013a 0x12bc287846314ce 0x8620e80690e32) (w 0x842df87cb137d 0x1b3c12a867308a2 0x860348513047e 0x28438483b50e21)) (q (w 0x126c0108715118e 0xa2c380402180d2 0x1c241da849a8143 0x71e01088d900d2) (w 0xe0c22680cf09f9 0x840e387110fc2 0xf428780690e3a 0x67a010c4510036))))) (q (q (q (q (w 0x6c01e8021088e 0x1a600d803d0946 0x180400d84a30079 0xf422386670a16) (w 0x1c4c01080690036 0x23641e3873a8037 0x6c52986410043 0x9fc252406997ee)) (q (w 0x1a6034850b019f 0x67e32987ef0c39 0x2442034ca6900d1 0x2e3a0e3c09d017e) (w 0x33c3cf41f780d2 0x1a6034850b03ee 0x2a72067c5e50271 0xf1c38441f7895e))) (q (q (w 0x6c483849b038e 0x124c45b406980d2 0x1a41de870e8443 0x126a113c01b0936) (w 0x95c0b242d5877a 0xb5a191c069137a 0x41c26683b194b2 0x1d7c30e85330fea)) (q (w 0x18f425381df08f2 0x294c320852d0a56 0xc8e19181890036 0x6241dc88d90c59) (w 0x4cc0ef84af1202 0x142c13f8701120a 0x1a4055801b0646 0xf1c12b8a20878f)))) (q (q (q (w 0x95c5a643238646 0x6241918aa10c3e 0x2a443124323844e 0x95c20443c78312) (w 0x89c19183c70853 0xf2191c069007a 0x8ac113806903aa 0x28e051875c83ab)) (q (w 0x10a4191806903aa 0x24430e41d5920e 0x1a401e818903aa 0x89e0ea8097052e) (w 0x187c0ef84790761 0x13340e784d71502 0x18e429b85330fea 0x14ac083822b094e))) (q (q (w 0x25c4de861d0c82 0x1a401e818903aa 0x41e21482270036 0xb5408380690155) (w 0x241c034803d0036 0x2c40f6843c8037 0x41e161852c80d3 0x6d20eac0030d09)) (q (w 0x2144e3801d027e 0x18b40c4872e803b 0x19040c48764836b 0xa2400d8108844f) (w 0xf9c1fd42d5850a 0xec60fc86e28647 0x27421184f9065d 0xc0c1038950878f))))))) (q (q (q (q (q (q (w 0xfee5c181088607 0xbfc214c9610c99 0x18742ae864e85ff 0x142c289825f04b6) (w 0x1fec5c6852684bf 0x15fc41285ff0416 0x8245378260887b 0x67a223c66904be)) (q (w 0x28b432f88c7085a 0x192c12f86450cc6 0x193c0c486590036 0x187422380b304a2) (w 0x236432940b38cd2 0x2ce059861d0782 0x67e333881f12c9 0x19a4084826117ee))) (q (q (w 0x10b612f80b30cb2 0x193c5fb82950ccd 0x1964216801b04a2 0x24645ed40b38166) (w 0x19a40598245047e 0x1484191852c8167 0x73e0e78698885b 0x10b4223c2910ccd)) (q (w 0x97432782570212 0x95c1fd444d8166 0x8aa1fdc0b304ba 0xfec12b8109051a) (w 0x1146059825d0c9e 0x77c12582350c95 0x198c322825d0c9e 0x114432f825f07f6)))) (q (q (q (w 0x2ce05982570212 0x194c1dc8be10cb1 0xfec29080b311b2 0xb8a059c513089a) (w 0x115c31d82b903ce 0x16ac32b42358486 0x97e1e1861c8497 0x19942968af50495)) (q (w 0x82420b424b8166 0xb9215cc4290496 0xd54144864d056e 0x97c12586670256) (w 0x1cb21aac0b30cca 0x1c00c864d099a 0x8e444886450c96 0x2cc3328355049a))) (q (q (w 0xae4324824b0cce 0x2cc33286690776 0xa842c78338800f 0xce611e84088573) (w 0x14ec33443558c92 0x6426683fb8546 0x43200cc0b30cca 0xb5c03180f30776)) (q (w 0x28ac2b68b2f0312 0x57c23881771162 0x194430480191346 0x15843df85ed0b0a) (w 0x193c32288910bf2 0x660598665000e 0x193c178833917b5 0x18c43c866880c7))))) (q (q (q (q (w 0x1c32781890c3a 0x19a200cc0190c96 0x164282406381ce 0x1022031c66900c6) (w 0x18c1788bdb04a6 0x193c0c4861d0032 0x14841914007800e 0x2cc1dd86648033)) (q (w 0x287c25c8a9a80c7 0x111a086c5ff104a 0x207c32641778496 0x193c125819e85e3) (w 0xbc20bbc66902ee 0x193c12586670512 0x92c3338669052a 0x2a609580a8833f))) (q (q (w 0x2cc332806304be 0x18e0cf81770c92 0x193c125827f0ccd 0x1024324425f80c6) (w 0x18c32781890c3a 0x11f2178c177033e 0x16e41df837300c2 0x1824159854107c2)) (q (w 0x209421085ff0ca2 0x137c26684e50bde 0x12042fa855b095e 0x199c059866503be) (w 0xcda159c6630496 0x18416b822501e6 0x1614304847d07f6 0x22442fc87bf0bda)))) (q (q (q (w 0x176c05986650a06 0xe040dd82c505fa 0x137c26682b30402 0x16141258667095e) (w 0x22442fa855b0bda 0xd543258503000e 0x12040cf825f0c9a 0x19140ef80b30cca)) (q (w 0x5dc32482f104a6 0x193c33181890c3a 0x1922003c66900c6 0x1a030c177153e) (w 0x1934030865f0776 0x193c0c4861d04be 0x2cc332866900c6 0x1860f58148800f))) (q (q (w 0x1962031c09d15e5 0x112c079c0070b26 0x1c32c84a30c9a 0x52414a80f28293) (w 0x2f845c141498c9e 0x192400386590522 0xf4a0a4c64f0292 0xf2430e4177800e)) (q (w 0x1c04e8658833f 0xde02c80368403 0x16600383c70cb1 0xe1427e8201061d) (w 0x17fc02c822f0cae 0x2cc33288910bde 0xa24058851f084a 0x192400386590c9a)))))) (q (q (q (q (q (w 0x19a40a4881f12ca 0x8064b0814880b3 0x522125c2890c9a 0x1cc322425f903e) (w 0x280c21b864b049a 0x1964100864d082e 0x19944488149000e 0x92c02c85210166)) (q (w 0xbfc0a4405981e6 0x19641d6841680e7 0x1932079c209000e 0x3ce33480f304be) (w 0x27e40ac88f1086d 0x52400386590472 0x199444885f90ac2 0x198c02c865f0166))) (q (q (w 0x80633480f30c92 0x196421b824f033d 0x1c100864b0392 0x197c05986650cc6) (w 0x524079864900b2 0x137c0d189f2833f 0x92e29c84cd09aa 0xf5412582db0829)) (q (w 0x193428f81750a4e 0x7240548437103e 0x1914100819f0c96 0x5dc33384af00e6) (w 0x11d407986490cd2 0x156c02c865f0cc6 0x22442f785f50bfe 0x199400386590292)))) (q (q (q (w 0x203433640078166 0x1aba02cc2d304b2 0x1ce2de8671049a 0x107c210857102c5) (w 0x158441288f113ba 0x12cc09e85f90bde 0x178426f84a90167 0x12cc0ec899d10fa)) (q (w 0x1e72079c13d08f6 0xa4c00d4149920e 0x58e0a4871f0f3a 0x58c003829511d5) (w 0x6c0a4871f137a 0x190a0a4c0bb0f3a 0x5263ce814914a6 0x58e34581c90f31))) (q (q (w 0x1e7c13f84a30e09 0x7240794175971e 0x5241c4879902ea 0xbf20bac2490d16) (w 0x12cc0a886fd0bae 0x1e6423d841f0312 0x5cc456817902ba 0x17d42b088250ab6)) (q (w 0x11ec47285f90bde 0x2bc3748149063e 0x5d43b381890c86 0x92434581d7027a) (w 0x103c0a441518f16 0x62432180af0dd2 0x5ce1fb843882bb 0x1c140bbc2050815))))) (q (q (q (q (w 0x1d9c0c4864304fa 0x67e0a8878b02ea 0x62432183bb07a1 0x11c4cd420186d6) (w 0x64c54e813305ea 0x12bc272820107aa 0x1c04b86310f3e 0x156c3cc81df033e)) (q (w 0x17bc2fa88250bfe 0x624321815102ba 0x1e2c23d81750ece 0x5460a482490d16) (w 0x1c1428f8ac10f31 0x12a42f785ff0336 0x5760a482490d16 0x5241e181bf0c85))) (q (q (w 0x5d4251876682eb 0xf543cf815d1352 0x27418380ce82bb 0x494003415d82ba) (w 0x1d9c0ce814882eb 0x59612781648337 0x1d9a0aec15d0336 0x2e3c0ae419f971e)) (q (w 0x190c0a488870e3e 0x5220aec71f02ca 0x596321819f0786 0x1c60c180710195) (w 0x674092824f011a 0x6760a4871f0776 0x6740a4824902c5 0x5443c5815d0dd2)))) (q (q (q (w 0x87c079879882c7 0x524124868b02c6 0x3ce3c5815102ba 0x1c14f87e70f3d) (w 0x1e2c0a8815d01e6 0x5460a487f901e7 0x5440aec24f15c1 0x5241df876682a3)) (q (w 0x5460a880f30e7a 0x52407983bf0e79 0x67604e839882c7 0x8140b1876715ca) (w 0x142c10f827f0e0a 0x1e7c0a8871f052a 0x3cc3f241518292 0x54437441638292))) (q (q (w 0x67c0b18643015e 0x524079873d077e 0x594079c1ff015f 0x1c149822a82a3) (w 0x1c7c057852d16ea 0x8ec321415182a2 0xf243b3873d0eea 0x5241dd83c5075e)) (q (w 0x26c4434163815e 0x5960a48643000e 0x66c1fa861301e1 0x1c0b1812502ca) (w 0xa5413f8544824b 0x2bc285871f04ce 0x5240a8879f0492 0xa541b84125824a)))))))) (q (q (q (q (q (q (q (w 0xd1438f81890ece 0x1e7c0578643024a 0xcc2092c00702a2 0x2bc13f8705052a) (w 0x49404681510f3e 0x93c1a04163800e 0x1c09281630e3e 0xa7c25140af815e)) (q (w 0x26a40a8879f015e 0x5443cf80af01be 0x5240798643110e 0x2bc0a8879f0b6a) (w 0x13e1e0804e815f 0x3ce0ec84b71241 0x1b2a092c1370f3d 0x1a0a4c0af026e))) (q (q (w 0x494365415187ea 0x54c3824125815e 0x58e0a4844e82a7 0x59614c82b5000d) (w 0x15920b1c16312a9 0x67c092419b8612 0x4940b183a2833f 0x1e740a4804e824b)) (q (w 0x13e0c4871f024a 0x1c14c828302a5 0x2bc365825d0c62 0x20da092c1250f3a) (w 0x1e7c092871f015e 0x1b2c09b804f0c86 0x2641c3404f815e 0x13e027819e815f)))) (q (q (q (w 0xe54047c08f000d 0x2e0a092c3d507be 0x6f402f4137855e 0x5cc37c852c8293) (w 0x58e08f800682a7 0x187a0cfc2990859 0x19ca100c18914a6 0x55c5a5423b88aa)) (q (w 0x92e144801a8493 0x92412587e70d11 0x142c11d801b04a2 0x18c285870114a6) (w 0x142c128823a80c7 0x18e52980630477 0x1c02124c34f1771 0x142c02785d90496))) (q (q (w 0x97e1f386788497 0x97c02a83930cf1 0x92c3448af50a5a 0x156031801b009e) (w 0x19ec02a82010ce5 0x95c11d405580c6 0xf2430f405580aa 0x80602a868700c7)) (q (w 0x27fa04dc09b000d 0x33c10d82f50266 0x9c400981c08497 0x79212bc191072a) (w 0x17dc33941e5828e 0xace1dc8708855f 0x1c6a15ac03f13dd 0x121c36442af855e))))) (q (q (q (q (w 0xb5e08d80e6858b 0x13a178c39f0ae5 0x39c02742d785ae 0x10040a381aa81cf) (w 0xc8e29a804e85ff 0x2ad219bc537009d 0x1c62135c87504d6 0x14da18ac1d7062a)) (q (w 0x22c16b804f04d6 0x1e5c19e876084d7 0x37c17742d78d8a 0x1ac458e871c85df) (w 0x1b1416782d68683 0xa6c35842cf814a 0xd1608486c685af 0x19ea0dac1b50e11))) (q (q (w 0x2da1a7c6730312 0x2de07c8a3310de 0x1c7207cc11f06d1 0xc24234411f844e) (w 0x5ae0b5845a8613 0xfc41c6834b0825 0x1d0423083830792 0x1fd4027434b8176)) (q (w 0x1d0450d846086ab 0x11841a5877d0176 0x1354027434b8792 0xe064ec8ad686e3) (w 0x1a1c3c3ed000d 0xbbc003438d852e 0x90605282408727 0x1c021d1c3ef000d)))) (q (q (q (w 0x120c38443d18512 0xfe43a743d38e32 0xd5c20243e187d2 0xfbe078800687db) (w 0xfd610482031799 0x13a1fbc2c7009d 0x9f400340a98152 0x1c6c0bb8701011a)) (q (w 0x127a1fdc409049e 0xc2618e81ed0612 0xc2418ec27f0f35 0x94c1fd832f09f2) (w 0x93c38d81770e02 0x171406e43098812 0x1c4ea81bd011a 0x9a413e81b10366))) (q (q (w 0x1024127871b04a6 0x37618480b1020a 0x2c40dec0911209 0x9a406e870084d3) (w 0x9fc0de870081bb 0x1c6c06e81ed0f36 0x3760588409049e 0xc72134cb0f0365)) (q (w 0x93c38d87010a56 0x5820dec1bd0812 0x93c38d8213041a 0x6f4295879b0812) (w 0x93c18e871a837b 0xfb41b443098812 0xcfc0ef84310b8a 0x1b9414b80070f2a)))))) (q (q (q (q (q (w 0x1e1c38d880b07ea 0x6f4253838901ba 0x13c18487010f36 0x3e206ec409049e) (w 0x1e6c38d838d07c2 0x37606e8409049e 0x40c0e08a430389 0x1814023836900be)) (q (w 0x9f40038bcf0562 0x102c27d820d041e 0x6f41bb83f50dca 0x374027879503be) (w 0x1024127871b1016 0xe3a06ec1770e02 0x58207cc38507ca 0x3743b18205012a))) (q (q (w 0x88c204824f0e36 0x1262081c0dd0ec6 0x40c380831d01ba 0x376204824f0e36) (w 0x1d72081ca490271 0xa543c441618fee 0x1c0f18160837b 0x1bea0b0c1bd0526)) (q (w 0x1cb402741bd84f6 0x71640f804e8383 0x17420f1c291036d 0xd4409180431306) (w 0xcdc43a828f000e 0x13c07d83c9036e 0x4220f1c1e30eca 0x78c3b1801b0ab2)))) (q (q (q (w 0x14cc02741e385a6 0xd4601e87ac8613 0x17421b4c1910865 0x1ac1b485c50092) (w 0x13c07d826b0116 0x2d6c0db40498c66 0x78c1a880070092 0xa340db404985a6)) (q (w 0x246402740498092 0x3ee1dd804880d7 0x13a0f1c28d0689 0x19411843518fbe) (w 0x19611c82030b36 0x291414b826b000d 0x89c04c81ca8463 0x72e148828f000e))) (q (q (w 0x3dc02f8a4904ad 0x26402380ef079a 0x72c0d540f7844e 0xf3407b8075008e) (w 0xb4c4d28291044e 0x72e1478007051a 0x9b43a981a1015d 0x264023882d04de)) (q (w 0x1bc03b80750396 0x11c1e680ef01ee 0x269414882270132 0xa34147800705a6) (w 0xa44113838916a2 0xd4c00a406f851e 0x2e4403bc34d0342 0x3642fe82c70052))))) (q (q (q (q (w 0x11c135804f0552 0x1cea057c0070116 0x4cc40183330772 0xd4c1a380150f12) (w 0x35c0148753069a 0x11c1b380e900be 0x13c3cd83690b8a 0x2d443b682ef01f6)) (q (w 0x7e4003826b0116 0x269403780af0dce 0x77c146828f05a6 0x82411982910f2e) (w 0x2be1b4804e802b 0xdd406980d980be 0xa3404580150562 0xa3c003806f04d6))) (q (q (w 0x1da00ac2d3134a 0x171402f80f10052 0x34c025836904e2 0xa8c4288b91009e) (w 0x3d2014c26b0116 0x6bc074807b01ae 0x10c01a82b10236 0x2c0c13940358116)) (q (w 0x9ac027887506d2 0x1bc0148015006a 0xa4414682d3134a 0x14b400ac28f000e) (w 0xa3c00380150ebe 0x14ac0f789b6802b 0xff421c4029800e 0x1be1178b70806b)))) (q (q (q (w 0xc8a03bc3e50ea5 0x3d626f80f1899a 0x108a07bc3f100ed 0x1be0c4804900de) (w 0xc620d0c2bb000d 0x72e0178ac5072e 0x1c4212bc3a11139 0x124387426b876e)) (q (w 0x37600d80dc8093 0x612136c0030b81 0x95411d41858486 0xae020802a8477) (w 0x5a20d3c4a7034d 0xc0114169884a 0x95627d888c8047 0x852137c2cd0cdd))) (q (q (w 0x11e40c5421588f2 0x761e0801c8317 0x2e0a138c2ed0a85 0x120457d429195b6) (w 0xac600d83988553 0x10fa0cec01b0339 0x4fc21e42bb827e 0xaf615e804e858f)) (q (w 0x13a15bc2b7009d 0xb0402742bf857e 0x13e165804e8583 0x1a071c0e3000d) (w 0x35400340d381a6 0x396072800681ab 0x1a06bc0d7000d 0xffc00342cb8806))))))) (q (q (q (q (q (q (w 0x12e0258006859b 0x1a046c08d000d 0x46c003411d823a 0x48609080068237) (w 0x1a070c0e1000d 0x2640034097812e 0x22e04580068133 0x1a023c047000d)) (q (w 0x44400340438086 0x43e08780068223 0x1a176c3e9000d 0x48c00342ef87f2) (w 0x44e08980068247 0x1a075c0eb000d 0x3b400340ef81de 0x1e074800681db))) (q (q (w 0x101a06dc0df01b5 0x37c09740e981be 0x1374266830881bf 0x1dec089805e825f) (w 0x1da43844113882a 0xd1e18b8a608667 0xd9e184875b066d 0x88610d84f90441)) (q (w 0xd1c4e1841b08b1 0x12cc3398575104a 0xd1a1b4c67308f2 0x12cc3b4870906ce) (w 0x1c6424d801b062a 0x270c413821486eb 0x116422f841b099a 0x23c40ac847906ea)))) (q (q (q (w 0x1da4384848d06d2 0xd9c09983150966 0x19cc38c849b0036 0x52c548888d0e2a) (w 0x1da44d8870882b3 0x8340ab87150966 0x52c339831502b2 0xd9c00d87190266)) (q (w 0xd1c22c41598936 0x12cc3b48709091a 0xd9c38c87150736 0x6c33983150936) (w 0x8341108b18841b 0x56448a821b09f2 0x2e5a0acc49b1522 0x8360ac83670022))) (q (q (w 0xe6c25987690e2d 0x19cc18a820d0e2a 0x126c1b3801b0e32 0xcca106c3671502) (w 0x1444339848d062a 0x6c38c84b31502 0x84c099849b06ce 0x1c52110c159041a)) (q (w 0x83410982210b16 0x18a20acc15906ce 0x1ea106cb1911be 0x79402f812306f6) (w 0x34c2008033008e 0xdec021807a8067 0x29c38e40398072 0x83655c820c83cb))))) (q (q (q (q (w 0x984358852116a5 0x84e05d8159041a 0x7ec0fc88590dd5 0x26c20fdc1590d62) (w 0x82c2c087c3138a 0x21409f821303f6 0x83433983c10e12 0x62042c1590d62)) (q (w 0x14b41de80a70532 0x56435880850e3a 0x2163f5871c8033 0x6600c8719095e) (w 0x564358819f014d 0xbbc17685cc814f 0x1c7414e81630522 0x18a405381590d62))) (q (q (w 0xaec36740a78032 0x3420fdc6b10c1e 0x29a018c0310116 0x34646c80a78566) (w 0x15840fd821f0399 0x5642df85c70b0a 0x834339871908f2 0x6431480a7063e)) (q (w 0x222c042401981a2 0x1c640688019138a 0x83433981590d62 0x21640287148033) (w 0x128400cc3670032 0x34607884dc814f 0x10bc1ea809b16dd 0x15d4412810d053e)))) (q (q (q (w 0x2144be813d02b3 0x1c6425b80190092 0x6c18a80a70e3a 0xe6c0ac8178810b) (w 0x2143848ad90e2a 0x1c6425b80190092 0xc540b880a70e3a 0x9438b40858036)) (q (w 0x1c52012c49b010a 0xf4c23c87cd0556 0x12438c802508c6 0x960b88a530032) (w 0x1241da87e10e21 0xc6c384849b0032 0x1b3a042c025118e 0x21438a8807145a))) (q (q (w 0x9600d8719004a 0x94529823b0a25 0x23c0a88394804b 0x5663e985cc810b) (w 0x5620e6c3870fa5 0x640248011061a 0x173450a838682b3 0x64024815906a6)) (q (w 0x56601286b1014e 0x640248a150131 0x7ee05380250d62 0xe540e682cd0b99) (w 0x640248a1503f6 0x56401286b1014e 0x96047886e8033 0x1c6c38e829d0bed)))))) (q (q (q (q (q (w 0xc5c51340a78032 0xedc24480490e22 0x6438d834b0786 0x10c1f741598c52) (w 0x641df871a83f7 0x836165852e8417 0x84e12c811d05d5 0xd12110c3a30a5d)) (q (w 0x1e6a130c7010502 0xafc02f42ab87a2 0x5d417542b38582 0xb2e1df873a8577) (w 0xefc31643158f36 0x58438a431b88c2 0xcce00683ee82c3 0xd1e04d81510205))) (q (q (w 0xd4e04d815110dd 0x52c33e83b30ce9 0x2121b4c85d0706 0xf2432040858666) (w 0xdd61dd87648667 0x109424283af0ee5 0xe361db864086ef 0x22a1ccc4850ee6)) (q (w 0x96403081830532 0x5438e41838076 0x20ca0c1c1830743 0x1cea0bec89f02fa) (w 0x1e2421286890af6 0x11d4236848108fe 0xc5c0be89fc8767 0x5f63c4819b0c82)))) (q (q (q (w 0xe3412b83a90ec9 0x1a2439d817d0ee6 0x125c1cc417d8f12 0x66e21286890e76) (w 0x1b240c1849706ed 0x1e240be819b09a6 0x1b220bec6890e76 0xc0c3814183802a)) (q (w 0x1b2450a82990506 0x11c04583ee8337 0xdde1b88322862f 0xe3608e824308ad) (w 0xc8c174837103e5 0x3c121838d03e7 0x66a1ccc11d12e2 0x66e1cc84ad0406))) (q (q (w 0x66c0938091174d 0x178410a41278486 0x2ce40e899d0166 0xd5c1a68b7d0365) (w 0xa9c2af40418082 0xd5e00a835c869b 0xd5c1698205074d 0xb4616883368733)) (q (w 0x62402484fb145d 0x9fc3c443cd85a6 0x62446e804887a7 0xe641e6c3cd05a6) (w 0xe6400d831c8733 0xd5c1028701079a 0x13ec05c834a863b 0xb4c18e81890092))))) (q (q (q (q (w 0x9fc366431d86ae 0x1b9c14486cc8733 0xf86046821c879b 0x1b9a1f4c14b0526) (w 0xfb62808503005e 0x17a1fac2bd0645 0x34c13943f98086 0x2bd41d18b7087f7)) (q (w 0x26c05143fd8a5a 0xff43c443ff811a 0x9f40bb86fa8807 0x1ccc39a44038806) (w 0x100c31c80a30796 0x1e2400d878705a6 0xd42918b708807 0x28a203c789080b))) (q (q (w 0xb4c20184070122 0xfee02783fa8807 0x101e16981770145 0x100c203827f0df5) (w 0x128c1e986fa880f 0xf4e20384030a42 0x6f61e982050379 0x6f416983ff12dd)) (q (w 0xb4c0b083d2837b 0xf4a0b0c1bd0f0e 0xeb43c441bd852a 0xb4c0b080a3037a) (w 0x6a051c3d30526 0x2bd407441618fce 0x3a629581970a5a 0x25a0cbc1f10565)))) (q (q (q (w 0x28c38a859f053e 0x6f600d81610f12 0x1bea16fc28905bd 0xc8a1e9c2b70512) (w 0xb8c172816d0386 0x1e2400d81bd07a6 0x28c38a825102c2 0x5b60968a6a82c3)) (q (w 0xf4c38a41bd8566 0x79c0d141c38146 0xaca0d1c2e305ca 0xc142d943d38186) (w 0xffe22b81110242 0x1bea032c2bd00c9 0x158c088828b1392 0xb8c17281e7060a))) (q (q (w 0xbaa201c0a30e2a 0x1bec061828b0242 0x1c5420182b70566 0x52415644038146) (w 0xa2437d820500ba 0x70c17182e500ea 0x17620180a30e2a 0x12e166804b07dd)) (q (w 0x2ba03ac37700bd 0xf0c3ae4149840a 0x1614112809f0fda 0x934340840d0bda) (w 0x7f41db876b0a06 0xcdc15182b70df6 0x8e436f81610f0e 0x1e14051871500ba))))))))) (q (q (q (q (q (q (q (q (w 0x93c095807080bb 0x234051871500e3 0x1bea0e1c05d0c72 0x93c0e1828b15e6) (w 0x17431c80a30e2a 0x17602e86390122 0x1dac39a83830171 0xeec1d783c50eba)) (q (w 0x174048c1610f0e 0x1743f3878880bb 0x1e2404881528147 0x1bea02ec0a300ba) (w 0x24619b82b70506 0x28e02e86c10442 0x83402e80910d81 0x1c02048c0a316e2))) (q (q (w 0xff4051c283038a 0xcda0a9c05d0d82 0xacc17341618566 0xeec1f381da8387) (w 0x2dc4291875d0c72 0x1d741e1809103de 0x2440f78b710a46 0x13341fa409182a6)) (q (w 0x244140882082a7 0x4d2048c05d0d82 0xaf4172413583b2 0x54c27041ef8486) (w 0x6560ca82fe82a7 0x7f602e80150d81 0x1c52048c0910e2a 0x1b020fec1fd038a)))) (q (q (q (w 0x2443c4805d050a 0x2460a8841480bb 0x1760fe805d0df5 0x2160a8808f0109) (w 0xbac0fec3d305c9 0x6aa106c11d04ba 0x38c07085e50026 0x644057827501ca)) (q (w 0x38612283fe8027 0x2dc2071c05102c1 0x17a072c2ed05de 0x5400c404f809e) (w 0x6ae00a871a82c3 0xa5438d416182c2 0x5841a280dd14a6 0x64c1ea829082c3))) (q (q (w 0x17438c813f0a42 0x886339816102c6 0xbec28e851f0571 0x209454e85270956) (w 0x11c1f742258bfe 0x894122c3d50473 0x235c2f7870702c6 0x1ac404683390d9e)) (q (w 0x12402e847b095e 0x88438c86b1068e 0x62a110c67302c2 0x2bbc1ea85e10592) (w 0x1740b187190326 0x58433982210736 0x2bc1fc83ee8317 0xefc35a422187f6))))) (q (q (q (q (w 0x17a15cc015055b 0x64a17fc14907f6 0x24143774245848a 0x91409983bf04fe) (w 0x91602e82b9011a 0xf542f082c909c9 0x77c23d819315de 0xbbc35c42b9895e)) (q (w 0x62c00a82c985da 0x22c19cc1630472 0x13bc5c3832287a7 0x27c1f783d50a4e) (w 0x281c02f80c90086 0x58c102814907f6 0x1bf42a4409f811a 0x16dc2ea837305fa))) (q (q (w 0x13bc28e81bb0676 0x2a74255852705f6 0x12bc27284df1732 0x13941b5832503be) (w 0x158441285ff0ab6 0x17e42f785f50b0a 0x11ec5a285030bda 0x58c18f84af03be)) (q (w 0xbb417789ba8377 0x8e4046821d047a 0x23415c81330376 0x58c120824507a6) (w 0x58402e83890316 0x5841df86748377 0x1f5c1f742458376 0xbfc215804309da)))) (q (q (q (w 0x17bc10288250bfe 0x11d42908b4517ca 0x19bc11e8b4c8573 0x1ea15cc08d0572) (w 0x10c1bd809f06fe 0x17fc2ad83fb140e 0x8140a482ff0b0a 0x2f942f685ef0bea)) (q (w 0x8f43378b450a06 0x23415c8133043a 0x14840b184751602 0x6ec12282410bd6) (w 0x62c0b0805d0712 0xd1c0478338813f 0x62c14a809f0092 0x58600c871a813f))) (q (q (w 0x3740c5c0150689 0x8f61c984148377 0xd14529842d0f35 0xe4c0b18414848b) (w 0x11e446c87948573 0xbf602e8af715fe 0x58404f80150489 0x27c00a81e4848b)) (q (w 0x8e61c98238864b 0x7c37389750191 0x17bc0bc8b450752 0x2ec2e388250ac2) (w 0x2eda00fc1df08f6 0x156c0bc84e50dfa 0x10342fc85f50ac2 0x10bc21582fb09d2)))))) (q (q (q (q (q (w 0x8e2064c1df08f6 0x17a20efc08d02c6 0x304184836b099a 0x10b40ef86c88183) (w 0x1b220efc325013e 0x10b4344423997ee 0xc7c00f80c885f7 0x12cc09e80bb0596)) (q (w 0x14043b9401f80ba 0x12408c81510642 0xa34364808d003e 0x27c0b1871d0f2e) (w 0x10b402e81df048a 0x62a00fc09f05f6 0x27e0c4863f0036 0x26c08140c982c2))) (q (q (w 0x9161a3804883bf 0x7c0b0818b0192 0x12427982c68193 0x17bc41283c30856) (w 0x4fc4d081930a4a 0xb1e02e84af08f6 0xb1c35886070489 0x7c31480c90e32)) (q (w 0x4e009805e8193 0x32621680c90e39 0x48c072809707dd 0x189c10282ff0086) (w 0x47c00a862304fe 0x9161c481890e26 0xb1e00a81df0c45 0x10c091809907dd)))) (q (q (q (w 0x1abc05783fb00be 0xb2e0a8809984fe 0xb1c0ef831d002a 0x324122804902a2) (w 0x1c4c32042c7803e 0x5440ef86c885f7 0x2fdc16380150092 0x7c06482450092)) (q (w 0x77e0b082950193 0x15844d38ac31329 0x1b9c17a842f0b8e 0x12cc04d823f072a) (w 0x5417e8797068a 0xbec0a885130a1e 0x10b40ef82270f36 0x4f400f816103ae))) (q (q (w 0x1c420efc05d0192 0x12408c83530a02 0x1c6414d86b10786 0x18a402e81df0192) (w 0x10b438e4227803e 0x140408c4227844e 0xd4c5fb87970ee6 0xbec0c4804906ae)) (q (w 0x17406481df052a 0x92a064c227003e 0x2d1c0ea881d0f6a 0x99c10f805d17ee) (w 0x19f4280831d042e 0xd3c0a8809b10de 0x5433680550d0e 0x324339801f0c3e))))) (q (q (q (q (w 0xa545fb868883bf 0x19cc30f834f03be 0x1ac200fc01f0192 0x73c19b40c9853a) (w 0x1c720e7c309082a 0x85e06481df8e26 0x19dc0a4804f066d 0xa2c1cd87090dd6)) (q (w 0x58438c81930416 0x7c1f1805d042e 0x314190404f8092 0x1baa062c09501f2) (w 0x64c56780f98516 0x13a113c05d02c2 0x464081423f8f02 0x1c4428087190712))) (q (q (w 0x1740b08095018a 0x7c10b804f047e 0x3161e18160809f 0x12410b809d044d) (w 0x7c0278629018a 0x5841db8628842f 0x1dec1948ac8844f 0x1c443f08a870826)) (q (w 0x1c6410b83d5044e 0x13c31480c50092 0x134033839c809f 0x5e2a985d5002e) (w 0x1af2026c04f03bd 0x11940e7404f8752 0x7c14b828f0d92 0xa5c00f4067809a)))) (q (q (q (w 0x3720efc04d018b 0x19c026801f0526 0x17843f98b44842f 0x1a641fb80c10dce) (w 0x3063818149066e 0x9f4060870d039d 0x85c120805d0526 0x19c026801f03be)) (q (w 0x62414b82fa80cf 0x13400f804900ce 0xa5c00a823880cf 0x526102819c8183) (w 0x3c615180f10429 0x26620a4c2950291 0x3045fb81cf8946 0x77c0268067003e))) (q (q (w 0x13600f804d0526 0x19ca033c0150211 0x14b2060c04d018a 0x304344817304be) (w 0xa4c00f40c1809a 0x7e060804d0ce6 0x181c0b1808b01d5 0xd0414286eb0066)) (q (w 0x58402485210d62 0x234406893c8067 0x181c026c17102c6 0x7c10587090066) (w 0x872019c04902c2 0xbfa045c08d101a 0xa7401940c1840a 0x7c50086068067))))))) (q (q (q (q (q (q (w 0xcc358804902c2 0x140428181428067 0x148409b40c582c2 0xca084c0330d62) (w 0x1baa0a1c109068e 0x424019828b0946 0x1e041c740338286 0x792084c0951566)) (q (w 0x13416b40338066 0xcc14f820b0e12 0x924209404d803e 0x13438e82c30a52) (w 0x7a026c0490066 0x2120a1c04d0212 0x204c0a1408582c6 0x7c04282990d62))) (q (q (w 0x9b2026c04d0066 0x48c30a414388ea 0x5cc073886082e7 0x12410587090e3a) (w 0x1c7414f842d0066 0x9aa083c1070066 0xa6c358809b10de 0x5440b0804d0c52)) (q (w 0x2fdc019871d020e 0xa7c38e404d820e 0x41a019c04d0066 0x2492019c03317ee) (w 0x100402f804306f6 0x8c40b183fb015e 0x13e00a804e809b 0x17e0a2825307c1)))) (q (q (q (w 0x13a057c3fb01b1 0x60a027c29700be 0x86438140d980be 0x36414786c904fa) (w 0x13e02481bb009e 0x30409181af0071 0x1241d4809e8073 0x1aba022c04f008a)) (q (w 0x5413f86b5009a 0x1241df829700be 0x94c195404d8376 0xd5448b828f0d92) (w 0x2d142f685850572 0xe5c01786e707da 0x1140dd804d0006 0xbe02e801f0066))) (q (q (w 0x189a022c09f0091 0x9fc311831b0072 0x62417d8015052e 0x188a01cc049008a) (w 0xe400f404d802a 0xca017c02f0066 0xa341624039852a 0x13c12983e8809f)) (q (w 0x13e0178033003e 0xbc0c4829505f5 0x1c4c019804f0092 0x13e00a8032805f) (w 0xba04fc09b0561 0x3060198297010a 0x306060804f0d91 0xbc00f82530211))))) (q (q (q (q (w 0x16c404340c18182 0x188c0a282970712 0xbc00f804f020f 0xa5401980c10c82) (w 0x13e06086410066 0x262060c09d15d9 0x5405d8151013e 0xa5414b821f063a)) (q (w 0x266019804f005e 0xc7405d819d005d 0x5404c86c9043e 0x86a084c033009e) (w 0xc7400f809b0296 0x13c00a80990d92 0x424149802f0066 0xd2404f40998066))) (q (q (w 0xbc00f82cb013f 0x13c18e80150176 0xcc14b80390066 0x1b2406086e68073) (w 0x7c00a80990072 0xbc5fb802f0066 0xbe0e28b9e803f 0x8343cd8033803e)) (q (w 0x1c0201cc345003e 0x190431f81c505aa 0x18fa01cc01f0072 0xe4027c01b01ba) (w 0xce01983448073 0x1d9400e8bad133d 0xd1401986890f36 0xf204cc03900ba)))) (q (q (q (w 0x26400d80390ad6 0xd1201cc01f01c6 0x3843734099805e 0x19437240dd8f36) (w 0xe406e80330036 0x5d40484033803e 0x5d420a4039803e 0xce01c80328123)) (q (w 0x5d411e83450536 0x23403840e1803e 0x241c0e282aa80e3 0xce019801f01c2) (w 0x38610882510dc9 0x19ba071ca490891 0xf044cf410986a2 0xd44373401d803a))) (q (q (w 0x2860e280a08247 0x2dc20a414b803e 0x28c1a240b78fda 0x7c01989070147) (w 0xfc41f2874e82e7 0x52c01940b7816e 0x7ca019c1730f36 0x2ec435d414b8566)) (q (w 0x8941ea811282e7 0xafc182817305b2 0x5d416982b70582 0x10342f788251732) (w 0x5ce257847b0a06 0xb9c07ac1d101e9 0x12bc2fa855b02e6 0x11ec0ba8503081a)))))) (q (q (q (q (q (w 0xafc167811282e7 0xb3c142860c833b 0x5cc0ce82e70d8a 0xafc089417382ea) (w 0x19b419e8090833b 0x17416981730cf6 0x5ce00f80390066 0x27dc2f783d50449)) (q (w 0x29423d840d095e 0xaec0d7c24f0c56 0x140c16982c1060a 0x77e01e820902ea) (w 0xb4c0ef81af0345 0xf410481750a06 0x16640fe82ba835f 0x5d401c8173035e))) (q (q (w 0xcc00f82d300ba 0xbe414586ae82e7 0x77e00f82b7035f 0x4ac17380c301cd) (w 0x142c0d781a304ca 0x5cc00f81df043e 0xbe435740e78066 0x77e31b8414835f)) (q (w 0x714054828b0c4d 0x39e00f817301ce 0x7c19b83930339 0x1b2415b82f882e7) (w 0x10520cec2fb0152 0x67419b40f781ee 0x39e00f80e702e6 0xa6c03882890d5d)))) (q (q (q (w 0x189a0b9c01f056e 0x7c15b81730512 0x17841c583f282e7 0x11ec0c98aef07aa) (w 0x7c14d86c5027a 0xcc038819d80ba 0x107c00b41e5803e 0x1584412836102f2)) (q (w 0x17e42f783d90bc2 0x12e4206819315de 0x240431e813d08f6 0x18cc1df82e703a2) (w 0x5d409e84b90a06 0x26c07140178c56 0x5c0a8829b0c46 0xcc00f817303ca))) (q (q (w 0x29200bc05d01ce 0x6740db83e30326 0x29602e813d0536 0x46400f812b03bd) (w 0x17428180a50712 0x64c31e40a58066 0x18f2071c13d07c6 0x5c05280e30232)) (q (w 0x17407380330a06 0x29614d866c802f 0x187c052829f00e1 0x5e073801f002e) (w 0x29600f839303b5 0x1dcc27380ff1289 0x1d9418a83a903b6 0xbec052812b0a16))))) (q (q (q (q (w 0x1a2402e80e7145a 0x3dc00f8033002e 0x5c17d801f0256 0x1ab200bc0170f2e) (w 0xadc15e86cd050a 0x1b6419e8112814b 0x90c0f386ad0072 0xb4c05281a305ce)) (q (w 0x7c054812b0066 0xa741a886ac8073 0xe600f80390152 0xc8c2578aef05b9) (w 0x29623d81d10c7a 0x29414e817505cd 0xaf40328623027e 0x7c02e80390c4a))) (q (q (w 0x61201cc0170066 0xc140f3819b02de 0xaf412182e90186 0xe417d86e70256) (w 0xe600b801f0212 0x7c15b82bd0799 0x1ab2052c039002e 0x694172407180e2)) (q (w 0x4ac00b829b00e2 0xa7c0528039003e 0x19431140718072 0x7c03886250536) (w 0x5c0918039002e 0x1441a54017803e 0x1461f28a4e8073 0xcdc00f80390565)))) (q (q (q (w 0xd1200bc0170066 0xadc380824d050a 0x5c00f82b302da 0xa6c3574033866e) (w 0xdac09740718512 0x60426281b2814b 0x10c20c807b05de 0x20742fa855b014a)) (q (w 0x1740018475095e 0x93415a812d1052 0xaf416082b302da 0xce00f80170066) (w 0xcc0b6824d00e1 0x7c1598017056e 0x5c414580728067 0xacc15b801702da))) (q (q (w 0xce19b8033003e 0x190401c8a730f35 0xacc019801704b2 0xa043814033803e) (w 0xce01983368073 0xcc00f81bd002d 0x17200bc713066e 0x6ba00fc50b0286)) (q (w 0xa641a24033850e 0x1ce053867280e3 0x1c72033c0670031 0x19c00a82af053a) (w 0x3ec1a24067802e 0x19e00b80670d62 0x12403dc3bb02c1 0xa54529811e814b)))))))) (q (q (q (q (q (q (q (w 0xeec02740a78036 0x122073c29501c7 0x39c3cd80ff8776 0x19c05280a70092) (w 0x3fc00b4067802e 0x133410a80aa814b 0x540278344814f 0x39e07d818a8157)) (q (w 0x28a2084c11b015d 0x1ac414586eb017e 0x235c2f7810d053a 0x1b3c0b0847b07be) (w 0x44e00b867300ba 0x18a4089877f0191 0x5c00c82af0e3a 0x2e9c057401980ce))) (q (q (w 0xa54084808f052a 0x45c0268231052e 0x44e0c5850b04c6 0x9cc02580d70d71) (w 0x23c10383f70212 0x5411b8297022e 0x640338113009a 0x40c1668a4e809b)) (q (w 0x25414a827f039a 0x40e04a81028227 0xa5425182970225 0x44e026801900ce) (w 0x19c0898149010d 0x4e2089c04d0032 0x80c14a82970136 0x64033804d0226)))) (q (q (q (w 0x60c529879a809b 0x44e02686410032 0x1e5a08cc76d0205 0x1b9c1c481190392) (w 0x128c381411980ba 0x2cd408c827d0526 0x19040c180950226 0x13600c8067009a)) (q (w 0x19e2089c0190466 0xa5408182cd070e 0x1a2430f8113052e 0x660338019009a) (w 0x13600b83c902c1 0x2fc4f140678032 0xd1404d80bb0036 0xa540c48049002a))) (q (q (w 0x6403380170792 0x2c42033c067052e 0x1b2400b81038036 0x29da089c71d002a) (w 0x170c3df85e101e2 0xe52078c1d70b8e 0x10ba08cc2f50eda 0x1b2404d811901e2)) (q (w 0x1e5c23c84b3002a 0x47c02e8113027a 0x6438e80170176 0x73c36440f180ce) (w 0x1c7405d811f002a 0xa4c07880670032 0x19e033871d01e2 0x19cc00a82010cd9))))) (q (q (q (q (w 0x5c00c80bb00ce 0x19e08482208033 0x1282078c3ad0091 0x4260b080170776) (w 0xe2407341198032 0x5c07180170232 0x38c202804881c7 0x38e00c87e70032)) (q (w 0x1f9c073c01b111d 0x6240248015068a 0xf24071801902c2 0x14b200cc01701c6) (w 0x266a071c52b0a7a 0xdbc0974119808e 0x2bc183802a8237 0xae047839109f6))) (q (q (w 0x11d4015811b0e11 0x1bac2fa855b104a 0x20742f785ff050a 0x12bc0b88629018a) (w 0x1c7406486b102c2 0xe001807b0092 0x51440680950439 0x18a403d80490006)) (q (w 0x5c00c804d02e2 0x2924033400380ba 0x2ac001402b811e 0x19e1c3874e809b) (w 0xac16683870d71 0xa5c02f827f0d5e 0x189202fc01501f6 0x54083402d805a)))) (q (q (q (w 0x64026805f01f6 0xa02fc003002e 0x13600b804d01f6 0x28a2055c0d90c81) (w 0x9f43648703028a 0x13432080ab051e 0x136001801900be 0x2ec1a28297013d)) (q (w 0x624024831d002a 0x5c02680190792 0xe02681130006 0xa026c3bb002d) (w 0x11c077405f8212 0x354075409f81ae 0x2dc2062c10f0157 0x17a04fc08f013e))) (q (q (w 0x39c1a240c98376 0xc0648045002a 0x101407d404580be 0x17c00b8003008a) (w 0x1160b082370007 0x202c0468af310f5 0x584001801902e2 0x6240c7805f808a)) (q (w 0x3260b080030092 0xd0c0b8823b06f9 0xc00c80c900be 0x1ac2022c04502c2) (w 0x17e38e829b1402 0xb14129837d01fd 0xc00c805f051a 0x18a202fc017008a)))))) (q (q (q (q (q (w 0x11400b80c98792 0xa5419940d580be 0xc00b805f01aa 0x78c0014045808a) (w 0x25c550405f82c2 0x25e104817117b2 0x17c04b818901e1 0x17e022801902c2)) (q (w 0x156c4c58b090d69 0x754146881d0bea 0x2d3c04780251556 0x640b8805d01f6) (w 0x17c00b80450006 0x9413d86dc804b 0x17a012c0030032 0xe240b24097814a))) (q (q (w 0x11400186b1012e 0x9600c8a01004a 0x94001828d0251 0x29604d8b08812f) (w 0x262c052834b0c59 0x2965a285f50ab6 0x30405283c904dd 0x8240ea8a95169e)) (q (w 0x640b88017012e 0x17402f80450006 0x5c01280c9004a 0xa4c001402580be) (w 0xb4406f4045804a 0xd644298af30372 0xa643588813012a 0x32401d807b0092)))) (q (q (q (w 0xc00c801702c2 0x582001c045004a 0x1140018709078a 0x65c1094003802e) (w 0x6608e825905ca 0xa7c3cd40258532 0x2ec0128bd8808b 0x960b8800310ca)) (q (w 0x1aec1d781d30d79 0x754012854b0776 0x17e02e801702e2 0x1d9404a8ab30171) (w 0x1f9c1dd8259053e 0xc00c802500be 0xadc1304025802e 0x22b40cc89c280bf))) (q (q (w 0xe0c1cf85730b7e 0x1a243b2877302be 0xeec1d781dd0536 0x119c20e81410762) (w 0x1ec011865480f7 0x1b14011c1ef0dc6 0x9400b805d03c2 0x1a1a03dc003023a)) (q (w 0x17c172825d145a 0x2204372405f823a 0x21f202fc35100be 0x152c3368097827a) (w 0x1ec259805f014b 0x17e012800300ba 0x1ee02f82990d89 0x1c403d84b30149))))) (q (q (q (q (w 0x17e012805d00be 0xc127811d0061 0x1c605680028063 0xdc159407b80be) (w 0xeec0e8803d05c6 0x14ac253824f1202 0x1e5a01bc0650dc6 0x75409e8037053e)) (q (w 0x5c02e803100f6 0x70201bc05f0006 0xa2410a8701099a 0x1e6c53385c30bc2) (w 0x94343813d0fce 0xdc001805f120e 0xa242d0407b80ba 0x1ec001824f0776))) (q (q (w 0x1f9c344805f002e 0x1f9c344829f004a 0x12cc03d8097004a 0x239a012c05d006e) (w 0x17e343803794e2 0x1ee01280030032 0x1ec0f48281035d 0xc02f8003068a)) (q (w 0xdc001405f804a 0x1b942f08152806f 0x764516836f0b86 0x1e5439c84b314ca) (w 0x940018017006e 0x17c2358171068a 0x474011403780ba 0x5c4001801700ba)))) (q (q (q (w 0xdc0ea86c50532 0x17e1e286b48047 0x9400b80230a96 0xbaa011c03700ba) (w 0x93c08e82e5032e 0x8c3f380091046 0x15434340098006 0x260118009006f)) (q (w 0x22c1dd83690e5d 0xc1698017011a 0x8c012873b053e 0x5c1e280090fce) (w 0x3cc3ca40098012 0x1e6c3e385c30bc2 0x17c439d40558e72 0x294c02a83c5027a))) (q (q (w 0x9401187e70012 0x61a004c05d002e 0x8e0018345038a 0x1742a580090c79) (w 0x941e18164804b 0x9601180090252 0x94094854b0549 0x96004805d0046)) (q (w 0xaca02ac20901c1 0x1ee17182eb0242 0x22e38082b703e9 0x25e159811105c9) (w 0x93403d81f11052 0xa1c056c037014b 0x152045c0370116 0x22c0388065145a))))))) (q (q (q (w 0x15602e8003004a 0xa7c045c9070f35 0xc01287e700aa 0x18cc04d859e80ab) (w 0x941e4861f0776 0x5c02a80030012 0x2e614f8332804b 0x1f9c0048017004a)) (q (w 0x17c4199402580aa 0x1f9c02a8025027a 0x2600b805d0012 0x9612c825d0d0d) (w 0x19c415b82470381 0x1a245f5870280ab 0x4743f3829b0882 0xa6c19940c18006))) (q (q (w 0x3043f38023002e 0x2042b081348183 0x1ecc0e485f90bc2 0x12cc059881d133a) (w 0x50401f80bb0f2e 0x11ec14d87290c32 0x5c060829b0666 0x1f9c02e80230012)) (w 0x818532 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5050849863802034966606782434320407),(1,1867968),(3,720660612707876892),(4,15301664813),(7,106115154387097),(9,4320623719316510290869496960090140),(10,532533),(11,1867872),(12,106114214731804),(13,16711589932),(14,5111783751740212099404209286619161),(15,15301812329),(16,9298280477633396088857),(17,125356406145069),(18,869296443176714280),(19,1459212463857270853),(20,16978903068),(21,8117526761967437840412),(22,684613671800193048),(23,106111261671477),(24,1026931228107022364),(25,102266661347357),(26,139102516781100),(27,99517077585960),(28,1135009369000681517),(30,14228562004),(31,974901),(32,8154384215270994616364),(33,79724055724060),(34,1135043453592641565),(35,9462710300),(36,14228652116),(37,7859236301294742634524),(38,15301812309),(39,99513855737880),(40,8154420259462920798266),(41,8449568162992671105068),(42,7464404629779766763682850429943848),(43,544757999965028712142270005344),(44,869296443176157224),(45,7932969239342593810580),(46,1867876),(47,900818889641566260),(48,8449514115398290841644),(49,756688308402921512),(50,12953510069),(51,9150580473189266030620),(52,9335083949869669720108),(53,1532087),(55,8449626719125890236441),(56,125356473254000),(57,9298023796643555967029),(58,104464209018982),(59,9298154425778942476384),(61,106115221553180),(64,125356405596205),(66,117108256800796),(67,837753101963763736),(68,207993875130472238561800372230),(69,1135013221117165688),(70,99516071190556),(71,117108257234972),(72,120959231852572),(75,869295893823750172),(76,106114952700024),(77,117110136283164),(79,66498779310617143466623004),(80,106111261671453),(81,106114952658973),(82,106115020169244),(83,111229993903075750821863465),(84,869294244153262124),(85,8117553768722198593564),(86,869294241938210844),(87,842270996517191708),(88,125906229436460),(90,139100503080984),(91,74961333875425490328551520),(92,9297843626819937738781),(95,12148056108),(97,106114751537196),(98,8117553768172040126492),(102,136349643186249),(103,8117526766917120065580),(104,13577659384309085962320),(105,102815008776220),(107,120409073868828),(109,119857371897885),(110,76169447637446418009260060),(113,139099495530524),(114,14831845404),(115,1139527815860781100),(116,9335079438566816063517),(117,990879889287708700),(118,990879889287643164),(122,13577659419493793628264),(123,1135024214824157280),(124,864793391425650717),(125,116556353511489),(127,116561118437473),(128,124259512238235),(129,9297974232858398916633),(130,1062975417147826278),(133,990901879922860128),(134,126035128849273411609141289),(136,106113677910044),(139,138550948823105),(140,60755754297986471633977372),(142,106113677860892),(143,1135023667216056444),(144,106113677795356),(146,7859195765048262533213),(147,76169447903192337773199462),(148,12080840756),(149,106113677860960),(150,106113677795424),(152,7121285486749557260391),(155,1135024216971411509),(163,11342749740),(165,58337459954917690787545133),(167,1067479020064022676),(168,121510329843740),(170,15369281580),(172,1031429877985493056),(174,117110941851801),(177,88520954478620),(179,96218610196582),(180,125907571744870),(181,8781695138456392818790),(186,106113677393948),(187,102816485154860),(190,76166901973243554691612712),(191,1139531116207931488),(196,5704785945),(198,1017934476763349170),(200,102816082649132),(201,37783396483985288825479204),(202,6862972514674452561964),(207,139094663798829),(208,95668316930076),(211,1067469672066744364),(212,130304007315500),(213,136352327729205),(214,1062946280492531756),(215,102266661453853),(216,1062942981554798636),(218,954873085051469896),(223,106115020038188),(224,15973490875),(225,106114684551312),(226,1581243),(227,117111478722604),(228,36574175462412936437669929),(229,8449509606301105332326),(234,917544),(244,106115422822553),(245,106114751733804),(246,139104127590444),(251,940942028867029693286547423300),(253,8117288049746173591580),(254,869295895031840812),(255,125907034874009),(262,1121502420355350556),(265,869291496448401436),(266,13577312605488040747049),(273,136353737048184),(274,4649875533023782958028769370818102380554715164),(276,100617461989524),(277,16980418604),(278,911200342216918585003840700457),(279,130307497500716),(282,106115154255916),(283,138550545227821),(288,116561118437488),(291,911196109353060840768545849448),(298,125908242833556),(299,1031441426146467993),(308,8707700966340850450476),(312,3911115113777477517381),(315,16980336736),(328,9298149910631490461749),(339,138554371571757),(340,111225640025578960064978985),(341,1135043458022441005),(342,900818889641467956),(343,76171477085565691886043164),(345,12953575568),(346,100067638714487),(347,12953575611),(349,869295894964207644),(350,12953575607),(352,12953575583),(354,1135012671293653037),(356,995394480138256412),(358,121510330736668),(364,435803255473469442647319289900),(367,6789217052029919100973),(374,121510732496924),(375,121509792972828),(376,6024408029973881745890544894492710),(377,13135108667724278554660),(380,12482682909),(381,83571205996568),(384,1139536613565079654),(385,7121285486197787639852),(386,106114751643692),(388,238),(391,940903648719181156347041259642),(392,16979460192),(393,7121298989300558536748),(395,990879889219747868),(396,14362935495),(397,954873082366861397),(398,12013019161),(403,1783483732595408962),(406,11437445226701668032534),(407,1031423832416747564),(408,1031427131152957484),(409,1134990677303566433),(410,138551350435885),(411,190),(414,8154023897059201384501),(415,138554371768539),(416,76170481051470903827701824),(418,12080578612),(421,13422764057),(422,76170886956408315099004973),(424,1581239),(429,1031427131354554412),(430,12080021529),(431,1806001730732261442),(433,954873080286290004),(434,614076597166927524316241395756),(435,103),(440,16040452198),(442,1135023662652399713),(443,12752117862),(444,114912723607648),(445,114912455172192),(448,139103590629589),(451,121510733455388),(454,869295343664463900),(456,7708197127078654145447116806094949),(457,121504357154844),(460,837769594638180406),(464,138551351017525),(465,139103053766684),(466,136353669718103),(467,138551351525421),(469,126035128867289459990429732),(470,16980287516),(473,1134975283939385449),(483,1062975420436488236),(488,102262970974253),(491,1711436585126076507),(498,121510733455456),(499,139103053766752),(501,8707894634869057962028),(503,990879888884989980),(506,15973490871),(510,2072604),(512,97318121750572),(518,1693419988264558633),(522,14765260896),(524,120960239009888),(529,1062975421309165612),(530,15369789542),(534,16979329052),(538,13134590746069945851940),(545,8744788135111842758700),(546,8449433037409784758374),(571,810731501515186228),(580,128108474212454),(581,128108473950310),(583,118211795820646),(593,117110539198508),(594,959366234485768236),(597,1711436585059000412),(620,968380035038970009),(629,9150652539580336504876),(657,16980336853),(675,3481959),(678,3481897),(680,125908377288857),(685,3481969),(700,257507548283359593711190442004),(701,125909249630377),(706,3383607),(721,3252549),(742,119860459208768),(744,119860996178004),(745,1396149973036736534),(754,990909029164671124),(757,1026913082406707240),(765,1135012669414613016),(767,3416445),(769,959350293513076760),(791,767592950393370124673956110389),(797,106114550341785),(833,64986551989824697889136788),(860,119860459110452),(888,139104060285024),(914,1121506821087338598),(935,136354073247864),(937,138553096503420),(950,121510330073116),(959,12282405017),(968,138555109081153),(977,1062975420436652134),(978,117657945710689),(985,4464580470439084851220),(990,8449478082752980951085),(993,3481957),(997,3383655),(1009,3547445),(1011,16980410413),(1016,1071982616738316390),(1026,16711983206),(1030,833265447134036008),(1038,1693419988264558693),(1042,3416421),(1044,106114751733918),(1045,11363649243207575085076),(1052,1396149973036736550),(1055,1387138925356941332),(1061,1117002666804518937),(1083,13208364209366676987945),(1088,16711688345),(1094,125906229543060),(1103,1031441426146426982),(1111,8449437544858776813670),(1116,119859250946199),(1118,100617462104217),(1119,1062975417483559014),(1187,954863184681639990),(1201,125908376952934),(1211,117657945710677),(1222,2292179711696774707165239630397465),(1230,15532703507747539623977),(1234,138551351525429),(1237,9335169524312118607992),(1239,7261835532766731215143489757323300),(1265,74960485181075215837495444),(1266,106115154485396),(1275,990908476992716921),(1278,1135023662652399641),(1279,107599010176718108034105380),(1280,12148088985),(1290,138551350435869),(1309,16711688375),(1317,1031433177661751398),(1319,119860459159610),(1337,16711688361),(1340,16980484301),(1344,136901345747046),(1354,116558434082913),(1365,117659824758903),(1374,1135033010379825176),(1388,1031441426146566246),(1397,1031445275242553492),(1401,102816686710932),(1411,1135012671294603304),(1412,120960574890132),(1418,1135012671427887157),(1423,1116976278525452373),(1426,89464348029142592689324040),(1456,139104864895072),(1458,107598567396306946577735716),(1464,1786060),(1474,111225787599528249327460393),(1488,1139532215987372060),(1502,109959283810345),(1505,1117018610058854465),(1507,124258908332215),(1512,1139547059998621724),(1522,1135009371953569832),(1531,2072789),(1533,138550545227805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1abc15b80f505c1 0x20742fa855b0512 0x47402c800f056a 0x7c094866d0972) (w 0x1b2402e80030d8a 0x3e01180810fce 0x64c2f084111709 0x2ce23d813d133a)) (q (w 0x1f9c364800f0d8a 0x204011801700ba 0x19b40f48032801f 0x20400780030252) (w 0x1ab41dd81c8801f 0x178415484cd07ea 0x3c36284b3133a 0x1740118003002e))) (q (q (w 0x2b4001400f8102 0x2a040224023801e 0x3c0048023006e 0x29400740238fce) (w 0xf1439d40338006 0x2e4500800e806f 0x1f9c0118033002e 0x2bcc14486708067)) (q (w 0x20341dd867b012a 0xcc3f3868905a6 0x8c00b8003001e 0x5c011803300c6) (w 0xce3f387968047 0xc2022c071001d 0xc60078033053e 0x5c01883c90c79)))) (q (q (q (w 0xf1439b4031808a 0xc600b80450062 0xfbc00383cf1171 0x874002800b018e) (w 0x93c08e808d15e6 0x1e0748016800b 0x3c00187e70115 0x29c0e083d08017)) (q (w 0xf41ed810d0bbe 0x8c23c800f0006 0xc400b800b00ba 0xf5c1ee82708067) (w 0x17fc0868435085e 0x12cc09e85df104a 0x704155404588f2 0x1c940228215099a))) (q (q (w 0x1161c4831f0a42 0x18e31f898d0e71 0x114031825105bd 0xc019809b000a) (w 0x12cc09e800f0012 0x17401181d908f2 0xa7c018800b002e 0x14001400b8016)) (q (w 0x5c0058a95001e 0x27941d686e68067 0xcc1c4809b0392 0x8c007800300ba) (w 0xdd2019c0310016 0xcc00b800b000e 0x1b9c0938332800f 0x1c1c481c90fce))))) (q (q (q (q (w 0x17400780090006 0x5c018800b0046 0x2c01180310166 0x1ea003c05d002e) (w 0x7ac5e8800984b6 0x22005c0e30a5a 0x2c344879b03d6 0xa2004c003000e)) (q (w 0x74320400b800e 0x1e6c3b280dd041a 0x1741a280090016 0x38a004c0070006) (w 0x5c54a80030032 0x5c1dd87608017 0x10c0d481c2801f 0x1fc5d0852f07de))) (q (q (w 0x13435d86d91056 0x3c40e85f90fc6 0x17408e8235056a 0x3e0058003000e) (w 0x1ec06180970609 0x641a882648033 0xc0058171001e 0x84a005c50b000e)) (q (w 0x2c1ba400f83d6 0x28c004c0170012 0x71417c400b8006 0x1aea011c003003b) (w 0x2c01180298776 0xeb2004c009002e 0x148c01a86b9003a 0x1a22005c0070006)))) (q (q (q (w 0x2d92011c79b14e6 0x1f2c3e1887709b6 0x20ac2bc857d0b02 0x10740fc8479027e) (w 0x26bc5b2403182be 0x1624412854d0a8e 0xbc2019c41d0b0e 0x2f40008b250706)) (q (w 0x57c0188033065a 0x7e423c813f083a 0x8c3cb80dd0042 0x190402e8017000e) (w 0x1b24001879b1102 0x1b9a000c0090016 0x8402e80311476 0x190401180010106))) (q (q (w 0x5c3cd87971102 0x2400586c90006 0x1d4c05583048003 0x47402582e70eda) (w 0x1f40444021811e 0xa8c41c85d302b6 0x1ecc2f685850042 0xe343738797103a)) (q (w 0xfc39486190712 0x1a2409f847b0176 0xc0038001001e 0x174004800b0d92) (w 0x8419980168043 0x6004800b0002 0xc0a00ec01d0d91 0x7400040218262)))))) (q (q (q (q (q (w 0x600180090016 0x69a004c3bb034d 0x5c073804f077a 0x14aa005c0070a56) (w 0x2c00b8bf70012 0x4740fe4009800e 0x6fc320400b80f6 0x1c00080090006)) (q (w 0x5c00080090206 0x96c31f4001800e 0x187a004c0250c3e 0x76005807b03d6) (w 0x1c00180098012 0x152011c0170776 0x156c0ea85eb050a 0x47401f850d0bea))) (q (q (w 0x4001825900b2 0x4440908012804b 0xe0c1c84013856e 0x35c5b840318f4a) (w 0x12bc018403384e6 0x20942ff860303aa 0x188c01f850d0bde 0x17400f80250c66)) (q (w 0xc00380230012 0xb82004c0170002 0x72009c2b70026 0x2600380030012) (w 0x200ec29d0c45 0xcfc0d6401f8516 0x64413a814701b6 0xadc189863b022a)))) (q (q (q (w 0x19b40f5801f035e 0x14840038003053a 0x4004801d0002 0x401780028013) (w 0x1bfa00fc345003b 0x40018285038a 0x168c1e280268047 0xbcc1eb83dd064e)) (q (w 0x12bc4ff8193086a 0x209409f80230776 0xad428685ef0bfe 0x11ec00b80030486) (w 0x1740008009003e 0xfbc04786ba8047 0x1aea012c3d507b6 0x27fc1ed82f5024a))) (q (q (w 0x17bc25788250756 0x1ad2013c47b0a1a 0x16341af82f70232 0x1aec17a82a1011e) (w 0x149c11281f70a3e 0xf5c35988250956 0x14342f785ff095e 0xbc0238024805f)) (q (w 0x8c36280270266 0xad400382d3023a 0x11ec00b80030486 0x1740008009003e) (w 0x70431d82468047 0x342013c2b706ee 0x17c18f827106da 0x7dc1eb80318776))))) (q (q (q (q (w 0xadc14e86c5095e 0xf7c14584ab035e 0x20942ff855b0046 0xad428685ef0bea) (w 0x5c00080030486 0x2402e801f08f6 0x18cc30183ee8047 0x10c09082d90082)) (q (w 0x81c05780330186 0xa7415e82850c4e 0xb4c011862304ca 0x142c0b880070006) (w 0x8e004801f0002 0x180c2f280c3015d 0x18cc1ea82f50026 0x18f41dd819313fe))) (q (q (w 0x17bc412800b0c4e 0x11ec01f850d050a 0xad2005c29d027e 0x4cc0178aab09b2) (w 0x47423d82d30326 0x3f406540138d8a 0xacc07582e1060a 0x9435d8043011e)) (q (w 0x4c08e83d507b6 0x12ac01881f68027 0x20942ff855b07ae 0xad428685ef0bea) (w 0x8423d83df095e 0x5c414586af056e 0x2c31186c50026 0x174004801f0046)))) (q (q (q (w 0x40038003002e 0x5c1e4801c8013 0x2405d81290012 0x2e0df863c8013) (w 0xc00381bf0011 0x2a540e3862c8027 0x13c00b83c50026 0xb2009c0070012)) (q (w 0xb6c0fd401d8a06 0x12c033401f8566 0xef43b1809b003e 0xcdc00d801905b6) (w 0x1c00480030026 0xa2c2524003802e 0x4c00183bd0ec6 0x1c00d80170002))) (q (q (w 0xc3406740018012 0x2001c09b059a 0x600b80130792 0x293a003c29701f1) (w 0x109c0004009870e 0x5e0e286ae8027 0xc2c1a6401b8516 0x1094245814d0876)) (q (w 0xc004401f8002 0x26c197833115d6 0x147c18740098002 0x26c058832f0012) (w 0x81444640098002 0x2b6408540218002 0x54404d817507de 0x142011c3c90002))))))) (q (q (q (q (q (q (w 0xcbc1e38aeb045e 0xa7c04e828b0002 0xd7401183c9038a 0x2bac00180668047) (w 0xe000809b065e 0x26c00180210555 0x2c444f884a8007 0x1dc2012c29f0002)) (q (w 0x2b6439c80b7076a 0xc00080bb004a 0x1ba001c023068a 0xb1418e84fd070a) (w 0x8e00084250d62 0x4058809b13c5 0xb64b18000804b 0x19ca012c0bb004a))) (q (q (w 0x7e012801f052a 0x5c41338af3074d 0x2ec04d8025003e 0x99c1ad8006803f) (w 0xa7c00080bb005a 0xe0018023003e 0xf1c575822f00ed 0x63200fc001065e)) (q (w 0x1cea011c3e5070a 0x1b243cd8ad90796 0x15a001c0010006 0x96095808f02a2) (w 0x43d18093029d 0x1ad41e28344805f 0x110c211402f805e 0x421280230063)))) (q (q (q (w 0x8c27d85508047 0x22ba011c001005e 0x16c341882902ce 0x412c808f023a) (w 0x1abc2ad80268067 0x103424082890bea 0xb433686c5096e 0x8e1a282b50046)) (q (w 0x1abc14b81510055 0x1ac4162802f04fe 0x8e00186230046 0x22013c1ff0001) (w 0x10342f785ff0516 0xb400586270c3e 0x189a005c01d0946 0x18fc0058289038a))) (q (q (w 0x2e011800302ba 0xa5431484a3010d 0x2f94339401d8c52 0x17fc00380088057) (w 0xac5de850d0bde 0xe6436740098a06 0x13c19880530012 0x2c00e802d012a)) (q (w 0x2600080230006 0x1baa015cad90001 0x25414a82890042 0x8c005801d0012) (w 0x7fc36440098006 0xf143cd400b8002 0xa4c04a801e803b 0x2c38e801d010a))))) (q (q (q (q (w 0x1b24320802b0e76 0x2f1a001c0030012 0xd440014009870a 0x109400480308017) (w 0x2c35881170002 0x2c35882950006 0x53400040098d92 0x7618580008017)) (q (w 0x200fc22f0001 0x10ec000402182ae 0xae3de80008047 0x2017c9ab0001) (w 0x154400040318662 0xfe55e8000806b 0x2020cbc30001 0x12240004045913e))) (q (q (w 0x1365258000808f 0x2027c4250001 0x1fc40004051917e 0x156245800080a7) (w 0x202bc3010001 0x201400040598af6 0x176222800080b7 0x202fc22b0001)) (q (w 0x1e8c0004063820a 0x1be12a800080cf 0x2038c1690001 0x108c0004077829e) (w 0x1f61f5800080f7 0x2040c4eb0001 0x8b4000408383da 0x1860308000810f)))) (q (q (q (w 0x2044c1550001 0x95c000406980d2 0x24e0e580008117 0x204ac3810001) (w 0x4c0be400182b2 0x27401082288027 0x25e020871a8043 0xe00180210011)) (q (w 0xa004c01d054d 0x2c24012400380b6 0x8a00ec08f02a2 0x15402780510012) (w 0xd2c066862c8013 0x62010c7a5091e 0x82414e802d04ca 0x1141a585fa8033))) (q (q (w 0xc14d80030032 0xa6c00c81aa8047 0x6604480030046 0x5d420c837b0295) (w 0xa6c00c402382a2 0xa00cc5210006 0xa6401140258536 0x224009817104ca)) (q (w 0x1c74104831f008a 0x19041a58019002a 0x71438140138032 0xc01080128047) (w 0xd4400c822317ee 0x4dc14e82ae8027 0x54009871d005a 0xd440d540138006)))))) (q (q (q (q (q (w 0x8653c8b708033 0x4e02d8bf70025 0x11202ac01500e5 0xe1c5b840458112) (w 0x23c08e804b013e 0xf14377404b8026 0x114142829d0096 0x2261f284148097)) (q (w 0x4c025829d0039 0x740168054803b 0xe1401a404b8006 0x740258136806b) (w 0x11401b401d8006 0xacc03a4045803a 0xe1c06283ef0086 0x12e009811d011e))) (q (q (w 0xe8200fc01f0ea5 0x7c03d4055838a 0x9e438e812b0112 0x7402280550e06) (w 0x760018013009e 0x1ea00fc29d0095 0x7e027801f0102 0xb400f804100e5)) (q (w 0x7e00e879b0006 0x1e6c00f829d0109 0x760098003003a 0xc64026817b0011) (w 0x22c08e803305c2 0x72004c01304b2 0xa64004401f804a 0x1dc03340098006)))) (q (q (q (w 0x4ec41f807f006e 0x1f8c15b80090d12 0x1e5c1d9850d0bf2 0xc01c80030a06) (w 0x2600e801f0dce 0x7400483350005 0x24012879a8013 0xa6c07b4009803a)) (q (w 0xc00e80130256 0x59c029401f8012 0xc00f8136804b 0xe2004c06b0012) (w 0x7400180090536 0x4c01a80948007 0x142001c05b0006 0x18454a40098016))) (q (q (w 0xa6c00183630006 0xc3b280030d76 0x4e1b880248017 0xa2005c3bb0015) (w 0x18bc3ac401d8006 0x16140278047074a 0x743b0840d0bda 0x2c001867b056a)) (q (w 0x251c1dd800306c6 0xa641fe400b8006 0x2e005801d00be 0x2c1dd80030079) (w 0x2c00180fe8017 0x7614c805e8017 0x9a200fc189007d 0x18c00881b10062))))) (q (q (q (q (w 0x13c04180bf00d2 0x1e6c00580988023 0x1d8a012c0710016 0x9439c80030772) (w 0x23403740258016 0x25a014c04f09fa 0x96005879b004a 0x940058bd10a61)) (q (w 0xbc1d1852c805b 0xb60058025005a 0x940058345003a 0x1d8c0138b1e803b) (w 0xa4c008402f8006 0x74016802f0e36 0x162005c00b004a 0x6a403e4011809e))) (q (q (w 0x100406980ed001a 0x10c0ca400d85b2 0x6841b282c10566 0x7600581c50026) (w 0x5e3648289002d 0x5c01c81c50055 0x760e2801d002f 0x71400e8017001d)) (q (w 0x5e23b86b0801f 0x122006c3410019 0x12200ec003055a 0x68400a8003001a) (w 0x744d2801d0026 0x7419a801d0742 0x360058011001e 0x2c0ba82c90829)))) (q (q (q (w 0x58c1648316801f 0x3c16280170023 0x3e00580030d76 0xbbc1c9833d0ba1) (w 0xb4c001809105da 0x122009c00f0016 0xd04148401d92ee 0x740b18015004b)) (q (w 0x11c001804f0c5e 0x2c5420685ed0b0a 0xc12082b5160e 0x1241df8708803b) (w 0x4c00e80150006 0x36005800d001e 0x3400d82970d61 0x8c38e400f8d92))) (q (q (w 0x3414e828f0506 0x1c418d400d801e 0x3e0068003007a 0x16054829f0009) (w 0x4e0b180e5062d 0xa200dc2950dd5 0xa2400d401d840a 0x2c00780050026)) (q (w 0x34007801d001a 0x6c0bb80068037 0x2c006800f000a 0xbea002c01b053e) (w 0xc3b281bf0786 0x1e002800b001a 0x4c13e81770e05 0x2c003871d023e)))))))) (q (q (q (q (q (w 0x1e0018005001a 0x1902007c00313f9 0x72007c00f004e 0x47c13d87030526) (w 0x14003800f0e3a 0x2dc2002c003001a 0xacc096837b02fe 0x2c0028057066e)) (q (w 0x3653c86f0800f 0x3e00182ad0d75 0x1c007819f00bd 0x1ac2003c00b000a) (w 0x10b4007c2990526 0x2c002800700be 0x7141438a4e800f 0x17c2168277001a))) (q (q (w 0x14b41f380208027 0x2c00280070012 0x17d42ad8086800f 0x14a4184850d099a) (w 0x1734240850307ce 0x2600686cf0ce6 0x2402f82930859 0x141888013000e)) (q (w 0xbbc3a740058016 0xacc1bc874e800f 0x10640058005066e 0x3600280988013) (w 0x1e6a004c00b0011 0x402006c005001a 0x3b41f782bb041e 0x1064159806d00f2)))) (q (q (q (w 0x4e0ba82ed066e 0x2c00981750011 0x13c0098007009e 0x1e002800b001a) (w 0x1c00280a10f35 0x1c3c8871a800f 0x2c0028b61000a 0x5aa003c351000b)) (q (w 0x2a52004c04f06e2 0xd044fb400b8006 0x2c0d080150006 0x5c00280470012) (w 0x2600180070092 0x12400483bf0369 0x5c14e8003000e 0xc0038049023e))) (q (q (w 0x24c01d805c8013 0xc07d80108017 0xaba006c6b1046e 0xc012401181f6) (w 0x340088163002a 0x240058003000e 0x2fec3584009800a 0x260038009142a)) (q (w 0x194024801f0001 0x1dfc00180050012 0x122000c0050012 0x1405a80070786) (w 0x2004c0030002 0x1c07f400b80be 0x3c000842d0006 0x22000c0070016))))) (q (w 0x600280010efe 0x1400080190689 0x62445e863e8013 0x43b180070e36) (w 0x1400482030006 0x36700b6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h63 h64 h66 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u57 Z1251 57),Z2374,Z3875⟩,⟨Z450,(R u30 Z1505 30),Z2665,Z3993⟩,⟨(R u71 Z748 71),Z1750,(R u57 Z3002 57),Z4062⟩,⟨Z1010,(R u57 Z2074 57),Z3568,(R Z4152 u63 63)⟩⟩,⟨⟨Z158,(R Z1362 u28 28),(R u57 Z2497 57),Z3941⟩,⟨Z496,(R u30 Z1521 30),(R u37 Z2703 37),Z4010⟩,⟨Z798,Z1822,Z3158,Z4085⟩,⟨Z1109,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3632,Z1109⟩⟩,⟨⟨(R u66 Z285 66),Z1425,Z2612,Z3958⟩,⟨(R Z567 u28 28),Z1589,Z2798,Z4028⟩,⟨Z882,(R u101 Z1895 101),Z3321,Z4115⟩,⟨(R u71 Z1163 71),(R u44 Z2238 44),Z3776,(R u71 Z1163 71)⟩⟩,⟨⟨Z334,Z1441,(R Z2646 u123 123),Z3975⟩,⟨Z679,(R Z1653 u94 94),Z2882,Z4045⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z3397,(R Z4136 u120 120)⟩,⟨Z1201,Z2346,Z3828,Z1201⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1288,Z2378,Z3897⟩,⟨(R Z462 u2 2),(R u30 Z1509 30),Z2676,Z3997⟩,⟨Z776,(R u66 Z1754 66),(R u57 Z3015 57),Z4067⟩,⟨Z1019,Z2117,Z3577,Z4156⟩⟩,⟨⟨(R u66 Z178 66),(R Z1366 u28 28),(R Z2562 u58 58),Z3945⟩,⟨Z515,Z1559,Z2754,Z4015⟩,⟨Z802,Z1845,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4099⟩,⟨Z1118,(R u44 Z2226 44),Z3651,Z1118⟩⟩,⟨⟨(R u66 Z291 66),Z1429,Z2619,Z3962⟩,⟨(R Z594 u108 108),Z1594,(R (R Z2802 u117 117) u120 120),Z4032⟩,⟨Z903,(R u37 Z1911 37),Z3328,(R Z4124 u120 120)⟩,⟨(R u71 Z1171 71),(R u44 Z2242 44),Z3784,(R u71 Z1171 71)⟩⟩,⟨⟨Z360,Z1447,Z2650,(R Z3979 u63 63)⟩,⟨(R Z699 u94 94),(R Z1657 u128 128),(R u57 Z2920 57),(R Z4049 u63 63)⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z3432,Z4140⟩,⟨Z1213,Z2359,Z3835,Z1213⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1322,(R u44 Z2446 44),Z3921⟩,⟨(R u66 Z480 66),(R u30 Z1513 30),Z2683,Z4001⟩,⟨Z787,Z1765,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4071⟩,⟨Z1051,(R (R Z2167 u108 108) u122 122),Z3610,Z4160⟩⟩,⟨⟨(R u66 Z182 66),(R Z1390 u123 123),Z2568,Z3950⟩,⟨Z538,Z1580,Z2765,Z4019⟩,⟨Z809,(R Z1869 u108 108),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4106⟩,⟨(R Z1127 u94 94),(R u44 Z2230 44),Z3665,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z315 7),Z1433,Z2627,Z3966⟩,⟨(R Z598 u108 108),Z1600,Z2813,Z4036⟩,⟨(R u66 Z907 66),(R u101 Z1935 101),Z3351,Z4128⟩,⟨Z1182,(R u101 Z2320 101),Z3811,Z1182⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1495 u94 94) u125 125),Z2656,Z3983⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z4054⟩,⟨Z970,Z2031,Z3506,Z4144⟩,⟨Z1225,Z2366,Z3860,Z1225⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1338 u122 122),(R (R Z2487 u108 108) u128 128),Z3935⟩,⟨(R u66 Z484 66),(R u30 Z1517 30),Z2693,Z4006⟩,⟨Z794,(R (R Z1813 u67 67) u97 97),(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z4075 u120 120)⟩,⟨(R u30 Z1091 30),(R u44 Z2179 44),Z3616,(R (R Z4164 u63 63) u120 120)⟩⟩,⟨⟨Z186,Z1421,Z2590,Z3954⟩,⟨(R (R Z545 u67 67) u73 73),Z1584,Z2771,Z4024⟩,⟨Z868,(R u37 Z1880 37),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4111⟩,⟨(R u7 Z1139 7),(R u44 Z2234 44),Z3691,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1437,(R Z2641 u123 123),Z3971⟩,⟨(R (R Z646 u69 69) u73 73),Z1637,(R (R Z2856 u117 117) u120 120),Z4041⟩,⟨Z917,(R u101 Z1940 101),Z3384,Z4132⟩,⟨Z1195,Z2335,Z3823,Z1195⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1501 30),Z2660,Z3989⟩,⟨(R u71 Z736 71),Z1726,(R u121 Z2943 121),Z4058⟩,⟨(R Z996 u28 28),Z2052,Z3512,Z4148⟩,⟨(R u57 Z1239 57),Z2370,Z3864,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u121 Z1265 121),Z2375,Z3876⟩,⟨Z452,(R u30 Z1506 30),Z2666,Z3994⟩,⟨Z758,(R u66 Z1751 66),(R u57 Z3003 57),Z4063⟩,⟨Z1012,(R u121 Z2093 121),Z3570,Z4153⟩⟩,⟨⟨Z160,(R Z1363 u28 28),(R u57 Z2503 57),Z3942⟩,⟨Z499,Z1553,(R u37 Z2712 37),Z4011⟩,⟨Z799,Z1825,(R u30 Z3167 30),Z4087⟩,⟨Z1112,(R (R Z2222 u111 111) u123 123),Z3635,Z1112⟩⟩,⟨⟨Z287,Z1426,Z2615,(R Z3959 u63 63)⟩,⟨Z573,Z1590,Z2799,Z4029⟩,⟨(R Z889 u2 2),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3322,Z4116⟩,⟨(R u71 Z1165 71),(R u44 Z2239 44),Z3778,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1442,Z2647,(R Z3976 u120 120)⟩,⟨Z680,(R (R Z1654 u94 94) u128 128),(R Z2884 u64 64),(R Z4046 u120 120)⟩,⟨Z943,(R u37 (R u7 Z1974 7) 37),Z3412,Z4137⟩,⟨Z1202,Z2348,Z3829,Z1202⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z1312 u28 28) u58 58),Z2380,Z3901⟩,⟨(R u66 Z477 66),(R u30 Z1510 30),Z2677,(R Z3998 u63 63)⟩,⟨Z777,Z1755,Z3052,Z4068⟩,⟨Z1020,Z2126,Z3579,(R Z4157 u63 63)⟩⟩,⟨⟨(R u66 Z179 66),Z1373,(R Z2563 u58 58),Z3946⟩,⟨Z525,Z1564,Z2758,(R Z4016 u63 63)⟩,⟨Z803,(R Z1866 u108 108),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4103⟩,⟨(R Z1123 u94 94),(R u44 Z2227 44),Z3653,(R Z1123 u94 94)⟩⟩,⟨⟨Z293,Z1430,Z2621,Z3963⟩,⟨(R Z595 u108 108),Z1595,(R (R Z2803 u117 117) u120 120),(R Z4033 u63 63)⟩,⟨(R u66 Z904 66),(R u101 Z1932 101),Z3331,(R Z4125 u120 120)⟩,⟨(R u71 Z1172 71),(R u44 Z2243 44),Z3786,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1485,Z2651,Z3980⟩,⟨(R Z701 u94 94),(R (R Z1658 u94 94) u128 128),(R u57 Z2922 57),Z4050⟩,⟨Z961,Z2011,Z3436,Z4141⟩,⟨Z1219,Z2361,Z3854,Z1219⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1328,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3923⟩,⟨(R u66 Z481 66),(R u30 Z1514 30),Z2687,Z4002⟩,⟨Z788,Z1773,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z4072⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R Z2168 u122 122),Z3613,(R Z4161 u63 63)⟩⟩,⟨⟨(R u66 Z183 66),(R Z1391 u123 123),Z2579,Z3951⟩,⟨(R (R Z540 u67 67) u73 73),Z1581,Z2766,Z4020⟩,⟨Z864,(R Z1870 u108 108),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4107⟩,⟨(R Z1128 u94 94),(R u44 Z2231 44),Z3666,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z316 7),Z1434,Z2632,Z3968⟩,⟨Z628,Z1606,(R Z2832 u63 63),Z4038⟩,⟨Z908,(R u101 Z1936 101),Z3352,Z4129⟩,⟨Z1189,(R (R Z2325 u111 111) u125 125),Z3818,Z1189⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1496 u94 94) u125 125),Z2657,Z3984⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z4055⟩,⟨(R Z992 u28 28),Z2033,Z3508,Z4145⟩,⟨(R Z1231 u120 120),Z2367,Z3861,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1339 u94 94) u122 122),Z2488,(R Z3937 u63 63)⟩,⟨Z485,(R u30 Z1518 30),(R Z2694 u120 120),Z4007⟩,⟨Z795,(R (R Z1814 u67 67) u97 97),(R u57 Z3110 57),Z4076⟩,⟨Z1103,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3617,Z4165⟩⟩,⟨⟨Z187,Z1422,(R Z2591 u122 122),Z3955⟩,⟨Z546,Z1585,Z2777,Z4025⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4112⟩,⟨(R u7 Z1148 7),(R u44 Z2235 44),Z3696,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1438,(R Z2642 u123 123),Z3972⟩,⟨(R (R Z647 u69 69) u73 73),Z1638,Z2863,Z4042⟩,⟨Z919,(R u101 Z1941 101),Z3385,Z4133⟩,⟨Z1197,Z2341,Z3825,Z1197⟩⟩,⟨⟨Z386,(R u30 Z1502 30),Z2662,Z3990⟩,⟨(R u71 Z739 71),Z1729,(R u121 Z2944 121),Z4059⟩,⟨Z997,Z2055,Z3515,(R Z4149 u120 120)⟩,⟨(R u57 Z1242 57),Z2371,Z3866,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u121 Z1268 121),Z2376,Z3877⟩,⟨Z456,(R u30 Z1507 30),Z2667,(R Z3995 u120 120)⟩,⟨Z770,Z1752,(R u57 Z3013 57),(R Z4064 u63 63)⟩,⟨Z1017,(R u121 Z2096 121),Z3572,(R Z4154 u120 120)⟩⟩,⟨⟨Z161,(R Z1364 u28 28),(R u121 Z2516 121),Z3943⟩,⟨Z503,Z1554,(R u37 Z2714 37),(R Z4013 u120 120)⟩,⟨Z800,Z1831,(R u30 Z3168 30),Z4091⟩,⟨Z1114,(R u44 Z2224 44),Z3644,Z1114⟩⟩,⟨⟨Z288,Z1427,Z2616,Z3960⟩,⟨Z577,Z1591,(R (R Z2800 u117 117) u120 120),(R Z4030 u120 120)⟩,⟨Z901,(R u37 Z1906 37),Z3324,Z4120⟩,⟨(R u71 Z1167 71),(R u44 Z2240 44),Z3780,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1444,Z2648,Z3977⟩,⟨Z682,(R (R Z1655 u94 94) u128 128),(R Z2885 u64 64),Z4047⟩,⟨Z948,(R u101 (R u71 Z1988 71) 101),Z3427,Z4138⟩,⟨Z1209,Z2356,Z3830,Z1209⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1316,Z2381,Z3907⟩,⟨Z478,(R u30 Z1511 30),Z2681,Z3999⟩,⟨Z780,(R u66 Z1756 66),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4069⟩,⟨Z1021,(R (R Z2164 u108 108) u122 122),Z3602,(R Z4158 u120 120)⟩⟩,⟨⟨(R u66 Z180 66),Z1384,(R Z2565 u58 58),Z3948⟩,⟨Z526,Z1565,Z2760,Z4017⟩,⟨Z804,Z1867,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4104⟩,⟨(R Z1124 u94 94),(R u44 Z2228 44),Z3660,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z305 7),Z1431,Z2623,Z3964⟩,⟨(R Z596 u108 108),Z1597,Z2806,Z4034⟩,⟨Z905,(R u101 Z1933 101),Z3335,Z4126⟩,⟨(R u71 Z1174 71),(R u101 Z2307 101),Z3789,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1487,Z2652,Z3981⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z4051⟩,⟨(R (R Z964 u67 67) u81 81),Z2025,Z3470,Z4142⟩,⟨Z1220,Z2362,Z3858,Z1220⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z1336 u94 94) u122 122),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3927⟩,⟨Z482,(R u30 Z1515 30),Z2688,Z4003⟩,⟨Z790,Z1787,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4073⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R Z2169 u108 108) u122 122),Z3614,(R Z4162 u120 120)⟩⟩,⟨⟨Z184,(R Z1392 u123 123),(R Z2588 u122 122),Z3952⟩,⟨(R (R Z541 u67 67) u73 73),Z1582,Z2767,Z4022⟩,⟨Z865,(R u37 Z1873 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4108⟩,⟨(R u7 Z1135 7),(R u44 Z2232 44),Z3670,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1435,Z2633,Z3969⟩,⟨Z629,(R u30 Z1609 30),Z2850,Z4039⟩,⟨(R u66 Z909 66),(R u101 Z1937 101),Z3353,(R Z4130 u63 63)⟩,⟨Z1191,Z2329,Z3820,Z1191⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1497 u94 94) u125 125),Z2658,Z3987⟩,⟨(R u7 Z722 7),Z1712,(R (R u57 Z2929 57) u58 58),Z4056⟩,⟨(R Z994 u28 28),Z2048,Z3509,(R Z4146 u63 63)⟩,⟨(R Z1233 u120 120),Z2368,Z3862,(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1340 u94 94) u122 122),(R u57 Z2490 57),Z3939⟩,⟨(R u66 Z486 66),(R u30 Z1519 30),(R Z2696 u120 120),Z4008⟩,⟨Z796,(R (R Z1817 u67 67) u97 97),(R u57 Z3111 57),Z4077⟩,⟨Z1105,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3619,(R Z4166 u63 63)⟩⟩,⟨⟨Z247,Z1423,(R Z2592 u122 122),(R Z3956 u120 120)⟩,⟨Z548,Z1586,Z2796,Z4026⟩,⟨Z877,(R u101 Z1889 101),Z3317,(R Z4113 u63 63)⟩,⟨(R u71 Z1158 71),(R u44 Z2236 44),Z3763,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1439,(R Z2644 u123 123),Z3973⟩,⟨(R (R Z651 u69 69) u73 73),Z1640,(R Z2880 u64 64),Z4043⟩,⟨Z922,Z1957,Z3386,Z4134⟩,⟨Z1199,Z2343,Z3826,Z1199⟩⟩,⟨⟨(R u1 Z389 1),(R u30 Z1503 30),Z2663,Z3991⟩,⟨(R u71 Z742 71),(R Z1734 u2 2),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4060⟩,⟨Z999,(R Z2060 u120 120),Z3563,Z4150⟩,⟨(R u57 Z1248 57),Z2372,Z3868,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u121 Z1274 121),Z2377,Z3881⟩,⟨Z459,(R u30 Z1508 30),Z2675,Z3996⟩,⟨Z774,(R u66 Z1753 66),(R u57 Z3014 57),Z4065⟩,⟨Z1018,(R u121 Z2102 121),Z3574,Z4155⟩⟩,⟨⟨(R Z163 u2 2),(R Z1365 u28 28),Z2541,Z3944⟩,⟨Z509,Z1558,Z2753,Z4014⟩,⟨Z801,Z1841,(R (R Z3179 u58 58) u64 64),Z4093⟩,⟨Z1115,(R u44 Z2225 44),Z3645,Z1115⟩⟩,⟨⟨(R u66 Z290 66),Z1428,Z2618,Z3961⟩,⟨Z593,Z1592,(R (R Z2801 u117 117) u120 120),Z4031⟩,⟨(R u66 Z902 66),(R u37 Z1908 37),Z3327,Z4122⟩,⟨(R u71 Z1169 71),(R u44 Z2241 44),Z3783,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1445,Z2649,Z3978⟩,⟨Z685,(R (R Z1656 u94 94) u128 128),(R u57 Z2919 57),Z4048⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),Z3430,(R Z4139 u63 63)⟩,⟨Z1210,Z2358,Z3833,Z1210⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1317,Z2435,Z3909⟩,⟨Z479,(R u30 Z1512 30),Z2682,Z4000⟩,⟨Z785,(R u66 Z1758 66),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4070⟩,⟨Z1022,(R (R Z2166 u108 108) u122 122),Z3604,Z4159⟩⟩,⟨⟨(R u66 Z181 66),(R Z1389 u123 123),(R Z2567 u58 58),Z3949⟩,⟨Z529,(R Z1577 u63 63),Z2764,Z4018⟩,⟨Z808,(R Z1868 u108 108),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4105⟩,⟨(R Z1126 u94 94),(R u44 Z2229 44),Z3663,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z306 7),Z1432,Z2626,Z3965⟩,⟨(R Z597 u108 108),Z1598,Z2807,Z4035⟩,⟨(R u66 Z906 66),(R u101 Z1934 101),Z3339,Z4127⟩,⟨(R u71 Z1175 71),(R u101 Z2311 101),Z3792,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1490,Z2654,Z3982⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),Z4053⟩,⟨(R (R Z966 u67 67) u81 81),Z2028,Z3491,(R Z4143 u120 120)⟩,⟨Z1222,Z2365,Z3859,Z1222⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1337 u94 94) u122 122),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3931 u120 120)⟩,⟨(R u66 Z483 66),(R u30 Z1516 30),Z2689,Z4005⟩,⟨Z791,Z1799,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4074⟩,⟨Z1076,Z2170,Z3615,(R Z4163 u120 120)⟩⟩,⟨⟨Z185,(R Z1393 u123 123),(R Z2589 u122 122),Z3953⟩,⟨(R Z544 u67 67),Z1583,Z2768,Z4023⟩,⟨Z866,(R u37 Z1879 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4110 u120 120)⟩,⟨(R u7 Z1137 7),(R u44 Z2233 44),Z3690,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1436,Z2639,Z3970⟩,⟨Z635,(R (R Z1631 u28 28) u64 64),(R (R Z2855 u117 117) u120 120),Z4040⟩,⟨(R u66 Z910 66),(R u101 Z1939 101),Z3359,(R Z4131 u63 63)⟩,⟨Z1193,Z2332,Z3821,Z1193⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1498 u94 94) u125 125),Z2659,Z3988⟩,⟨(R u71 Z733 71),Z1724,(R u121 Z2942 121),Z4057⟩,⟨(R Z995 u28 28),Z2050,Z3510,Z4147⟩,⟨Z1235,Z2369,Z3863,Z1235⟩⟩⟩,⟨⟨⟨Z141,Z1341,(R u57 Z2493 57),Z3940⟩,⟨Z493,(R u30 Z1520 30),(R Z2698 u120 120),Z4009⟩,⟨Z797,Z1818,(R u57 Z3112 57),(R Z4078 u63 63)⟩,⟨Z1106,(R (R Z2220 u108 108) u123 123),Z3620,(R Z4167 u63 63)⟩⟩,⟨⟨(R u66 Z284 66),Z1424,Z2594,Z3957⟩,⟨Z551,Z1588,Z2797,Z4027⟩,⟨Z879,(R u101 Z1891 101),Z3319,Z4114⟩,⟨(R u71 Z1161 71),(R u44 Z2237 44),Z3775,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1440,(R Z2645 u123 123),Z3974⟩,⟨Z652,Z1649,(R Z2881 u64 64),Z4044⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),Z3390,Z4135⟩,⟨Z1200,Z2345,Z3827,Z1200⟩⟩,⟨⟨Z440,(R u30 Z1504 30),Z2664,Z3992⟩,⟨(R u71 Z745 71),Z1749,(R u57 Z3001 57),(R Z4061 u120 120)⟩,⟨Z1008,(R Z2061 u120 120),Z3564,Z4151⟩,⟨(R u57 Z1250 57),Z2373,Z3874,(R u57 Z1250 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
