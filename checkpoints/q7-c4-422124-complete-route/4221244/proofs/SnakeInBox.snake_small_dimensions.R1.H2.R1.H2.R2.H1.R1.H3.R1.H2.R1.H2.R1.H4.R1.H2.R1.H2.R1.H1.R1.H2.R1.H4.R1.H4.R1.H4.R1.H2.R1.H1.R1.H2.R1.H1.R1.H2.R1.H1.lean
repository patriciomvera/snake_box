import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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
private def s2080702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 15503532199) (lf 40136939708425) (lf 1071984270166999238)) (node (node (lf 110512261111941) (lf 123155906297886) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 118761685926086) (lf 8389566549)) (node (lf 35736342732817) (lf 141300197744801) (lf 122610245099679) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 123154966773776) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957412) (lf 8560262138234951729288) (lf 7047258153)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 123709085573321) (lf 16040714415)) (node (node (lf 87971199090824) (lf 126457259802696) (lf 87971199090824) (lf 87971199090824)) (lf 68723570745373) (lf 14832853203) (lf 16980598971)) (node (lf 123708011454623) (lf 1630403) (lf 123710025212121) (lf 3227925))) (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 1794243) (lf 1080992019110461608)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289668610479358230546) (lf 8855446076609906966728) (lf 9445818464107210014896)) (node (node (lf 33537319477269) (lf 14362173526) (lf 33537319477269) (lf 33537319477269)) (lf 139100905971869) (lf 51132995575837) (lf 9445872513900345000124)) (node (lf 417827) (lf 918844288368394372) (lf 1859683) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 117658213859356) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488437388) (lf 13758931085) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 12885590080) (lf 46732801155093) (lf 46732801155093)) (lf 1098981675319574676) (lf 522468140014780436) (lf 2007267)) (node (node (lf 999887088878043278) (lf 15772467302) (lf 999887088878043278) (lf 999887088878043278)) (lf 1581247) (lf 53332690034775) (lf 8658067553)) (node (lf 125905692565637) (lf 127007486189767) (lf 9003074085041039229124) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3309947) (lf 548883) (lf 548883)) (lf 1035923583082487942) (lf 468418346611163144) (lf 1071983720075411622)) (node (node (lf 110512261243017) (lf 15771877406) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622097) (lf 16040714383) (lf 62129856897071)) (node (node (lf 47830836371463) (lf 15436636262) (lf 47830836371463) (lf 47830836371463)) (lf 12819325083) (lf 123709622509721) (lf 16980549861)) (node (lf 53328528744465) (lf 869299194305052832) (lf 14967038111) (lf 3187075))) (node (node (node (lf 11074117765) (lf 138548129792016) (lf 11074117765) (lf 11074117765)) (lf 1044931881915941000) (lf 745549) (lf 7047028777)) (node (node (lf 927837191354318991) (lf 11274838056) (lf 927837191354318991) (lf 927837191354318991)) (lf 106114751766673) (lf 123709085573265) (lf 62129722499121)) (node (node (lf 118757994471560) (lf 138551887888456) (lf 118757994471560) (lf 118757994471560)) (lf 139101174472891) (lf 14967070875) (lf 2072701)) (node (lf 106113677893777) (lf 46734412161093) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 2582715319200744800263) (lf 15771828248) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315234853) (lf 5436448837) (lf 893035)) (node (node (lf 5570207763) (lf 12080283700) (lf 5570207763) (lf 5570207763)) (lf 1532083) (lf 1728595) (lf 9445818463007429755056)) (node (node (lf 6936696433977169445004) (lf 125359358771296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401697948) (lf 123709890977949) (lf 17248936159)) (node (lf 55528088969221) (lf 47834058006599) (lf 1053968771944571074) (lf 3195197))) (node (node (node (lf 79790579942186610048679940) (lf 10469859356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 1695823) (lf 110016824868412175078228012)) (node (node (lf 83417800140907063963435012) (lf 126456722931776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12752142502) (lf 52232641372183) (lf 2056403)) (node (node (lf 1318945) (lf 16108052592) (lf 1318945) (lf 1318945)) (lf 12819325087) (lf 53332689936415) (lf 70926889394241)) (node (lf 1026919682362613892) (lf 127007083520135) (lf 9003074083391570215076) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 110514274869385) (lf 7584161895)) (node (node (lf 95118293082253) (lf 12080021539) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672337) (lf 53331750395977) (lf 132507192058063)) (node (node (lf 18143619751945) (lf 16107044931) (lf 18143619751945) (lf 18143619751945)) (lf 35738222026781) (lf 123159866687640) (lf 974935)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 53332690051153) (lf 3260675))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 2951695233922430500872) (lf 117659019165736) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132504104607913) (lf 114912724066449) (lf 4722875449008145956912)) (node (node (lf 120407194837147) (lf 15435874388) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138605) (lf 53332555817045) (lf 4722929499900524331068)) (node (lf 123705863905425) (lf 55530236715013) (lf 141302345474257) (lf 3227941))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 7315497029) (lf 1941739)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 4094074917) (lf 6107619411) (lf 1007735)) (node (node (lf 8117414157133615890572) (lf 131956428636256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1564735) (lf 139103322218653) (lf 16040845503)) (node (lf 99517413531813) (lf 56629748359175) (lf 59930162274341) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 92369580261406) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 6375989319) (lf 139104396091597)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 12752142502) (lf 531472590289027094) (lf 1728691)) (node (lf 35736342749209) (lf 1564847) (lf 123710025195735) (lf 17249050865)) (node (lf 56628003282983) (lf 8486466157489772093634) (lf 4353927054535982596134) (lf 3318163)))) (node (node (node (node (lf 106662426886276) (lf 13087408144) (lf 106662426886276) (lf 106662426886276)) (lf 128104984289447) (lf 119311039013001) (lf 7584161893)) (node (node (lf 918828892453707908) (lf 688163) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 53331750363153) (lf 132507191861423)) (node (node (lf 144128933447761928) (lf 13422461000) (lf 144128933447761928) (lf 144128933447761928)) (lf 68723839311925) (lf 6376104027) (lf 8389615675)) (node (lf 106113677910169) (lf 581699) (lf 436900847076114464) (lf 3260681))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 1925325) (lf 132506789388457)) (node (node (lf 7674566190327676371080) (lf 11275165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855301943827497320616) (lf 132506252353737) (lf 141303419363561)) (node (node (lf 981886983818403986) (lf 16912449620) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472877) (lf 68725987057749) (lf 141304224653501)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 9445746397716005191840) (lf 3309863))) (node (node (node (lf 22541129293831) (lf 10469531676) (lf 22541129293831) (lf 22541129293831)) (lf 15906218149) (lf 14832771277) (lf 1941613)) (node (node (lf 46731190509587) (lf 138550545711156) (lf 46731190509587) (lf 46731190509587)) (lf 4279914870218672078868) (lf 14698569875) (lf 1007667)) (node (node (lf 2287540397372235497486) (lf 15772450916) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 106115691405471) (lf 1135030266232520860) (lf 140753462083774)) (node (lf 125906229469349) (lf 56630687883271) (lf 4280131071041755185188) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 14966989007) (lf 139104127590573)) (node (node (lf 810733705035423890) (lf 1597524) (lf 810733705035423890) (lf 810733705035423890)) (lf 532521) (lf 122610110881991) (lf 958565)) (node (lf 53330676293663) (lf 4362592317) (lf 123710025162911) (lf 17248952513)) (node (lf 11745435815) (lf 8486466157489704943750) (lf 131407277777095) (lf 3342701))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (lf 127004935774343) (lf 468418346611163204) (lf 1071984270166999206)) (node (node (lf 92919001391241) (lf 125354929586206) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 13893165199) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 15301640259) (lf 47830836387863) (lf 47830836387863)) (lf 12685107379) (lf 122060287959238) (lf 8389566517)) (node (lf 53328528777233) (lf 106115557105825) (lf 14967070879) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 126453501706256) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 7584161865)) (node (node (lf 96217938927759) (lf 16912449571) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 972865490711117960) (lf 13422649416) (lf 972865490711117960) (lf 972865490711117960)) (lf 95507501207548606221221916) (lf 16846135515) (lf 2056411)) (node (lf 88521223381137) (lf 1728707) (lf 123710025212065) (lf 3293461))) (node (node (node (lf 2617434119) (lf 125354526933016) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 1925339) (lf 1049465172316979368)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (lf 1482931) (lf 8265082710607389065360) (lf 8892402629997261095088)) (node (node (lf 33537050976269) (lf 15772336214) (lf 33537050976269) (lf 33537050976269)) (lf 139100905906333) (lf 68725718556701) (lf 9445872513899808129212)) (node (lf 811043) (lf 1026930679425286276) (lf 6913040483) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 15906611405) (lf 68726792429613)) (node (node (lf 46731190509573) (lf 117660629778496) (lf 46731190509573) (lf 46731190509573)) (lf 1098977826827436180) (lf 522464291522641940) (lf 2007251)) (node (node (lf 999903581619609754) (lf 131956831289446) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115691307167) (lf 53332690034719) (lf 8658067521)) (node (lf 125906229436549) (lf 113812943986823) (lf 9003074085041039229092) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 468418346611146760) (lf 1908841)) (node (node (lf 7379454313395251101828) (lf 131951999451166) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 1712209) (lf 13503521126143666995278)) (node (node (lf 10256524826167014998022) (lf 1925187) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16845856923) (lf 119311441666201) (lf 16980549813)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 14966972575) (lf 3195139))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 647235) (lf 132506789404901)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607917) (lf 132505178595473) (lf 4722875450107926216784)) (node (node (lf 972865490711117960) (lf 14362001492) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399665309) (lf 14698569883) (lf 4722929499901061333084)) (node (lf 123705863938193) (lf 55530505183301) (lf 123709890961617) (lf 3277079))) (node (node (node (lf 11208302727) (lf 131951596797976) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 6241787981) (lf 909419)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 1466515) (lf 5839167571) (lf 1007733)) (node (node (lf 8117288054694580748428) (lf 126458870415456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298023808194401632412) (lf 139103053766813) (lf 17248936127)) (node (lf 55528894275589) (lf 56630151028807) (lf 1876069) (lf 3309885))) (node (node (node (lf 84122371432583) (lf 15771861020) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 5436465223) (lf 139104396091621)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 1556658) (lf 531476438915366982) (lf 2056371)) (node (node (lf 18144022470673) (lf 16912449643) (lf 18144022470673) (lf 18144022470673)) (lf 1564859) (lf 52232909938719) (lf 8657969249)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 9003074085041038983332) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 119311039013063) (lf 62129454243913)) (node (node (lf 112710479126669) (lf 12885426211) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 2214797333) (lf 16107724912) (lf 2214797333) (lf 2214797333)) (lf 68723839311931) (lf 119311374549144) (lf 7986798679)) (node (lf 88521357631633) (lf 1153027620096835744) (lf 70925010329693) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1695949) (lf 132506789404841)) (node (node (lf 114910844559503) (lf 123156577386536) (lf 114910844559503) (lf 114910844559503)) (lf 132503030800529) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 120409073885339) (lf 876628) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 68725718605909) (lf 4612235521360850026556)) (node (lf 123708011454617) (lf 55531042086981) (lf 123709890896033) (lf 3309861))) (node (node (node (lf 13356032135) (lf 92369446043676) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 5167947789) (lf 1958123)) (node (node (lf 945853788618653843) (lf 12080472116) (lf 945853788618653843) (lf 945853788618653843)) (lf 4094074901) (lf 5839151123) (lf 974931)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 1432179870104240158) (lf 139103053652125) (lf 140754267521246)) (node (lf 95119098552453) (lf 56630687948871) (lf 4280131071041755430980) (lf 3178821))) (node (node (node (lf 110511187370119) (lf 98966650126366) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 7449731143) (lf 139104396091565)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 532533) (lf 531476438915268630) (lf 1126034062429536434)) (node (lf 53328528793625) (lf 1564831) (lf 15101321435) (lf 17249050849)) (node (lf 56627600613383) (lf 7896134315035445444742) (lf 4353900032388126785574) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 109960827043856) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 17043571204103) (lf 15301640227) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 62127843385361) (lf 16040911055)) (node (node (lf 88520954912905) (lf 117661166649416) (lf 88520954912905) (lf 88520954912905)) (lf 68723839311901) (lf 6376087635) (lf 13946297033705294348346)) (node (lf 123705863954585) (lf 680003) (lf 576514084926357536) (lf 3293449))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 1695939) (lf 128108474212521)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855234388183685070992) (lf 123709085524113) (lf 132507192074449)) (node (node (lf 981886983952621714) (lf 123159664394326) (lf 981886983952621714) (lf 981886983952621714)) (lf 139101174472861) (lf 53332555767837) (lf 139104127525053)) (node (lf 8265006124671624773776) (lf 112713432342661) (lf 9445746397716005126304) (lf 3326247))) (node (node (node (lf 40133315338247) (lf 13087506460) (lf 40133315338247) (lf 40133315338247)) (lf 12684992653) (lf 15906513101) (lf 68727060930661)) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (lf 134702322458773) (lf 981902380672499858) (lf 811091)) (node (node (lf 122608365609119) (lf 131956697071716) (lf 122608365609119) (lf 122608365609119)) (lf 12953575611) (lf 1135028616763637916) (lf 137454927200446)) (node (lf 125905424130181) (lf 98530627489893313900199942) (lf 130307497681061) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 109961766567966) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 16040730831) (lf 130307497500845)) (node (node (lf 810731505810817156) (lf 14362001475) (lf 810731505810817156) (lf 810731505810817156)) (lf 532505) (lf 122609976631495) (lf 958549)) (node (lf 18143888220177) (lf 4722659250934311682080) (lf 15101321423) (lf 17248821441)) (node (lf 96218610196615) (lf 1646665) (lf 131407277777063) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (lf 15503581351) (lf 360328107062231048) (lf 1044962122311188646)) (node (node (lf 110511187435657) (lf 126454441230366) (lf 110511187435657) (lf 110511187435657)) (lf 26941189333009) (lf 16040845519) (lf 1957999)) (node (node (lf 47830433718279) (lf 15302418532) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 122060220809414) (lf 7852564565)) (node (lf 53330676293661) (lf 141300197728433) (lf 14967038159) (lf 1157563658807279808))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 7584161833)) (node (node (lf 113810124972175) (lf 98967321215016) (lf 113810124972175) (lf 113810124972175)) (lf 97318390276241) (lf 114912858284177) (lf 1974385)) (node (node (lf 118757994471572) (lf 15772221512) (lf 118757994471572) (lf 118757994471572)) (lf 106115557187765) (lf 14832853147) (lf 2056379)) (node (lf 106113677893785) (lf 1859779) (lf 123710025179345) (lf 3326229))) (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1053962173398220994) (lf 1080992018976014504)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (lf 7084401006900703232156) (lf 105181121531399715726917660) (lf 9335178535360133824700)) (node (lf 1351717) (lf 1026932878448541828) (lf 106993846205060452603936802) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 3288719399) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 9002857884217955877012) (lf 522468140014665748) (lf 2007219)) (node (node (lf 8191210140627843104910) (lf 138553901154406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953575599) (lf 53332690001999) (lf 70926889525345)) (node (lf 810742502202318980) (lf 127008023060679) (lf 8707908163813707907236) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 85771570872336) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 114912455614661) (lf 7047274597)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688721) (lf 53331750412361) (lf 13503521126143666798638)) (node (node (lf 1253401) (lf 1597547) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 123709622395033) (lf 16443547829)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 745551) (lf 128108608659657)) (node (node (lf 44533509398537) (lf 109962437656616) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 123709085556937) (lf 4722875450107926216752)) (node (node (lf 87421711769747) (lf 15033172052) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021045) (lf 9224371956933029675162) (lf 4722929499901061333052)) (node (lf 123708011454621) (lf 55531042054213) (lf 141302345474265) (lf 3244321))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 7315529805) (lf 876643)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 6107603027) (lf 958563)) (node (node (lf 8117414157133615939732) (lf 15033262176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298010295745849426076) (lf 139103322218701) (lf 17248805055)) (node (lf 88253503491431971867082756) (lf 56630687899719) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 4058562945784431820814) (lf 6376005711) (lf 132507057823949)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 1458342) (lf 423386199232135190) (lf 1859795)) (node (node (lf 35736342749213) (lf 16913358972) (lf 35736342749213) (lf 35736342749213)) (lf 12819325087) (lf 52232641437727) (lf 8657969217)) (node (lf 1368103) (lf 118211393151111) (lf 1892455) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 128104447402149) (lf 114912455598217) (lf 7047274569)) (node (node (lf 112711552966797) (lf 1597475) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 62128917192781) (lf 16175194319)) (node (node (lf 1677893641) (lf 16912449603) (lf 1677893641) (lf 1677893641)) (lf 68723570860085) (lf 123159866572952) (lf 2056315)) (node (lf 106113677910173) (lf 1597507) (lf 53332689952801) (lf 3326211))) (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1679555) (lf 128108608430249)) (node (node (lf 114910844559497) (lf 125355600674856) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 837756402579759250) (lf 1925204) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472885) (lf 51133398294557) (lf 4722929496601989447740)) (node (lf 123708011454609) (lf 55531042021381) (lf 141302345441441) (lf 3326245))) (node (node (node (lf 891803995215036551) (lf 98966515908636) (lf 891803995215036551) (lf 891803995215036551)) (lf 12684992677) (lf 7315628109) (lf 1925347)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 3557072917) (lf 14698602707) (lf 1007715)) (node (node (lf 52229017165847) (lf 126459138850916) (lf 52229017165847) (lf 52229017165847)) (lf 1432179870104141854) (lf 1135030266232520908) (lf 140754267521214)) (node (lf 125905692598437) (lf 47834057990151) (lf 4280131071041755430948) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 105563719991326) (lf 110512261111943) (lf 110512261111943)) (lf 16040468655) (lf 7449862223) (lf 132507057627309)) (node (node (lf 99516071190661) (lf 13423370312) (lf 99516071190661) (lf 99516071190661)) (lf 434217) (lf 122610110882003) (lf 2007157)) (node (lf 35736342749201) (lf 12819226783) (lf 123710025162959) (lf 17249050817)) (node (lf 10846892702916925472774) (lf 8486430125394151096454) (lf 4353927054535982366758) (lf 3178861)))) (node (node (node (node (lf 1409359877) (lf 9664364560) (lf 1409359877) (lf 1409359877)) (lf 128104984289417) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 43432789794823) (lf 15435874339) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849705) (lf 62128917192721) (lf 16040911023)) (node (node (lf 119307817394325) (lf 123158724870216) (lf 119307817394325) (lf 119307817394325)) (lf 68723570810925) (lf 8255168603) (lf 2072827)) (node (lf 106113677910161) (lf 811075) (lf 576514084926259232) (lf 3326223))) (node (node (node (lf 1543626759) (lf 10201235480) (lf 1543626759) (lf 1543626759)) (lf 1925307) (lf 1794255) (lf 132506789159081)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320592) (lf 132505178546321) (lf 141303419347153)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 68725987057693) (lf 9445872513900345131228)) (node (lf 303139) (lf 125907571875973) (lf 9445746397715736690848) (lf 3162411))) (node (node (node (lf 40133852209159) (lf 109961632350236) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 14832738501) (lf 68727060930637)) (node (node (lf 46731190542357) (lf 13087801408) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 51132995510293) (lf 4501537042519412064306)) (node (node (lf 122608365592719) (lf 138553766936676) (lf 122608365592719) (lf 122608365592719)) (lf 12953575599) (lf 1135030266232406172) (lf 2105473)) (node (lf 99517413499013) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 10603888670) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 14027448463) (lf 139104127393965)) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (lf 335897) (lf 999917878962176198) (lf 958517)) (node (lf 35736342732825) (lf 106115691421873) (lf 15101321375) (lf 141304224686305)) (node (lf 127005338443943) (lf 44535120453701) (lf 128108608413863) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 15503515783) (lf 468414498119122952) (lf 1071984270166769830)) (node (node (lf 110512261177481) (lf 10604077086) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 14966972559) (lf 62129856897103)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 16845873339) (lf 123709622509769) (lf 7852433461)) (node (lf 35736342700049) (lf 141300197728417) (lf 122609976598687) (lf 3162371))) (node (node (node (lf 13221568645) (lf 131951059927056) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 630851) (lf 62129453998121)) (node (node (lf 927837190414786694) (lf 105564391079976) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 118757524668552) (lf 131954818023496) (lf 118757524668552) (lf 118757524668552)) (lf 106115557187741) (lf 14967070931) (lf 16846119099)) (node (lf 123705863938201) (lf 1613893) (lf 123710025179297) (lf 3211543))) (node (node (node (lf 4765048839) (lf 10201423896) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 1679437) (lf 1925227)) (node (node (lf 3422724115) (lf 109963242962996) (lf 3422724115) (lf 3422724115)) (lf 12148170899) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401697964) (lf 139103322218715) (lf 9445872510601273245884)) (node (lf 55528894308389) (lf 1630279) (lf 15504023779) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 46732801122309) (lf 125357211287616) (lf 46732801122309) (lf 46732801122309)) (lf 1098981675319459988) (lf 1761367) (lf 2056419)) (node (node (lf 999903581619609742) (lf 16107044971) (lf 999903581619609742) (lf 999903581619609742)) (lf 12953575583) (lf 53332690001951) (lf 70926889525313)) (node (lf 1026915284316102788) (lf 118210990497927) (lf 9003056068993060733092) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 86871082516496) (lf 1204357) (lf 1204357)) (lf 3837138962656239321096) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 95117487743109) (lf 11274616867) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605713) (lf 62128917192783) (lf 16175194343)) (node (node (lf 18143619768341) (lf 1925315) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 123159866687688) (lf 974951)) (node (lf 87045020344130017658339344) (lf 9445602264933595480224) (lf 1843297) (lf 3252619))) (node (node (node (lf 13221666949) (lf 10200834072) (lf 13221666949) (lf 13221666949)) (lf 876591) (lf 745539) (lf 128108608659625)) (node (node (lf 1771031555610981269512) (lf 11274977320) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 106114751733905) (lf 132505178579145) (lf 4722875450107657584688)) (node (node (lf 102815008792731) (lf 15301640276) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 1810525) (lf 4722929499901061201980)) (node (lf 106113677861009) (lf 46734143692805) (lf 123709890961569) (lf 3326241))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 6241755205) (lf 1007723)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 5704933395) (lf 958547)) (node (node (lf 8117414157133615939724) (lf 15772418144) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 9298023808193998979228) (lf 123709890863261) (lf 16846282943)) (node (lf 88255274414894044026257412) (lf 47833655336967) (lf 59930430971973) (lf 3326271))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 7449747535) (lf 132507057823917)) (node (node (lf 99516339626131) (lf 131954281152576) (lf 99516339626131) (lf 99516339626131)) (lf 1556646) (lf 531476438915366934) (lf 1859763)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 12819226783) (lf 12913153249393756454942) (lf 8657838145)) (node (lf 25841275035655) (lf 127008023044231) (lf 4353927054535982596166) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 119310502109321) (lf 7047274537)) (node (node (lf 918828891648401540) (lf 13422362659) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 62128917192777) (lf 16175194287)) (node (node (lf 2214797321) (lf 16913031292) (lf 2214797321) (lf 2214797321)) (lf 68723570860061) (lf 1794139) (lf 8389615707)) (node (lf 88521357598865) (lf 565315) (lf 576514084926357584) (lf 3350935))) (node (node (node (lf 1543577607) (lf 10201096216) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 1794253) (lf 132506789388489)) (node (node (lf 6493974569610265067656) (lf 126455112319016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 981886983952629915) (lf 16107044948) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557073053) (lf 53332555767885) (lf 139105067180221)) (node (lf 7084274890716363292816) (lf 97926681079912863791333380) (lf 9445746397716005191888) (lf 3227943))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 14027432133) (lf 2056427)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 14430134419) (lf 1007699)) (node (node (lf 52231030431767) (lf 15301697636) (lf 52231030431767) (lf 52231030431767)) (lf 12953575611) (lf 1008927827197264028) (lf 140754267390142)) (node (lf 99517145063557) (lf 56630151012359) (lf 4280113054993776934948) (lf 3293509))) (node (node (node (lf 84122371432581) (lf 10603749406) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 14027448519) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 688195) (lf 99516339626117) (lf 99516339626117)) (lf 434201) (lf 119311441748167) (lf 1024117)) (node (lf 53328528793617) (lf 1581121) (lf 15101321431) (lf 17248952545)) (node (lf 10847144907794593103878) (lf 8486466154191170060422) (lf 4353927053985891008550) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 9961593105864873598982) (lf 1925155) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 131407143362735)) (node (node (lf 119307817394313) (lf 125357748158536) (lf 119307817394313) (lf 119307817394313)) (lf 68723570810909) (lf 14967087323) (lf 16980599003)) (node (lf 123705863954577) (lf 1614019) (lf 576514084792041504) (lf 3178773))) (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 128655344124076) (lf 1925327) (lf 1080992019110461640)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 132506252353681) (lf 9445818464107210014928)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 139100905971885) (lf 68725718556749) (lf 9445872513900345131196)) (node (lf 319523) (lf 125907840311429) (lf 9445746396616225063072) (lf 3244331))) (node (node (node (lf 40134925950983) (lf 10469670940) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 15906480325) (lf 68727060930605)) (node (node (lf 46730922074117) (lf 109964048269376) (lf 46730922074117) (lf 46730922074117)) (lf 1098981675319574692) (lf 522468140014780484) (lf 2056437)) (node (node (lf 855771900802187406) (lf 15435915366) (lf 855771900802187406) (lf 855771900802187406)) (lf 12953575583) (lf 1826911) (lf 8658067569)) (node (lf 125906229502117) (lf 118211393167559) (lf 134705543946405) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 117658348077086) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 810733705035423876) (lf 15033172035) (lf 810733705035423876) (lf 810733705035423876)) (lf 8254890043) (lf 122060287959250) (lf 8389566565)) (node (lf 53328528777241) (lf 106115691421857) (lf 14967070935) (lf 141304224686273)) (node (lf 11342766215) (lf 57729259987013) (lf 131407143297191) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa38dc64f0e35 0x15942754971879a 0x1dc00c497387a6 0x1b94173497580d6) (w 0x77419e82dd85ba 0xb0c175497781ee 0x3dc0eb82dc92f3 0x25f626584ee92f7)) (q (w 0x25fe12a82570291 0x260639586d709bd 0x260e1ad8365047d 0x2616039807f0031) (w 0x13b627986d309d9 0x13ce3a386df0e85 0x13f2369c33305c1 0x9ec17847438b0a))) (q (q (w 0x261e1b887550e8f 0x13cc1978343047e 0x179437085ea9313 0x17ae14080a68bcb) (w 0x1d4a4c5c6ef0c05 0x32c09a498d8dd2 0x1c7439e40cb828a 0x263e26584e0828b)) (q (w 0x264607680f50031 0x264e09680ef0291 0x26562ba83df0a05 0x4e616582c90271) (w 0x235c46c866b119d 0x24e4335892e932f 0x6844464999926e 0x8fa4cdc95311e2)))) (q (q (q (w 0x4a21acc35906c6 0x170c2f743638332 0x1c743ba8740933b 0x6cc0cc8880933f) (w 0x268e38e87409343 0x269619a870b133d 0x16724d3c77b0b71 0xcfc3a049a98ede)) (q (w 0xbba4d5c7730e3a 0x81c45b49ad86e6 0x26c636d85d6935f 0x239a4d9c37305d5) (w 0x26d645388df0c76 0x18124dbc66b0bc1 0xf9428049b98402 0x26f62bc84fe9377))) (q (q (w 0x2392272c6fb09c9 0x22024dfc8df0a1a 0x1cfa4e0c87b0a1a 0xf9c28149c38e3a) (w 0x8fa4e3c589138b 0x27260e881d912b2 0x25224e5c5771389 0x69442749cd8c1a)) (q (w 0x1e9e3d3810a939f 0xe4a4e8c2a3047d 0x6440b049d38562 0x275e25c85be93ab) (w 0x276642e850d10c5 0x276e29786590e89 0x1cfa4eec66b09e5 0x23224efc6e50dd6))))) (q (q (q (q (w 0x1fc43f249e18e16 0x278e11884310f82 0xbb24f2c697047d 0xac41c549e783fe) (w 0x27ae1f3801893d3 0x1b024f6c1d105b9 0x27c633589ef8d2e 0x27ce38583350e81)) (q (w 0x27d60cc83670721 0x1f0e11887970f85 0xd7c4fbc1ff05dd 0x7444c1838a93f3) (w 0xb2c17549fb866a 0x27fe1b0838c93fb 0x28061a0870b0e81 0x13fa501c721047d))) (q (q (w 0x115c2114a058b12 0x200c3f74a078842 0x93c11f47a98f52 0x154c33884f28fdf) (w 0x282e26584e29413 0x283642586191085 0xb82507c2cb0031 0x7e41774a118682)) (q (w 0x28561b5823e9427 0x285e46681b31181 0x23824f5c3a113d5 0x238a50cc92d0366) (w 0x239250dc93b0366 0x220250ec1a7034a 0x282a50fc1a70322 0x15c44e24a0b8df6)))) (q (q (q (w 0x288e37882ec9443 0x8c2512c71f0a59 0x93c15e47c18f82 0xfa450782ec944f) (w 0xdc45134a0f8402 0x289e1778227044a 0x2624514c6e50e79 0x28ae3b6884a9313)) (q (w 0x8a2516c2a70451 0xe42517c2a303a2 0xa9c3644a318562 0x1d5a51ac6731467) (w 0x21e400c4a378dbe 0xb0c3858a1090f3 0x69419d83929423 0x28ee04281229473))) (q (q (w 0x1d6a51ec0850251 0x3c40954a3f8dd2 0x1c9e39386f29483 0x1d4a521c1791059) (w 0x200c3c64a458e3a 0x292600587bf148f 0x17842f382590d01 0x94c12c82289497)) (q (w 0xcfc11f4a4d8d02 0x291c3f14a4f865a 0x1d6a523c4310016 0x200c3f14a518dd6) (w 0x295633b85e094a7 0x178a52bc30f06f5 0x1c843794a598cee 0xc3c1704a5b859a)))))) (q (q (q (q (q (w 0xcbc1a1823e94bb 0x1e563cb879494bf 0x174a3cbc2c701a5 0x298e26f8a618db6) (w 0x2842532c2c90de5 0xb2411f4a6781de 0x29ae07b8a1094d3 0x1382536c71f0de5)) (q (w 0x1c1c29d8a6f81ca 0x29ce1ab838c94e3 0x29d647383ad11bd 0x111253bc4970b3d) (w 0x1b1c36084770cea 0x94c35f4a798742 0x1afc3418a7b8d8e 0x29fe392823e94fb))) (q (q (w 0xe4c1c8833706b1 0x12742ce4a81832a 0x2a161d684de9507 0x167a543c0dd10a9) (w 0x1e340054a898916 0x1c04397478d8f1e 0x9dc137838a8f1f 0x1b1c22d86829517)) (q (w 0x135439346838d82 0x231c1d688ce8e4f 0x2a3e228872a951b 0x2a461028a6905d5) (w 0xb7a549c0310785 0x12644094a958586 0x2a660fe823e952f 0x2a6e24b86270811)))) (q (q (q (w 0x8c254ec12f047d 0x77c54a4a499492 0x2a8624b8402953f 0x1caa3dfc7bf0461) (w 0x22b2551c4e10dae 0x1b542e94aa58402 0x1f8e3f18430954f 0x8fa554c325047d)) (q (w 0x215c555c33d0656 0x1b5c3974aad91da 0x100a558c4df155f 0x296a559c3ad0c36) (w 0x9541704a5b89ae 0x2ade0118228956b 0x2152543c0e1150d 0x127440d4ab98a76))) (q (q (w 0x1304060481b892e 0x2af633c85e29577 0x2a55fc3a709c5 0x13823c3c7890f0e) (w 0x14ec2cd47898a76 0x2b0e1b087549583 0x1d5253fc65714fd 0xdcc3ad4ac58e3a)) (q (w 0x2b2604880bc958f 0x229a36cc6d90e5d 0x14ec4374acb8402 0x2b3e03b80b8959b) (w 0x29c20afc12d02bd 0x3542704ad18996 0x2b5653a84de95a7 0x2b3a56bc65b0e55))))) (q (q (q (q (w 0x2240954acf811a 0xdcc52889b295b3 0x2aa61988aa895b7 0xd3a56ec2550695) (w 0x1bca1a4c349046a 0x116c360434f89ae 0x9e40554adf8d8e 0xe3414f8aa895c3)) (q (w 0x19e44c14ae38722 0x1c7419a873f071a 0xe4c154898295cb 0x2ba61998ae7871a) (w 0x1cfc375824f05bd 0x150c2704aeb84a6 0x2bbe048815095db 0xaea578c69d047d))) (q (q (w 0xe441c6827504a2 0x944193823e95e7 0x13f257ac391071a 0x140257bc4d50ae2) (w 0x93c16e4af989ae 0x17ec3644afb8726 0x15dc3ab4afd8d8a 0x25b45544aff86c2)) (q (w 0xcdc11f4b01866a 0x126c4094b03864e 0x2c1e38284e2960b 0x21d2584c8e714ea) (w 0xb7a585c1031366 0x2c3611a82c503ce 0xbb2587c1ad0725 0x71416e4b1180a6)))) (q (q (q (w 0x2c5636d85f29627 0x82258bc5c70c05 0x288c1758b1984ee 0x7b42f84b1b8de2) (w 0xbac5888b18963b 0xb8a58cc50105da 0x2c7e07a812b004a 0xe441c9835d1605)) (q (w 0x8fc5818a729643 0x2c8e59082ab0542 0xfec2658a8d09c5 0x129c2ba85bc964b) (w 0x2ca603f8a40964f 0x22a595c1ed05d9 0x494176804b0046 0x8c092408b8252))) (q (q (w 0xc0456e40238252 0x25d256ec2e305c2 0x6c4094812501da 0x19424d840a92eb) (w 0x2cbe1378390965b 0x260c55482a90725 0x2b8e0da8ae306ca 0x8fa598c6eb05c1)) (q (w 0xe4c1ab835d0556 0x8141744b33871a 0x2cde1e385f2966b 0xba259cc12f0619) (w 0x2cf61618b3b86c2 0x140c0678b110031 0x17fc3ad4b3f89fe 0x2d0e06a8b129683))))))) (q (q (q (q (q (q (w 0x20ca57fc77b15fd 0x2d161b082f512f2 0x20d25a3c36112f1 0xe325a2c2fd168a) (w 0x2d2e0d98b498ef6 0x24825a6c77b0721 0x1d525a7c6290c2e 0x9bc5548a7f0ca6)) (q (w 0xcc40d9877b0722 0x150c4c74b4b9696 0x19ac39f4b518df6 0x2d56284812896a7) (w 0x13c25a5c3611695 0x2d2c59e4b57879a 0x1fbe13887ee967b 0xe4c17082e7058a))) (q (q (w 0x25f6388897c85cf 0x2d2e37086ef05bd 0x2d6637086ef05c5 0x140a3cac7950015) (w 0x94c2f44b5b8aee 0x2d7e1508aa896bb 0xba25b0c49b0d61 0x2b0a597c35d165e)) (q (w 0x18844ad4ac38dbe 0x81c1764b638c4a 0xe441ae8aa896cb 0xd841c84b678726) (w 0x28561b88a1496d3 0x2dae38681e305c5 0x261a5b6c6850ea9 0x9dc17649878e3a)))) (q (q (q (w 0x8fc5b7c2c312f2 0x170c2f84b718e42 0x2ad655a82e296e7 0xcfc5bacb5111e1) (w 0x2dd25bbc8e110ae 0x2ddc16f82591386 0x23845888b5b11c6 0x237455a80d51322)) (q (w 0x285416181a710ae 0x1aba4c8c8ed12f2 0x122c477875f052a 0x1d4c2db86850d1e) (w 0x34c09b85730a4a 0x23742658ad5130a 0x239c31088570a86 0x2dde2bb84fe96eb))) (q (q (w 0x49c0258b750411 0x23744ba88150416 0x2dd65bb88e311e2 0x238c5ba80d516a1) (w 0x1c3447888e116ee 0x1b7c37186f50e16 0xbb45b7836b1322 0x66c0d3885712f2)) (q (w 0x264659e82f90586 0x4a407689850115 0xb0c4ba8991024a 0x2cf410582f911ba) (w 0x26161878b128117 0x150c32d8735041e 0x1c3442b88e711c2 0x49c55a81a700ae))))) (q (q (q (q (w 0x264631286f7024a 0x215c4708b5111c5 0x35407980f5167e 0x1d340f682951322) (w 0x25e41768815142a 0x1ddc47888ef12ea 0x1d7446e88ed0ee6 0x1a143ad49758586)) (q (w 0x2cf417c89749323 0xc1c379408b8116 0x25d613782ee860f 0x964589ca1512f1) (w 0x261c52782df1386 0xb0c3b9870b167f 0x2de62e185f296eb 0x95c16e4b7b879a))) (q (q (w 0x215c55681a702a2 0x29d426f852f0a86 0x1bec2868ab50e1a 0x142447188e10996) (w 0x3cc576885696fb 0x2dbc50a8b7d01aa 0x132c5ba88f112f2 0x23b447088e30df6)) (q (w 0x2cf404582c30a12 0x2cf63898b7a8117 0x22e5a282f90115 0x2d161618987149d) (w 0x22a5baca7f0ea9 0x9bc11f408b85f2 0x94417582ef0592 0x285c46083610722)))) (q (q (q (w 0x22c46a82f90b1e 0xbe4460877b05ea 0x8fa5bdc2f50116 0x23025bec3390652) (w 0xbe42c78a1713fe 0x1dec5bd808b05ea 0x22c17a82f91182 0x1c1c0728aec96f7)) (q (w 0x8cc11c834c96ff 0x2df413a8ac49703 0x2e1637587549707 0x18025c3cb2f04ea) (w 0x25d41c84b898b8e 0x1d9c1bd497586ba 0xbd417e88329717 0x22e0458b7b171b))) (q (q (w 0x1d643ab869714fd 0x259418d886696f7 0x24a418d885c971f 0x10c452987d49723) (w 0x196c32e8a53876e 0x1d8c3b6896e9727 0x18a43128926972b 0x2e6616189b2972f)) (q (w 0x2d7e5b38b5f1665 0x1cf45b3c6e70bd1 0x8fc1b687569737 0x194439f4b9d94fe) (w 0xe3417082e70dd6 0xeb44ae42e7866a 0x95c0f34b9f9252 0x12242f54ba18052)))))) (q (q (q (q (q (w 0x2e8e0278ae08bd7 0x1a8a1fcc3a107f1 0xe841f846a38ca6 0xfd61d083f487e3) (w 0xfca2e4c3a50b91 0xe8c26d43f38742 0xf161cf83c489b7 0xf0a1e0c39f0781)) (q (w 0x141c4ca43c3873e 0xfde1d083f6932b 0x1a0233fc6510cfd 0xe7c54946818ca2) (w 0x1b4e07986d29527 0x199a334c6490cd1 0x192433246678c92 0x7d60df81f48ccb))) (q (q (w 0xb020fbc1bf03ed 0xe5c1db42c18382 0xf6e1cc83da876f 0x7321eec39907b9) (w 0x192c34641cd837a 0x1a2e325868a8d1b 0x73a2e2c64d0b89 0x1c2c4d541cf837a)) (q (w 0x272e28389ca9357 0x2af252cc70914b1 0x68c5674abd8e12 0x2cf63078b3c959f) (w 0x25ca4b8c71312e1 0x1c245cd49738e26 0x2bb63808aec9737 0x29e2575c33f15d5)))) (q (q (q (w 0x19445264a79846e 0x2b8e3bd8ae2949b 0x2e0a507c3a1141d 0x19245c94385870a) (w 0x2b963848ae49707 0x2d5a4c4c71d1311 0x1e4c0054b578e26 0x1e2e3c5800a8f27)) (q (w 0x8c2005c7910015 0x1f1416042318f7a 0x1e463ef84308583 0x10c23dec7e10861) (w 0x1f9c21847c58fca 0x17163f985c48863 0x8c238dc8090e35 0x20143c84231900a))) (q (q (w 0x1f2640387c88f23 0x1ef23c5c8070f15 0x200c3d047bd900e 0x1ec640187b08f43) (w 0x1f523dbc8030f6d 0x200c3ed47d59006 0x171640185c48fb7 0x2a3ccc7fd0f31)) (q (w 0x1fc43cd400b8ffa 0x1e8e3f887a28f37 0x1e4a3ebc7f10fad 0x1fc43e247938fe2) (w 0x1f3e3e887ce8f8b 0x1ed23cec7d10f39 0x1f443dd47b58fa2 0x1e963e887a48f77))))) (q (q (q (q (w 0x1eba3e6c7d10f99 0x243c00c47af8fa2 0x10ee21d80188fa3 0x621d1c3a30031) (w 0x225400c439f873e 0x1f8648680188fbf 0x621cac3950031 0xe9400c43a18742)) (q (w 0x10d621a8018874b 0x62220c4410031 0x241400c47e59156 0x1fc647a80188fcf) (w 0x623f9c8f90031 0x245c00c47fd91ba 0x201648980189007 0x62403c8fd0031))) (q (q (w 0x20e400c48099212 0x225648080189073 0x62455c8c50031 0x216c00c48199032) (w 0x5e00b84448033 0x1112008c0110889 0x70c2e24015802a 0x17163858aea888b)) (q (w 0x2cb242dca9105dd 0xdf41c248c58c4e 0x23761cb8b82870b 0x17a247ac77515c9) (w 0x247a47cc7350cb2 0x79a47ec6290c42 0x24061718ab5004a 0x18dc25c83bd0849)))) (q (q (q (w 0x1c841538344920b 0x19ac279873d0d92 0xd2a484c6390e12 0xb8c2f182c50cde) (w 0x7643868b5905ba 0x12cc35f490d8c72 0x9743a0490f8cda 0xd2c17049138cfe)) (q (w 0x245e3758725156a 0x2a460ec82c705c5 0x138a572ca1505d5 0x1b941754aeb81ca) (w 0xa5c32d8b60965b 0x12e431e84229707 0x231c1e688d09727 0x18cc34786c0974b))) (q (q (w 0x15b42b587c4974f 0xb0c0eb82e29753 0x18644674bab8e16 0x188c48f4bad91ae) (w 0x1b7c48b4baf8c32 0x183430c8962922f 0xc6418d88549763 0x288c0ff83a29767)) (q (w 0x244e489873c976b 0x2ede2bd84a70b6d 0x2ee637c86fd119d 0x2eee463861f119d) (w 0x2ef64ae861f1251 0x894174836b0fdd 0x1a3c319898b044e 0x18cc4c54bbf8402)))))))) (q (q (q (q (q (q (q (w 0x188c5b04bc18d1e 0x1a3c100860296c3 0x2f1631c85c71787 0xe145e3c3650721) (w 0xb7a1c2c38d16fa 0x2c341628bc9805a 0xb745d08150961b 0x175436a872a9743)) (q (w 0x13345234bcb8dfe 0x3742724a47899e 0x2f3e24a859e979b 0xb745e8c1c50bad) (w 0x139426f80d50db6 0x157c2824bd38e0a 0x1d041298a0297ab 0x1c743ab4a0389e6))) (q (q (w 0xb1458682e097af 0xaa414f823e961b 0x123c24a843097b3 0x167c4ed86b0892b) (w 0x2f6e2b1859a93b7 0xbc5eec45d0789 0x2f861628b3897bf 0x2f8e324864b0d59)) (q (w 0x2f9616384d701a5 0x19a25f3c0ef025a 0xbaa334c7c50fee 0x2fae1618be986be) (w 0x137a5f6c0d509c5 0x8b41aa4bef8a62 0x14c45ed435386a6 0x2f6e231867e86ab)))) (q (q (q (w 0x2f3a5f8c7210e81 0xd9c5eb4bcf8a6e 0x1d025f9c7750b12 0xf7c3a14bf588c6) (w 0x5400b87fc97ef 0x2340604bf98022 0x2ff61d6840a97f7 0x236046807b0181)) (q (w 0x13825ffc77517ad 0x19643554c018a5e 0xe3e1b3838e9807 0x6f40e185d51135) (w 0x301e23a86aa980b 0x2454604c65b0ba5 0x302e1cb839d1206 0xc8a606c5390b3d))) (q (q (w 0xbfc11887c78f8e 0x303e1b0838885ff 0x304632d85391795 0x2672609c3610eb5) (w 0x193c17f4c158e1e 0x1caa17fc7350e56 0x1c643974c178c9e 0x137a18bc3171833)) (q (w 0x270a60dc39b072e 0x1fd43334c1d8eea 0x9142268c1f8f22 0x192460f4c218c92) (w 0xe3e3bc838e983f 0x127e24f87910fd1 0x29123f4c2c305c1 0xdcc5eb4c238ee2))))) (q (q (q (q (w 0x309e3478a44984b 0x2f5a614c64d0ba9 0x9ec5274c2b8ee2 0xcc45bd4c2d8ca6) (w 0x30be3bc83610716 0x1cd260bc649182d 0xecc53142438486 0xc4c60c4c318cc2)) (q (w 0x1124553872a8627 0x6541c74c198cc2 0x30ce2c48874871f 0x2dca61ac0450be5) (w 0x175261bc26704ca 0x17ba61cc6f90b86 0x21ba61dc47108ea 0x1fa261ec3350666))) (q (q (w 0xe2a61fc70b066a 0x10c61a4c4186c2 0x310e2c4888c986b 0x174a622c68f0d8d) (w 0xcd454a4c478b86 0x1dd44774c498e16 0x1de44784c4b8ee2 0x21b2626cc4b12de)) (q (w 0xf943004c4f8ee2 0x314e347863118a3 0x315638785c31869 0x2de262bc4bd083d) (w 0x19246144b798e1e 0x1cb6553872c9853 0xe7a553c58910f9 0x12642054c598062)))) (q (q (q (w 0x5c00a87e698b7 0x9141214c5d8022 0x1d6c34787848487 0x1c3c5b94c5f8eae) (w 0x318e385893898c3 0x2fe2632c68f0c0d 0x11345314bf991da 0x1d844784c678892)) (q (w 0xab43624c698ede 0x31b634a8a4498d7 0x270a637c51f0aad 0x31c6385833f0ce6) (w 0xb40f382591839 0x31ce586823e83cf 0x268e38587711345 0x260263ac0170741))) (q (q (w 0x166a226c449089a 0x1c5c3974c778a72 0x1a4c102860298f3 0x31f63b88c7098f7) (w 0xd8461782ab16f5 0x544034c2f8ef2 0x31fe4a180170022 0x1a3c28286ed0c01)) (q (w 0x1d6a640c63107ca 0xf9c2804c838dce 0x31c450a8756990b 0x137a643c71d0ee2) (w 0x293c6394c89899a 0x1de44c18b7a98e7 0xa844c18b749917 0x101a5bac7790556)))))) (q (q (q (q (q (w 0x263427e43b18762 0x18c43478ade991b 0x323e3bc868f16ea 0x181a648c7210e7d) (w 0x5462c4c938d26 0x14f418d872e992b 0x2cdc2824c978ed2 0x2fbe2668bee966f)) (q (w 0x1d6a64cc52f0b35 0x14f42cd4c9b8902 0xaac150823e993b 0x194c32b8752993f) (w 0x328e24c881c9943 0xb8a652cc711305 0x327c1c54ca78dd6 0x32ae1e385049953))) (q (q (w 0x32b65e9830f1561 0x1c1429c865b14c5 0x213c574880e995f 0xf9c63a4ae99112) (w 0x544024c7587be 0x167a658c969002e 0xeec2124cb3892a 0x281c1e28420996b)) (q (w 0x172632a85c8996f 0x32e621180270835 0xb8265dc3c50835 0x9fc3514bc99792) (w 0x32fe5eb8a45197b 0x1072660c4d70745 0x1a5453e4cc3878a 0x331634b875494fb)))) (q (q (q (w 0x331e34b83750ea9 0x32a2664cb6f149d 0x18c62d4b0d961a 0x100c238859c98b7) (w 0x14e44574ca9891a 0x333606e8aec9997 0x1bfc1d586610ba5 0x333e60d88f68757)) (q (w 0xf6a61dcc3b0b39 0x1f5c3fb43db808e 0x7c3ebc665076e 0xe8a668c4e1049a) (w 0xecc4c04cd387ce 0x17ba330c6ff0cc2 0x30ec237c46f08d6 0x33561e384029877))) (q (q (w 0x23ca3fdc7fb0d19 0x335e1cc83970806 0x1672656c6ff1959 0x7e41744cd98ad2) (w 0x14e429e885e99b7 0x337e2bf84fc99bb 0x338634786310c01 0x13925e1c6331785)) (q (w 0x17c2671c3b501be 0x1c5436a875b0d0a 0xfd2672c70f0e5e 0x1562673c5f90902) (w 0x2622acc55d086e 0x8605e80bf0042 0x3b404cc0730fc9 0x2c7c2aec1250252))))) (q (q (q (q (w 0xbcc45282c30e16 0x33a61b088a6963f 0x49409480eb0131 0xbcc67440999652) (w 0x1fc07a812a99d3 0x33b65a888b099d7 0x1dec4c1833115f5 0x2294675855c95f7)) (q (w 0x33a62868ce90abb 0x1572173c70b05cd 0x22ec572455d8a1a 0x2e04128823f0606) (w 0x1ca445d838d0722 0xbcc453877b0132 0x33a4286855d059e 0x229c3c083848133))) (q (q (w 0x33a404c88bf163e 0x25e204cc50d1176 0xf54024455d86a2 0x1f1402b809d0212) (w 0x1f0438b81270f26 0x1cbc1da80d501b2 0x19845588b510626 0x223c2a1831b0ec6)) (q (w 0x2c62024c8b91152 0x124458809d9376 0xa2428682ed03da 0xc6c2ae837b051e) (w 0x22fc45a88af0ec6 0x1b8c37a870b0e1a 0x6c440881b3114e 0x66c43881a710a6)))) (q (q (q (w 0x1b12024c2c302d2 0x272c67643d58eee 0x22bc07680f50fca 0x22ec5728ab501aa) (w 0x214c45280490586 0x1df439e455d834e 0x22fc3b98b3e8deb 0x229416180490aba)) (q (w 0x2640d988a705e6 0x9644e140499176 0xb0c3b98ae50133 0x157645d870b152a) (w 0x22ec2ae87731689 0x1f0602587e48abb 0xe124e5c66b0e79 0x327c5e3438586c2))) (q (q (w 0x2c7e599832916fa 0x229c0d987810709 0x22ec2ae88a505e6 0x1d9e3b38b828abb) (w 0x2b9259fc3ad1959 0x2bb406a8b83956a 0x2abc59f88b50e1a 0xb0c2a187011176)) (q (w 0xb0c56e8978978f 0x2d943f24ce98e1a 0x22d467480ed01ea 0x2f1c30a861f116e) (w 0xbcc3b188a50586 0x229c18d8049115a 0x22fc0d388530366 0x26ba675c8af0aba))))))) (q (q (q (q (q (q (w 0x3cc09249af8c2a 0x33be5e38ced90a6 0x22bc677831b19d9 0x22d430f88a50ec6) (w 0x2dbc5554ced915a 0x3544298ba119df 0x32b4271852f0a86 0x22bc45883ad0996)) (q (w 0x22d430f8ced0a12 0x1d8c37b88ad1176 0x3cc5c14ced914a 0x33c638682c31176) (w 0x2d9445b4cf3914a 0x3d45e387e50c2a 0xc6c67488af01da 0xb0c6768cf310a6))) (q (q (w 0x22b41798763114a 0x33ac2ae88bf0092 0x33ac0944ced86ee 0xd844ba8af499e7) (w 0x2d444298af58ef6 0x35467985091162 0x33b44538ceb1176 0x22bc090855d117e)) (q (w 0x19bc4c14cf399d6 0x2dd267ac6c10722 0xc0c1754cf78d1e 0x327c1ad838d0607) (w 0x33b4453878319d6 0xeb4203435b9176 0x15d402683f499f3 0x26f267dc4ff0a02)))) (q (q (q (w 0xb2c3e049bd8a12 0x1f0601182eb05de 0x33d267ec66d0d91 0x22dc45a835b0d1e) (w 0x188c30a861f117a 0x12445688bb0c16 0x33b4453877b19d6 0x38c1e78a4899eb)) (q (w 0xc5c204865f01b2 0x126c5b08b510a86 0xccc408826310a6 0x223c45d8ae31552) (w 0x1c043af88b91152 0x214c5c38b029493 0xdf452488a516fe 0x2da414184cb1176))) (q (q (w 0x22b43bd89ff0ef6 0x1245b4835b117a 0x15c675855d117e 0x33b4453877b19e6) (w 0x11ec646455d99ea 0x1314524c47713ff 0x11645b4835b016a 0x14242bb85bd0b72)) (q (w 0x1243bd855d1162 0x33cc67688a719d6 0x12c0934049915e 0x19642e940b585da) (w 0x159c27f88b086b7 0x186445e455d8abe 0x12644564ae3916a 0xe2c35b8c1c96c3))))) (q (q (q (q (w 0x2e1e562869716fa 0x15723e0c7c10251 0x21c45bf8c8d8992 0x1f040d2819910a6) (w 0x22bc02488b318ee 0x33ce3ba838499d7 0x82267ac55f17fd 0x33fe029827b0bfe)) (q (w 0x33fc680c7751589 0x69456088529a07 0x2c7a682c8b319ea 0x341454188bd0efe) (w 0x22ec67588bf19ea 0x2c7e45780491166 0x1f02675c4970b39 0x2c7e58f8811035e))) (q (q (w 0x2e1a3e0c1690f81 0x22fc45e8cf5965a 0x2c7c3ae87610ed6 0x12445987c11176) (w 0x288c28047c186c2 0x1f0417988a6963f 0x30463b28c108f83 0x166a682c0730745)) (q (w 0x15742cd4d078ace 0x4940b4819110e2 0x1c2c45f85390ec2 0x3cc02488b30dc6) (w 0x2402684c7c1114a 0x229407981270586 0x24064578d090f82 0x2e0a684c49d0b3d)))) (q (q (q (w 0x33c44804b838586 0x22c2480c7c1114a 0x15762b3855d09ae 0x4a2678c1970249) (w 0x17ba685c06b032e 0x1f92686c6870796 0x342c67880f501da 0x13846468ac099e3)) (q (w 0x17b410480b501aa 0x2d629d82ed0df6 0x3d40dd8077024d 0x15745604c8d8046) (w 0x22da685c1850fca 0xbb45b78207016a 0x21c46468d0b0586 0x22cc429818506ee))) (q (q (w 0x22bc3e088a51732 0x22cc3b789010092 0x19ac58640b58092 0x1c2c19a8ca5183a) (w 0x1dac586c8bf117a 0x323645d875d0ec2 0x2042685c55f1581 0x5bc0c1887119e2)) (q (w 0x22b430a88b699e3 0x22c44e288ac9a1f 0x21c440885670932 0x157c0948363035e) (w 0x2d865b088109a23 0x1ae688806b00e6 0x1574092819910e1 0x1fc5b0455d81da)))))) (q (q (q (q (q (w 0x3d40118127035e 0x2b04035855d0fca 0x214c678853b0b3e 0x229c64688af1202) (w 0x22cc3e088a5016a 0x2e64438406b8092 0x2d642f340b58ace 0x1f0603f81208abb)) (q (w 0x1dac3b08b0d114d 0x240645d875d0ede 0x14ec45f8a1110a5 0x12445988af0a72) (w 0x2d860398120961b 0x1f4e3c387d3076d 0x22ca2f5c5eb0eb5 0x22c2646c1690b36))) (q (q (w 0x6342cd40b5816a 0x323409080851022 0x2c345a388a7016a 0x22cc03589010a16) (w 0x14ec4c740b58092 0x2d406a80f310a6 0x22bc37d80491166 0x2d6035850b1162)) (q (w 0x484480c0d5131d 0xb2c02787e500fe 0x6644d989ad02ce 0x157c2b3836110e2) (w 0x22c445786fb1166 0x1bec4804b0d8a16 0x142c45888af1203 0x33c61b082ea991b)))) (q (q (q (w 0x2d843f28d118596 0x1f0664687c1191a 0x1f045b0c1690b35 0x33d23e0c8b3161a) (w 0x1d8445e88bf06c2 0x2c3645d875d0ed6 0xcec0d287750719 0x22fc4298c8d86c2)) (q (w 0x1f0429c853b19eb 0x229417988a7161a 0x12445988af016a 0x340c28240b580d6) (w 0xbac37885970abe 0x125c586850f05de 0x22b4457853b06c2 0x1ac64688531166))) (q (q (w 0x2aea3e0c049016a 0x1f9421b825b00ee 0xaa416581390712 0x294104885b05d6) (w 0x58c177804f04f2 0x5bc408887102ce 0x167c2af81690306 0x4f429e83610b2e)) (q (w 0x22b424b86a51176 0x1f0445f8765016a 0x17aa09cc0491166 0xbac5ec85eb8dd6) (w 0x9e40978b03181e 0x22ec0b38163009e 0x33fc282427985de 0xbac37586f10eb6))))) (q (q (q (q (w 0x9e443885671162 0x165c17788b30abe 0x1244598765092e 0x22fc09c8853034a) (w 0x332c05a88ad0f82 0x1f0445f80491166 0xcdc1c4413986c2 0x1f0658a897084f3)) (q (w 0x327c29c8b610721 0x2cb45c382c9117e 0x22ec1b0877905d6 0x4e445e88af161a) (w 0xbaa55dc0491166 0x1de43ab8b0d8dd6 0x22f455d855f06c2 0x77c2f141398272))) (q (q (w 0x26411f4abb8cde 0x22943858a9516de 0x4e445388bb05e6 0x25e4452409986d6) (w 0x4e4453809905e6 0xb0c38582e08133 0x332e17988a5162b 0x13842cd84c917a9)) (q (w 0x1f9429d81851622 0xb0c42986fb0a1e 0x3cc07688af01ea 0xbcc66588a501aa) (w 0x2d403580491166 0x2643ae8139114e 0x138c16a85d680d7 0x1c1454240998e0a)))) (q (q (q (w 0xbcc66488a485ab 0x4e445388bb00d6 0x1c342e385e280d7 0x187c30a88b5116e) (w 0x2f1c12e82550c16 0x2aac1808853047e 0x2f1a542c8bb061e 0x214c3f2831b135e)) (q (w 0xb845e480f301da 0x187c59f49af8586 0x26bc38688b5178f 0x22bc3b48539150a) (w 0x229c5b7897905da 0xbcc45282c3117e 0x229c03580b5115a 0x12602488b30272))) (q (q (w 0x1ae24687a50861 0x2d607880770241 0x20c209cc27f0e8d 0x2f323a3c04905f6) (w 0x2d1c45248af875a 0x12441889af85ee 0x13823a3c747114e 0x92460f4a8581c2)) (q (w 0x302637f8c08979b 0xe343ac82751605 0x2a06540819506ce 0x29fa665c2fb114d) (w 0x28543ac87570272 0x12466588309a07 0x12e43644049935e 0x332e19e8a9e935f))))))))) (q (q (q (q (q (q (q (q (w 0x1aba689c543115d 0x1244184d15852e 0x345e1d684e48093 0x141c68cc4b90b79) (w 0x146428d84e09a37 0x1bec07084e28a37 0x306a68ec3970736 0x139268fc5390e02)) (q (w 0x150c60d4d218a76 0xa040b34d238e02 0x5dc5414d258eb2 0x12e428385b69a4f) (w 0xe643118aa09a53 0x1dc439e4d2b872e 0x1be430c85d29a5b 0x23da697c39d072e))) (q (q (w 0x2bac42c4d318df6 0x34be32d8d2e9a67 0xf8634d83e10c01 0xb7269ac6210bad) (w 0x1a3c3a94d3783b2 0x1e6424d80689a73 0x15143be87eb1222 0x109c0038003122a)) (q (w 0x1d62213c58f085e 0x1e6634a85458af6 0x1fae00b80110729 0xe741cb81c71a69) (w 0xcec2794d358dfa 0x24443c185ba9a77 0x101c20286230916 0x6cc2af812100ae)))) (q (q (q (w 0xe6447d850f09d6 0x101647983970736 0x27d251cc2b11471 0x2240934d3d8562) (w 0x216429d8cce9a7f 0x23dc0d981a511fe 0x350e18281369a83 0x23da6a2cb79120d)) (q (w 0x23ca6a3c0d509c6 0x32ea6a4c9071376 0xce439f4cbb9972 0x352e33c87090e3a) (w 0x331a6a6c6770e89 0x12a42de4d4f8e3a 0x13fc23f85009aa3 0x355604181209aa7))) (q (q (w 0x1d9453b4d57832e 0x356e0bc859a9ab3 0x1a142f74d5d8ed2 0xc2c18487569abf) (w 0x67e0cf85bc8617 0x13543ab83670275 0x2a826b0c30b0dd2 0x140a550c3970732)) (q (w 0x32f43ab43ed87da 0x1c41134cbd8ea6 0x359668f89149ac7 0x18124e5c7091395) (w 0x359e1f485c70406 0x16e26b4c6e909fd 0x10726b5c7810366 0x34da6b6c4ad0772))))) (q (q (q (q (w 0xac43644d6f8666 0x1c2433581449ae3 0x35ce06a8a0a828b 0x525f2c0ed17c9) (w 0x16da510c9951442 0x543f54d758aee 0x32463358c908fd7 0x1b123f5c90b0fd5)) (q (w 0x1fc4824d7784e2 0xf9c6b68a20920b 0x97c3404a2180e6 0x35e62e385e69adb) (w 0x101a6bdc5711449 0x2d4a6bec3970732 0xe6c5f64b538e12 0x15d43f54d7f872e))) (q (q (w 0x1c8c2964d818ae2 0x11ec3ac4d838ae6 0x1c743a24d8588f2 0x36261f286069b0f) (w 0x13fa0cfc57d033d 0xa4c3574d8b89aa 0x363e26b89ba9b1b 0x2d4a6c8c71d16a5)) (q (w 0x1b1a6c9c71d0682 0x1dc46a74d958946 0xe5c1cd8d469a9f 0x366634c86c09b2f) (w 0x1afa321c20b0c85 0x11e420e4d9b8d2a 0x367e039843a9b3b 0x3686038807d0729)))) (q (q (q (w 0x10826d1c53909bd 0x31d43f58af91b3e 0x15fc27f4d9f9216 0x367e6cf8da589aa) (w 0x242c58c81d515c9 0x17941ca82cb09ae 0x108422d83e707ca 0x2726cfcd9f084a)) (q (w 0x1cc1ca82cb09ae 0x362a04ecd9f0112 0x360625687eb1b02 0x3c442c8d2111ed) (w 0x360447f812701aa 0x1fc212842108ee 0x205a04ec397013a 0x2b0424c88590346))) (q (q (w 0x5a41cb83990806 0xbbc16487ee9b03 0x804112822705da 0x185431489071152) (w 0x1c245c34d9f9216 0x236c488891506c2 0x1d743b7876b0ec2 0x36a638e8afe9b4f)) (q (w 0x138c6d5c0d5024d 0x1bec1cb839b1b5b 0x1c2448a4daf91ee 0x369a6d8cd1f0bc2) (w 0x941ca4da79216 0x1bbc165804b0bce 0x36ce17582ef0dca 0x2a4638680ed1521)))))) (q (q (q (q (q (w 0xbcc45488c31b42 0xb2c1764db585f2 0x22a41008da11b6f 0x36e630a8629120e) (w 0x23cc6d780571afa 0x12e4212409d813a 0x23fc2b388769b5f 0x21da6ddc1a70322)) (q (w 0x13ac6dec5671732 0xe6c1cc82f31186 0x36fe04e88fb0e22 0x21dc1b08db306c5) (w 0x13ac04e88fb0ace 0xe643888dbf11b6 0xe6c04e88fb11fe 0xe6c6a38126813b))) (q (q (w 0x4926d9cdb5072e 0x36cc46d81b31a8e 0x27604e83970736 0xe126a3c2010449) (w 0x1d7c46d89150366 0xe163ae890b0eda 0xe4464f82c905d5 0x36ce3ae890b06c2)) (q (w 0x2726dac0730251 0x15c6d6409d9a62 0x1bec1cb839b1afa 0x34c604e860b11ee) (w 0xe163b5838511fd 0x35066a082f911b5 0x1bec27180d5024a 0xe6c31d88a911ee)))) (q (q (q (w 0x23ca04ec09d072e 0x23ca04ec09d1a62 0x285442d4d318a1a 0x9646d84dad9216) (w 0x36fe69589109b63 0x36b46d885e50cde 0x23dc38789070b8e 0x142447f850b11e6)) (q (w 0x370604e871111f6 0x23cc6e0862b1b7d 0x241c284850b11fe 0x274388870f11f6) (w 0x15bc3d4810a9b83 0x370e04588fe8f53 0x244445488f31a56 0x3716315862f0c5a))) (q (q (w 0x24003842b0f51 0x1b942f34009885e 0x22a410081d505da 0x10ae2e3808b1b5a) (w 0x23fa1c2c3851221 0x2a72215cdc50856 0x1d6c0b18db10d3a 0x1c2438e8dbb0bce)) (q (w 0x347c538891510b2 0x230c43b837311ee 0xe6c4858dbd0ace 0x157c2158dc50b8e) (w 0x244438489b68f53 0x23cc68f8d2b122a 0x26de04e850b11ee 0x26dc47d87a909d5))))) (q (q (q (q (w 0x37142e3839b0732 0x482215c42b1b82 0x36e46cf47a981aa 0x138c0d887a8936f) (w 0x1e6c3dc47a9902e 0x2b40fa806980d2 0x2b60038003041a 0x8360d98db30709)) (q (w 0x151c3a986950fd5 0x19ac39e85a10a9a 0x244448a87090e3a 0x83446d876d0ec6) (w 0x8363ae8da711fe 0x33b41878d371185 0x5541bd808b05e6 0x13c4275800902ae))) (q (q (w 0xe642c7850911f6 0x26106810d0736 0x1c2438e866b1a59 0x2a8448a891102ab) (w 0x101446d41579a3e 0x55c47f85090012 0x14bc06a8269015a 0x138c2f985ef19ae)) (q (w 0xe6437d8d7d199e 0x4341ce83970736 0x1a32004c61507f6 0x2447b40ad84d2) (w 0x1d6c1b988768013 0x157c2b386850e3a 0x347c27585ef122a 0x55e1ce839b0732)))) (q (q (q (w 0x1d5c3ad86b30bc1 0x26cc37586e50dde 0x157c2b3887706e6 0x24441cd839909d6) (w 0x23dc0ab860b0c22 0x143428588ff11f6 0x370404e800911e6 0x302a04ec42b120e)) (q (w 0x35120abc9030e0a 0xe160f6820d8402 0x21dc69a89ad1152 0x13ac6de85671186) (w 0xe6c1cc87110c32 0x2b6a202c09d1206 0x157c2b388770d1e 0xe6c1cc890709d6))) (q (q (w 0x21da215c7111222 0x2de42b381ed135a 0x1c441cd839909d6 0x1014215c42b0c1a) (w 0x22a2202c09d1206 0xd8417746b39a6a 0x187c3068d488f37 0x2a8604486b2953b)) (q (w 0x15c4618d7d11e6 0x245442c81271422 0x138c68f853b01aa 0xe5c1cd8a9d199e) (w 0x216254ec8f70df2 0x245432c874514be 0x347c2e9852f0a76 0xe741cb890b199e))))))) (q (q (q (q (q (q (w 0x8044544adb91ee 0x2b6c3068621120e 0x1bc451182eb04ee 0x1be454e86e90dc6) (w 0x230c508885884ef 0x34d429d80d5122a 0xe6c66784e31a3e 0x2a7647b86f9072e)) (q (w 0xe6454e820d1151 0x230a106c1ed0c3e 0x83417682c30132 0x23dc1ce83970736) (w 0x7e456d40998c3e 0x23ca106c6b30df2 0x23ec13b850b0132 0x101604e8903080a))) (q (q (w 0x12e4359c0890849 0x188448888f31152 0x27448186190c3e 0x240a54ec40511fe) (w 0x236a550c09d1542 0x23fc56dc1b305e6 0x2a846d74c0b880a 0x4a2676c40511fe)) (q (w 0x34b66058d7d00ae 0x34bc4888ced11e6 0x33b654e809d1206 0x302c02b8bed0241) (w 0x23dc479861f1afa 0x23fc1cb839b0a1a 0x27448186f9080a 0x33b43058d2c97db)))) (q (q (q (w 0x2b6c0944c0b97da 0x2fb420288ff1542 0x2b6c60588f295b7 0x153433e873c95b7) (w 0x13545eb87eb142a 0x15dc3b983eb0dc6 0x142438e8b7716b6 0x1c4438788fb120e)) (q (w 0x2fb620288ff1216 0x23ca54ec60b1539 0xe6402b8aa1080e 0x2a860948a9d072e) (w 0x69c42c8aeb11ed 0x23fc1cb839b1542 0x27448186f9080a 0x109c0d385ba9543))) (q (q (w 0x3942af848b10b2 0x13ac2038cd70a5e 0xe6466784e31a6a 0x1be408683970736) (w 0x23ec56d891517da 0x23cc30f88f70a12 0x101447f8aa10a1a 0xbb2203c09d1206)) (q (w 0x34c454e44278402 0x23fc04e89030c3e 0x33bc42c4405880a 0x23dc38589151a46) (w 0x175c0e282dd05c6 0xe741cb890b1b2e 0xb0c04e89030df2 0x27620284071186))))) (q (q (q (q (w 0x1016013802f024d 0x2c7a203c4d716ed 0x13aa54ec04b009a 0x2a861cd83990ace) (w 0x26da1c2c3990709 0x9fc11f49b78c16 0x75417682ef0592 0x48256dc90b0402)) (q (w 0x335c06a85911b02 0x35f402b84e309be 0x23dc37d83970736 0x36fa5f6c8f3136e) (w 0x1d12605c8f30d1e 0x347c26f89150a5e 0x1a6c12a87eb0e46 0x1bec1cb839b1b5a))) (q (q (w 0xee42ee85df11ee 0x49a2efc09d1816 0xf9420888fb1ae6 0x23dc04e8397081e) (w 0x115c3618910881f 0x103c47983c11a56 0x177c3008dad049e 0x103e04e85dd0b8e)) (q (w 0x35f402b80650f51 0x1bec1cb839b136e 0x103c6e1406591ee 0x171c55e8dac881f) (w 0x23fc20788f71aca 0x3684112440f8116 0x180c1768adb0596 0x171c20788a90402)))) (q (q (q (w 0x34ac03288fe881f 0xef403288f28bbb 0x9c0188d471152 0x24522efc09d081e) (w 0x23fc6d68d1f157a 0xc42e388f70bbe 0xb8a207c09d081e 0x23ca2efc2c30e1a)) (q (w 0x4940908009082e 0x3504004c70f013a 0xe5c1cd84e301aa 0x23ea20bc8f70df6) (w 0x49c43b850b1542 0x2fb400480890322 0x369c20b88a90e1e 0x14ec42c84e301aa))) (q (q (w 0x1bec1cb839b1836 0xb8a3d4c90711ee 0x1fae38681d901da 0x4a23d4c40f0f51) (w 0x1bec6bf49b78112 0x69c6994adb91ee 0x1fac4618adb0012 0xe5c1cd83950596)) (q (w 0x105c45488f70df6 0x1ea447f840f120e 0x18540f685f28013 0xef401888f3044a) (w 0x2741ce8399004e 0x241c20b88a90e1e 0x75450a47a9881e 0x7fc03882ef044a)))))) (q (q (q (q (q (w 0x105c45487a90012 0x26485840f120e 0x1a240fa849b00d1 0x35f42f785f319ae) (w 0x244447989070e1e 0x82c31c863b0c5e 0xe7400380030732 0xe004860b021a)) (q (w 0x244431685dd11e5 0x22a420b89070c56 0x832001c0090006 0x26447f40078dca) (w 0xfec1e184050a12 0x23ec0018903013a 0x2d6c47f40098e22 0x23cc28583e504ee))) (q (q (w 0x1c3c47d89070012 0x2600189030e22 0xc481850b04ed 0x26cc00389ac80d3) (w 0x1c7446180031206 0x2a8427588771b7a 0x23ec215861902ae 0x23dc1cd839900d2)) (q (w 0x1e00480031206 0x49c044808b1151 0x1c47f850d15b6 0x187c1c282ec800f) (w 0x1c161890311e6 0x19445440098006 0x2600388f30012 0x2bac42c81a70241)))) (q (q (q (w 0xe5c1cd80091186 0xbc01388f70df6 0x27400180070786 0x244415988168013) (w 0x335c695821f0932 0x22a4479861f070a 0x9c4818a931a6a 0x27400180070786)) (q (w 0x3592032c00911fe 0x230c16182e30e16 0xbc00488ff00ca 0xc00383c31526) (w 0x1d4a001c8f7013a 0x15ec63640078aee 0x1961b982f08013 0x2162034c1d90bbd))) (q (q (w 0x129c53e40998666 0x1fca04ec7770866 0x24d400a8011002e 0x8361b68be082af) (w 0x9de07680f50fe5 0x140c27f83ef1981 0x76416282de870b 0x101614c89d08787)) (q (w 0x297c349829d0d81 0xa74113440f89e6 0x132c278441783fa 0x120402683f88857) (w 0x10c22eec41b084a 0x7923d4c4550a32 0xd0442b48178062 0x17cc13481f490b3))))) (q (q (q (q (w 0x171c4dc48778bde 0x184e3098d0c9153 0x23ce0c68179101d 0x1e5247dc18b1485) (w 0x2ac247fc0db01ce 0x5c41c49038a72 0x241e4248011002a 0x24462a384d51af5)) (q (w 0x274630a862312c5 0x8fa521ca151589 0x1cf412e8a7d8602 0x446584a938e82) (w 0x1dbc2cd4aa192d2 0x2bae26a8cde95b7 0x2f8624c81770b39 0x13ba5f6c0f51569))) (q (q (w 0x302e26587110206 0x48409280850a1d 0x74c152822298db 0x14242814cb180f2) (w 0xefc33d85e89983 0x22a631788a8999f 0xa0614084890d45 0x2daa66bc6eb165d)) (q (w 0xd7466d4cdf81ea 0x85450a82e899db 0xb0c44f82e3156a 0x34362bb8cc099df) (w 0x226c450865b1809 0xbe4447863b0c7a 0x1f7a450c6f70c16 0x301617680f503fe)))) (q (q (q (w 0x1fae16180690fd6 0x1fac44d83ad0bad 0x1bdc30581c3037a 0x228644c88a1112e) (w 0x228645082fb105d 0x228645082f9111d 0x224a68fc2fd111d 0x22864508d23968e)) (q (w 0x2cea695c7610b35 0x22844518c49042a 0xbec44942158586 0x3b46024215842a) (w 0x228c38582c319de 0x85610a882f1142 0x261c6388b5318e5 0xb0c44f8771168a))) (q (q (w 0x19024c3c71d0e16 0x2c4c17681df040e 0xb8416f80ed0fbe 0x1c2c161889f1792) (w 0x332445088a3130e 0x2284451889f105e 0x85468f48a1842a 0x3d45d542159142)) (q (w 0x8a404488969143 0x1d8c2a18251167e 0x228c44988510696 0x1c2c5548aab0602) (w 0x227c17182dd1132 0x18344bc8b6f042a 0xb0c1768201113a 0x2c4a10ac7eb1136)))))))) (q (q (q (q (q (q (q (w 0x85644f821503a2 0x85407680f50fbd 0x85616182ed03fe 0x85441782fb1a45) (w 0x1fae1388220842b 0x1b0a44bc0dd16a1 0x81458b489b8972 0x2c5e2e38c52930f)) (q (w 0x85444782f91a45 0x2cfe53f86f2842b 0x4a2602c5a30249 0x1bc41714a9d953a) (w 0x153433f873e98e3 0x33260ef8abc98e7 0x2b12677c1990719 0x1bec4c74d1f8d1e))) (q (q (w 0x34b60e882209a47 0x1412697c45f0781 0x2f52698c75b0dd2 0x14f42cf4bd5878e) (w 0x14e44c74d338932 0x1f403887de931f 0x350624c859e9a6b 0xf0a649c1fd1925)) (q (w 0x34aa6a2c70d064a 0xd845184d498abe 0x35ce03881209acb 0x8a26bdc6951b29) (w 0x8fc03e8d7d83a6 0x7fc0fc84050fbe 0xbac17782cb0592 0x17823efc361113e)))) (q (q (q (w 0xb241744d7f88b6 0xc7c07282d89b03 0x224438181bd0382 0xf1c45441bd842a) (w 0x85417b88908383 0x29ce53984048e07 0x19fa4ebc50d13ad 0x2b626cac46504be)) (q (w 0x2242874ad98a1a 0xe2a6cbc1250242 0x1a5c5be4d9f861e 0x369e23c85be9b43) (w 0x340259cc2c91671 0x17c43428dad86c2 0x13ca0dfc1c3037e 0x1f7c44941c38a5e))) (q (q (w 0x224417a888f05e6 0xc41e04db1842a 0x36c4381882e9b67 0x96469a821e9b63) (w 0x2df411f84050e7e 0xd5c37586e50596 0x80417782ed06ba 0xbd4179888f1126)) (q (w 0x224444f8703105e 0x142c4dd4703842a 0xbcc0df88929a6b 0x2244381889d0e1e) (w 0x228c6d8860b042a 0x2c845818a72837f 0x6f442881a512ea 0x223c449882f1132))))) (q (q (q (q (w 0x227c17a82f305ee 0x1dd40df82151122 0x85444882f31126 0x8645818388837f) (w 0x1f7c1b082ef03f2 0x69417a888f113e 0x6fc45181bd10a2 0x20bc17988931132)) (q (w 0x6f610a889105ee 0x1112001c003106d 0x11946b641bf873a 0x111668e8002842b) (w 0x347a381c7751a95 0x142c6c747df8ee2 0x20de3bb8bb6905f 0x3182428c60d16f1))) (q (q (w 0x183462a488f8c1a 0x224e3868cca9123 0x241244cc7091921 0x1dc46c9489d8a1a) (w 0x105e3198416913f 0xf0a3d4c6490f51 0x18cc64943c38e1a 0x1d9e30d87669147)) (q (w 0x30e2482c71d122d 0x1aa461049178c1a 0x198629f86608d53 0x2724bac50b1441) (w 0x1dd44fd409d887e 0x28863808ab093f7 0x298a334c6490cd1 0x1c046184a638e0a)))) (q (q (q (w 0x2ac63828c6694e7 0x2d7a5bcc6cf155d 0x1de46524bb78ef2 0x30c60d28af49843) (w 0x10aa604c6191811 0x1bfc396442b8e22 0x306637f8c188e5b 0x2bd2226c7010899)) (q (w 0x1dd45c34af5835a 0x103e319840e970f 0x3fa61cc6f719c9 0x1d1a007c0f9001e) (w 0x10e464740f985f2 0x29ce29f8a7281ff 0x3582558c44b1561 0x112c60c4c5581a2))) (q (q (w 0x113629f844c9833 0x32da630c76b19d5 0x2552633c421005e 0x1402647c6170c42) (w 0x3252648caf9176a 0x2d3c6874c93802e 0x32966ca8150992b 0x15ec3a94ccb89e6)) (q (w 0x1f4a672c6df0d36 0x1dcc52247d3837a 0x3006600873c99d7 0x13ca687c55110ad) (w 0x4042784d1d88be 0x134e38983cd09a6 0x16e42dd84b90a25 0x347e1e685ee8a27)))))) (q (q (q (q (q (w 0x256462e4d4b8b86 0x358638e86f298bb 0x35b6339833f09e5 0x34ea021c0430be9) (w 0x1b342704d3b8eea 0x2e6444646cd8db6 0x8926c9c8d91b1f 0x3f26cac07103fe)) (q (w 0x15ba07ec013001a 0x14126d8c7bd0fda 0x14cc26f4db989aa 0x6f43ca87d30862) (w 0x14fc54784de9b77 0x1e1c3cf80e89b7b 0x3b4092479f837a 0x370613d821e9b7f))) (q (q (w 0x249a6e1c56718c1 0x2ebe5d7895b0c3e 0x25ba6e2c69d0eb5 0x213a6e3c7610ed6) (w 0x20326e4c80f0306 0x37266e4816f02ee 0x1824578c65315e1 0x127424c89269b97)) (q (w 0x373e37284269b9b 0x175c2e982490ccd 0x20622e9c6db0d9e 0x209400a8011002e) (w 0x1b3e6d385b88ccf 0x16ea6d3c5770a09 0xbba6e8c4b30a9e 0x9a43574dd386be)))) (q (q (q (w 0x80459d4dd584ca 0x1abc12286689baf 0x96c53e42458d56 0x27540a5814d04fa) (w 0x134281414b82c6 0x29f61f28af684fb 0x1be006806f1985 0x1d1a3eec7dd07b9)) (q (w 0x330e286808b136e 0x1cf26ecc7731849 0x37764898ddb8cf2 0x112e2ce844b0b35) (w 0x2a3c3c1bd0f0d 0x6f43c5400b837a 0x291e0de8a468f17 0x1e323cac1bd0f29))) (q (q (w 0x6f43c9478d837a 0x1f0e0de87c28f27 0x8c23dfc1bd0f7d 0x6f417f4231837a) (w 0x278e0de89e285ff 0x16320dec1bd11fd 0x7fc11348ff8a3e 0xa3c4f14ddf80e2)) (q (w 0x125c48d428f893e 0x24f40e388b09bc3 0x24a424c88289bc7 0x1efc3db81f49bcb) (w 0x37a624b86ae9bcf 0x5c00880151129 0x12bc35f4deb929e 0x1e542184ded8ce2))))) (q (q (q (q (w 0x154c2a589069bdf 0x32760c28c9c9be3 0x241a587cb03161d 0x34045eb851f090a) (w 0x30744d284630eea 0x294a6f9c3350e16 0xd846f94df5892e 0x37de0b78ac09be7)) (q (w 0x34726fcc4d709fd 0x36846804d1d88ba 0x196c2f488429b43 0x37ee37786e50cb2) (w 0x9611380250441 0x1d1a514c6eb1451 0x9740a84dfd971a 0x2a643034dff84be))) (q (q (w 0x380e13e81229c03 0x140a702c6f105d5 0x2da703c38507ea 0x382603b8bd9011e) (w 0x1e9a705c1e10bc9 0xfbc302478b8f16 0x142c51d42038406 0x28ee062879e8f4f)) (q (w 0x167c270848d148d 0x1f8a706c3a9075e 0x29a2707c5650ac2 0x29a61778ae503f2) (w 0x2b942fe867b1c15 0x1d6a705c3bf05da 0x1d7c4784e11942a 0xea46f74e138eda)))) (q (q (q (w 0x9c017812a9c2b 0x14e46ae4e178782 0x386607284e49abb 0x178a70dc2f51175) (w 0x194421c85e11b66 0x14e42704db38caa 0x387e1b388889c3b 0x2562710c04d07e5)) (q (w 0x196c2ec4e238bca 0x389631586028bb3 0xf72713c0f31091 0x21aa714c7e30fb6) (w 0x1c2c39f4e2b96a2 0x24d2716c6510cae 0x38ae06a80f31c56 0x2352717c6e30a09))) (q (q (w 0x195c3aa4e3185ea 0xe9c2724e338ca6 0xd843bc8e329c6b 0xbd44bc88d49c6f) (w 0x38ee45d8e3986c2 0x278a71ec3611c65 0x194c6d64e3f8cbe 0x390e01783c09c83)) (q (w 0x157c2cb85391269 0x195c329875f0eb6 0x38cc3bd8deb093a 0x10e4221843f0cce) (w 0x38ec1588969055e 0x39044b6466786c2 0x1e543ee46678cce 0x195c3ae87548fbb))))))) (q (q (q (q (q (q (w 0x2492719c3610ca6 0x2c047164e3b98a2 0x1782716c96d0476 0x180a722c5e3102e) (w 0x24d2723c6530caa 0x8047234e498996 0x482725c9611c8f 0x27f43e84e4d81e2)) (q (w 0x3b407a87d093fb 0x394604587469c9f 0x388a729c3ad12b1 0x388e32883a7075a) (w 0x159c3ad83731111 0x395632986570abe 0x48c07880eb0741 0x3e44764e578346))) (q (q (w 0x2aca72dc6671cb3 0x27242f14e5d878e 0x194411e823b12b2 0x389c43549c98caa) (w 0x397e51184fe9c4f 0x2352730c2fb1091 0x109c1618e6385e6 0x396e72d866711da)) (q (w 0x1d6a732c52f09bd 0x15dc3ad4e678b12 0x23b2734c6530cae 0x39b63338e6b85e6) (w 0x2354737c2c305d9 0xb0c1744e6d9cda 0x256438689c89ce3 0x91c12685d49393)))) (q (q (q (w 0x194c32b8006849b 0x9ae13589e2800f 0x24d22eac3cd0f81 0x61471347c198ee) (w 0x39ce07587d09c4f 0x39d638b85330e55 0x142c4a7818b1091 0x85c1044e778a0e)) (q (w 0x272446a42178096 0xadc03782089cf3 0x172c42883c71726 0x25843338439046e) (w 0x396c736821703da 0xfd2037c4b90476 0xf3449242b780a6 0x10e6284850d1286))) (q (q (w 0xae425d82190845 0x199c11b806f057a 0x21441e3823b042e 0x39b40f68e5b12c2) (w 0x2d6c59e894280df 0x7b421f8925056e 0x86417988d51392 0x199c47680f91cda)) (q (w 0x27240378e5b12c2 0x39b410c82f311aa 0x1be33388ed01f2 0x2724037843910a1) (w 0x3e4179821911aa 0x39b40f6866711da 0xae2037ce5b12c2 0x8ec11b82190c6e))))) (q (q (q (q (w 0x398215cce6d0cce 0x199c476894f00de 0x39b410c80f880df 0x398a15ec66711da) (w 0x23b415e8db30e1a 0xbcc73c42bd8cce 0xaf415c843981f2 0xae633388ed0b96)) (q (w 0x365a15ec68913c5 0x39dc424886b01e6 0x163c0b4818b030a 0x24d471189250842) (w 0x1bc42883c70422 0xae44ac866711da 0x85c10c81ed12c2 0xe9c11d8e5b1cda))) (q (q (w 0x25b43858744842f 0x198c135837a8433 0x1cbc39a82170e2e 0x14e433089030626) (w 0xb8c187870b12da 0x7fc1618e4f05ba 0xbec10888d51092 0x214423980f905e6)) (q (w 0xae44ac860d16e6 0x24d437d806f0ede 0xa0c48586470e1e 0x396c4b0866711da) (w 0x389a037ce6d03da 0x1e4c3dc42178316 0xccc435426b90ee 0x11ce2d0873c8573)))) (q (q (q (w 0x2f1a028c05107e9 0x7b444745a18a72 0x25a471b88ec8ccf 0x7326d9c84905f6) (w 0x14cc64447b38f66 0xf644284e23875a 0x1caa0f9c1f31c4f 0x348a71bc7170a32)) (q (w 0x250a087c97d021e 0x5cc444810f1cce 0x194c32b853918ee 0x4143ca4e5b926a) (w 0x1dcc0034e678202 0x38f63bd8e3c9cdb 0x398673088ed129e 0x30262e183ad1811))) (q (q (w 0x182c3088c5112c1 0x1d52628c6550ca6 0x39de32986570eea 0x25b417d8e4111d9) (w 0xdcc2c64e799092 0x194c32b87551942 0x23b2650c443087e 0x1f040c581731c3e)) (q (w 0x39846d9876b1cb6 0x1d4a3e0ce791092 0x36ce32986570ee6 0x304a29bc5370b3d) (w 0x23b4609c6530cae 0x21243e0855f05f6 0x10ae448842a8f83 0x1bdc424c4cb1b79)))))) (q (q (q (q (q (w 0x36f671587c09123 0x4a4011827d0fa1 0x1c4727427d8f82 0x387e3e081250252) (w 0x1c2c3b9847319d5 0x11ce32886530cae 0x102c4b4848b07a9 0x2a444ac83ad0ece)) (q (w 0x20c03e88250fa2 0x1944329805700e2 0x1d4a1eac7c100de 0x194c32b85b50b4e) (w 0x1f046028db28b6b 0x195c328870b0e7a 0xf540904c058ee6 0x249449a896d1b7a))) (q (q (w 0x1f0428685b508e6 0x84c16e43d591da 0x393c60281270696 0x387c17681a703fe) (w 0xb0c3e0823d046e 0x38f44a78e5107aa 0x39ac46a4213929e 0x84e4a78e3d0426)) (q (w 0x393c37181a715b9 0x37e458884ff04fa 0x1f042848b5b0586 0x1dec73485771cda) (w 0x23b417988d5000e 0x84c4a180070ef6 0x226c4924007929e 0x1894314821392d2)))) (q (q (q (w 0x253c03786510ca6 0x84a13ec0070c16 0x194432986110c2a 0x1c305894f00de) (w 0x9f472388ba8427 0x1c305821312c2 0x26a40c68824800f 0x1b0c003848b097a)) (q (w 0x1bc32886530c7a 0x9f63bf896c8427 0xd2e4358ac11269 0x1c2c3798bb514ce) (w 0x395432a86571142 0x163c2738ca10eba 0xf5616187c1000e 0x25844b882131249))) (q (q (w 0x5e41ea87851786 0x19545cc8e491112 0x163c2738ca11caa 0x398c72c88ed000e) (w 0x1f4726421391da 0xbd445d89f913fa 0x66446a8389069a 0xd84720858d1732)) (q (w 0x8f411b82131826 0x1f040378443087e 0x84e00384e70b1e 0x1f4211bc1850b3d) (w 0x2094025807717ce 0x85c090888910d6 0x5a40bc8185031a 0x25b211ec0070f82))))) (q (q (q (q (w 0x14e443583d59422 0x279c727859b1582 0x24d4176823d01f2 0x1f04003876f0586) (w 0x23b473182131286 0x110e2c48c5e847b 0x5a40c182b90711 0x9f215cc00700de)) (q (w 0x25a449a86c50a72 0x166c2ce848b093a 0x1bc32886530572 0x5bc444427d800e) (w 0x21ac560875b0b12 0x6bc1c48333126a 0x194c32b827d104a 0x84c4a1800700de))) (q (q (w 0x1d84716427d8f82 0x9f6003827d0eba 0x57e444815f10d5 0x5dc0c180a70fa2) (w 0x48c412807300fe 0x10fc11d850b0f4e 0xae60b480070f82 0x1c3b08e7712d9)) (q (w 0x3945f0815e88e7 0x24d441280a70fa2 0x249403e808300e2 0x8ec0b482b90242) (w 0x35400387c1087e 0x57e2858d3e814f 0x8ee41281af1aa9 0x16740af89250932)))) (q (q (q (w 0x1f042398007014e 0xf1c42840a781aa 0x142c31d850112b2 0x9f411e42b98f82) (w 0x9f41b0823c84fb 0x694560886a84fb 0x10fe00387c102d2 0x12645488e530815)) (q (w 0x20c03888250fa2 0x1c3e0805700fa 0x9f470d88d488e7 0x1e9e15f8cf08b6b) (w 0x8ee4448be10475 0x29c0af835f124a 0x29e3e0800701aa 0x256429d8d171249))) (q (q (w 0x17a443589350572 0x1f401780f10452 0x80437289fd12c2 0xbac70281ed03fe) (w 0x1bc32a865105de 0x24d215cc7c1000e 0xd8415c47d1887e 0x1f43e881208573)) (q (w 0x1f0417781ff13fa 0x1f441af823a8fa3 0x71415c815f124a 0x1bf400380a705b2) (w 0x84c4a187a70f82 0x8f42da827d11aa 0xd2a053c23d1c66 0x1dbc3e080f3042e)))))))))) (q (q (q (q (w 0x14bc10c4217800e 0x24d41d68bd30b42 0x1c3288657124a 0x85c69b815f12b2) (w 0x29c18782131286 0x235407c80070ede 0x85e47682f30f82 0x303a10cc07d0241)) (q (w 0xc3c0378e33087e 0x26da053c217014e 0x29c49a42178a16 0x8ee1d689b0814f) (w 0x8f63e080f11ce5 0x304a13ecb471cb1 0x9f471842b98abe 0x14e41ea427d9176))) (q (q (w 0x68c41284990b3e 0x2494239812102d2 0x250c3e080f302be 0x23b43b7827d0426) (w 0x14bc2cf434b800e 0x23b41a58e6287ab 0x142c1f3841c8697 0x1c41d38e0d124a)) (q (w 0x35472784e5006a 0x250c3e0890b0c8e 0x10fe00386fb0426 0x1e4465687f50ba5) (w 0x25642b183ad05aa 0x1b0c6ab86391112 0x125c24c8969104a 0x10fc0af89250922)))) (q (w 0x194c2cf848b08da 0x1bc48586510c8e 0x29c10989430f82 0x23b40c2876f04fa) (w 0x1c1a5886b0a76 0x109c8ed1cc6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,548888),(3,1925216),(4,1153060609002840271),(5,1805979735667294212),(7,98966516727957),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(16,515044718053547161499015979150),(17,118757994471557),(18,1044931881915957381),(33,35667370430758767548358663),(36,11275534376),(40,1035941177416278159),(50,11946737823),(52,125906229469332),(53,685850821877394178768682688578),(55,1925297),(69,1843241),(70,62871559003799854209179781),(76,869298644078583836),(78,9298244508218461790415),(83,15771435102),(86,1648379043718479911),(90,720662262310903941),(101,837758051981418645),(124,1376321),(126,98966516703367),(127,1085494517548261569),(135,3468402264857574121497),(156,16040476847),(162,1153060609002873052),(165,4746633559128757341112566428147860),(170,139104396026076),(171,119860593524820),(175,968384432145899668),(207,9445746394416664535185),(222,15089819494550180372486),(223,218259904036963),(224,127008962322503),(225,1153060608666992733),(230,10773132750418941878276),(231,10773348927599370608644),(243,626471412765983507183620628629),(249,463926292795170823),(250,1324083581899038726),(251,1324114368627269638),(257,8560329705974398263431),(262,9224218816401206665373),(265,129205502017621),(266,138554573168781),(267,968384432145957017),(268,761196308224704645),(280,1751958533056086060),(283,4722803382616404271133),(285,35062686146501874832449572),(286,129203153576070),(289,4722929496600915353645),(290,174245177189639822946320413744069488508994),(294,4280113054993776877613),(309,19608222563471558257265569583452962820),(315,815235655193903188),(316,7121298993149721706653),(320,131957436235919),(327,1248986025796747394734326425294449235749904430),(347,1035941177416278183),(348,15772164191),(350,18777597050402363529304283675741339692),(352,1819486138784964626),(362,454914145604223049),(366,103366241058964),(371,9445872482560035258516),(383,21270183520993843931090893664309051420),(385,12752232635),(387,9003029036947452944562),(389,140752388055195),(393,4722929496600915484731),(395,4722929496600915435549),(420,1135012671898681500),(423,9224471039423098011795),(425,174826644299806),(426,4722803382066983731231),(428,1053948428495978655),(429,8744279165676485886020),(433,972883633055670408),(450,1040453574210543748),(455,8892199941621991858333),(458,80273342496835),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(469,4612154448320548937801),(472,3837377671030823256069),(475,11953940561512800755716),(480,112163609419908),(481,1031427681311695017),(482,125358017388676),(490,995365892903272480),(493,12027664488512367419431),(494,12027736546106405347334),(496,1044962122311262409),(502,999917878962151559),(504,1035945575865450695),(505,963883583378350214),(506,1035941177416278150),(507,1035945575462789254),(508,1035945575865442438),(514,1053948428160475305),(515,123709555400851),(519,5192923329041194579903115133526173),(523,1085494515534733448),(531,15503605929),(533,3800484190580992688135),(536,15053020595190753755202),(538,112709740839044),(540,129208186339393),(541,113809252466820),(544,120406322233476),(545,623997346186962259453308027039),(546,5704802357),(549,576514084926234656),(550,576529477485076557),(567,4353900032388126875727),(586,123314603042287727034376258),(591,2271892346101135253292025345753104),(617,463918595274121235),(621,119861130453138),(626,50583239688212),(630,51682885550102),(633,1153060608667254972),(649,633898146196781235403343790232),(653,522469789684899860),(667,4722803378768113672224),(674,1153052361591742654),(684,138553499295900),(686,73753035317174659844440212),(720,54708616267050325069439049),(738,1153060604975915181),(740,15436906723),(746,35667149065321336745304102),(748,37783212016546201601605668),(750,591805464962424588981524570308),(751,125906229428372),(754,1062977070777794724),(757,8191210151072196845702),(777,4353940564784773193801),(801,1049465172316979241),(816,576529478558851149),(818,13429734148748914294828),(819,91816603738213),(820,307042076661112988414421516332),(831,1080994217999302828),(832,1135039063399170220),(833,5192920853161189796119410466226348),(837,1648379043718676558),(838,1648379043718479918),(849,1080995317645164718),(852,37480722203630075017445425),(857,70125667467947571225632921),(870,54432000286740),(871,9445746396616225054880),(873,9002880402216092672153),(876,4722929496600915443763),(890,76473782561672966145056988),(897,139103590424749),(909,1819522427433730106),(915,9003029041897000100018),(918,38690238400132502117711932),(929,972895731106570438),(931,1376296),(947,4612194980715517452305),(963,1751936540138848260),(964,4280081520999218257940),(965,19948382936384840604368900),(966,1787965337157812228),(967,4722929499899450531900),(968,14352044320389790793794),(969,1823994134176776196),(970,1842008532686258180),(971,945855437886095507),(972,1153054010859184318),(973,1581222),(974,3350799),(975,163423802254450952530827460612),(976,3252501),(977,3318037),(978,3350805),(980,15053034108739421585474),(983,3350817),(984,3252517),(985,14905203422929881440260),(986,3350821),(987,3252519),(989,3350823),(990,14499618272979467206722),(991,1783483730447679532),(992,1925272),(993,1842030525603495980),(994,14942340130748496445506),(995,117268165960611931365933084),(996,3219773),(998,3350845),(999,3350847),(1001,247610980104290664207699984388),(1002,3252549),(1003,277331515718200808123054522372),(1005,3252551),(1006,252563344724350999821138575364),(1007,139104396042430),(1008,80273342496875),(1009,14610298737421724516418),(1010,756685010740740136),(1011,1026900988382969956),(1012,134153036538004),(1013,8560149533948669903012),(1015,1053947328648847525),(1016,900800198816596040),(1017,80273342496852),(1021,1765472634030112814),(1022,864771401797632064),(1025,1134987379439861884),(1026,1080944183911415920),(1027,963850593599782998),(1028,1035908187637710950),(1035,887308094182588581),(1036,657604719426961424),(1037,900799097895395409),(1047,1040449724912705683),(1051,1085491220020134095),(1052,684627416702812184),(1060,38690238463189493031280717),(1064,56631627399206),(1068,9334917296341484306460),(1069,128658364154028),(1083,727944410248868925175312482310),(1084,711649014467035166),(1095,60480052568102),(1096,4722929499899114987597),(1097,125906229502109),(1098,1008886589873487968),(1099,562997787881611289),(1100,9445872508951535780027),(1102,8892362091551219982469),(1103,1139543212245295261),(1104,1139510222869700741),(1105,1085494517078286505),(1108,127008962560169),(1109,810728206269186100),(1111,3726656680789190877209),(1122,508946894631018513),(1134,309519165997544756919897989124),(1145,711647912471830561),(1146,9335106469516872687776),(1148,40546099102847311529354785999358230588),(1149,711652310518341665),(1150,125357748199465),(1151,8265145769249180598430),(1152,81919790997589),(1153,38690238436157449772236860),(1154,1130509071734243476),(1155,981897982155882520),(1156,42540427911503349861769561325069213852),(1158,623994626029937016361509421204),(1159,77380144857964065217847501),(1160,1139534415481462938),(1161,633901773896676373164203933900),(1163,59380540940324),(1208,463922444504809545),(1209,463924093772251215),(1210,70730610069669692843434119),(1211,99517413433477),(1212,1556661),(1213,846776247090651269),(1214,51682885672982),(1215,6383316631413488566420),(1216,38690238436163497556090948),(1217,128655814025388),(1218,99515734925349),(1219,1071984270167023791),(1220,9445872506203092517021),(1221,1071984270166614182),(1222,140753462083795),(1223,4612208489316315996180),(1224,137453853196399),(1225,56826191963905616159858828),(1226,123709488226505),(1227,8744567407048492089396),(1228,1067421288924741716),(1229,9297884160865784561694),(1230,4353927054535982620742),(1231,1139544860908855484),(1232,869283249036984350),(1233,1139543211641372853),(1234,139102986444981),(1235,8302034753247350628512),(1236,436900846270685216),(1237,1139534415548293293),(1238,1360031),(1239,77380144848956865694474416),(1241,1458335),(1242,8597047484457519939624),(1243,972888031773327513),(1244,1044962122311188649),(1245,1040450275608510665),(1246,1013428127752511641),(1247,8006751703237483102272),(1248,8006598580850152505374),(1249,1153060609204256956),(1250,999917878962102407),(1251,972895730502197383),(1252,1058473467928977508),(1253,9445872513900143747292),(1254,1026943867390058592),(1255,7121168378863580069916),(1256,131956831232073),(1257,9445818439364976648352),(1258,8191070527389791625358),(1259,77380144799410671112683673),(1260,8006589573650897764380),(1261,344407298648231451081537893374559454101536),(1262,9445872508951536042172),(1263,1153060608666992819),(1264,139104663273524),(1265,262470492037476332793191841836),(1266,1085498917540806828),(1267,11946762375),(1268,9445818439365111021737),(1269,968384434159108228),(1270,846776247359185044),(1271,9445818463007429492911),(1272,77380587593332633128796335),(1273,9445872513898734166197),(1274,1153027619291390105),(1275,12752068743),(1276,106114214781063),(1277,76473192036146037067686053),(1279,77379443782600725261574342),(1280,9445872513898734067869),(1281,633901773675270397285614624942),(1282,118761685926047),(1283,8560262140434176327816),(1284,9445872508949925167261),(1285,47834460618772),(1286,1080989265095893016),(1287,1040442028197224580),(1288,139100368904340),(1289,12752117929),(1290,15705039020),(1291,6641553030194527731764),(1292,725163659089313856),(1293,7895931627206777421888),(1294,725165861937872960),(1295,725165861937872926),(1296,4722929483406306213948),(1297,1728678),(1298,9335052421375286984858),(1299,72544109330912000043253896),(1300,1153060608667254963),(1301,1080947482110205976),(1302,8892375573760652378248),(1303,8560158544446727987336),(1304,9445818439365110866080),(1305,77380144848956864553394345),(1306,77380587593332631719485609),(1307,140753931845822),(1308,77380587593311188625367193),(1309,163423802254450953630540414980),(1310,972888031169290385),(1311,130856783601854),(1312,7969714102104837128325),(1313,1153060608801587372),(1314,140754468847838),(1315,262468981064678267941168398340),(1316,9445732883618252595407),(1317,5111771407403575510474127448834244),(1318,76171182140357687318487176),(1319,1139539361270243502),(1320,130856783429811),(1321,2150183033198643116711202311913476),(1322,76473561146694288360972484),(1323,6973445756352802979872),(1324,9335097462319832735908),(1325,9335151503865355395219),(1326,1098977826827305021),(1327,1139539361270186141),(1328,4280131071041755308100),(1329,3984965149814021595204),(1330,1126034062429536443),(1331,139100368904339),(1332,128655612543145),(1333,139100368904325),(1334,9335151503865624019122),(1335,4280059003001081602077),(1336,436895898602479645),(1337,563007134804648013),(1338,8412616123095850721344),(1339,4722875442960026640416),(1340,633898146676441616215547707565),(1341,9445818464106941382829),(1342,8523409192380991725769),(1343,16845750444),(1344,9445786930110839120029),(1345,4722875442960160522257),(1346,4280059003001081602073),(1347,810733700538114069),(1348,941322697374924832),(1349,1153027620096827559),(1350,8412616116498780954676),(1351,38690238463189493366759493),(1352,1031423831812808851),(1353,633901773896676369865131942062),(1354,134153036538020),(1355,6641476438213530296372),(1356,8634116660276118233255),(1357,4169401049959085973512),(1358,972895727750684807),(1359,1099004215777730733),(1360,1080983771162443888),(1361,38690238436163497556090900),(1362,1040441476293132328),(1363,122609975590942),(1364,1053948428361834670),(1365,1053946228801650845),(1366,7084401004151520624668),(1367,4722929496600915632188),(1368,468429892288651341),(1369,4169419070955336572998),(1370,1098977826827509908),(1371,8560081976655388778629),(1372,6641530481409864146996),(1373,73753367372096930460377261),(1374,9335097462319832473764),(1375,887272903971323924),(1376,4722803383716251172893),(1377,140753931976897),(1378,140754468847806),(1379,137454927200415),(1380,62870636653085369849487502),(1381,1040437078246555688),(1382,9297861642867715055701),(1383,7674552683927042113669),(1384,436896998315434013),(1385,671100122327326802),(1386,564561111289186329257218555968),(1387,38690238463189494776242268),(1388,8301940149613870915732),(1389,436900847075991584),(1391,9445818464106941358256),(1392,927833343063613574),(1393,1080989266169634856),(1394,15704932524),(1395,9445786914167584981137),(1396,633883637463353124092700229648),(1397,120411020517574),(1398,562996688168656916),(1399,66497856833787026402869393),(1400,131407143190700),(1401,633897844481704544924962390160),(1402,128657961525405),(1403,1013430327178879174),(1404,118761685827731),(1405,70730462351588719609512084),(1406,77380144848956314797605031),(1407,137454054727873),(1408,869298644079460476),(1409,1053948428361777309),(1410,6641476447009623318580),(1411,454910297112084500),(1412,68916151280401209981665300),(1413,7084351412871190749207),(1414,2056382),(1415,77379886544978794094379165),(1416,13356122247),(1417,15704957100),(1418,139100838862996),(1419,1085494519158989001),(1420,8486475169637500076200),(1421,126457998540934),(1422,6161744005855139651682),(1423,118761685827750),(1424,9445786914166779674781),(1425,9445818461905300488349),(1426,564555063856052548669203185684),(1427,77380144799408473029337248),(1428,7969898751339095335045),(1429,1458215),(1430,2007230),(1431,1153027619425738912),(1432,1130537659506532500),(1433,9445818461905300717728),(1434,127006345150639),(1435,549710364953677121268910669862),(1436,9224227824150619873437),(1437,12953469094),(1438,463926292795432998),(1439,9003029036946714640556),(1440,9224412490427845296295),(1441,103366240018453),(1442,1153060608532783285),(1443,1581237),(1444,1013416031782666400),(1445,124807187701924),(1446,1013416031782568096),(1447,126457259827241),(1448,562997787881611284),(1449,9445872513900143747260),(1450,1013428124397019272),(1451,463918595878494230),(1452,124806717800596),(1453,123709555400902),(1454,73752924623199418436657316),(1455,9445818461905300660384),(1456,725149915261157468),(1457,131956697014313),(1458,15503605895),(1459,9261364533069014925476),(1460,140750441808032),(1461,1031423832416747653),(1462,140754267127919),(1463,1482927),(1464,1139548710138978476),(1465,4353927054535982620710),(1466,1085498367785050289),(1467,123709555400914),(1468,576529477954854972),(1469,1153054010657718444),(1470,1139539361538744494),(1471,562996688168853533),(1472,1135011022027219100),(1473,134156123545748),(1474,140753461821619),(1475,9335151512112967721150),(1476,1071984270167023814),(1477,37783101119885884734701600),(1478,12080840745),(1479,9298194926832661831741),(1480,9298059818841827450941),(1481,72846082639502610793832584),(1482,138554572283969),(1483,131954817966121),(1484,1482911),(1485,77380587570812985120686244),(1486,9445786930109564158111),(1487,9298185943824139460677),(1488,564567155771003225575670390932),(1489,113260906135695),(1490,8486403092793753395252),(1491,9445818463007362384041),(1492,122407650373614628820762655),(1493,1139510222869659781),(1494,1080989266974941236),(1495,131956697792617),(1496,131956831232101),(1497,810733703222796349),(1499,1085496166010232992),(1500,15302295669),(1501,1026930678283706420),(1502,1135032463845720169),(1503,1085496168560271496),(1504,1085494515803168934),(1505,132506655146153),(1506,132506655170729),(1507,54708616267050324733894729),(1508,1098981675319574661),(1509,38690238400132502117908516),(1510,307042983687519092713074475045),(1511,4722875442959556911136),(1512,6087948019062310453316),(1513,56826191711672146827321412),(1514,118211593625671),(1515,140754468716734),(1516,1053948428160475281),(1517,1080994217999442092),(1518,125359158239364),(1519,125359158239381),(1520,4722803383715445858321),(1521,576522881891893296),(1522,968373436022988947),(1524,12953469087),(1525,12953493663),(1526,9002826357370961207429),(1527,522470889196527684),(1528,9445872510600199241915),(1529,139102650900639),(1530,77380587633871627382005948),(1531,972895731106570441),(1532,981897982156210240),(1533,62870636594536924620849285),(1534,3837377677628564643848),(1535,139103120662718),(1536,5192923331761572830885178405175316),(1537,8744333213820420685904),(1539,38689795678274732685918287),(1540,4612194981816908292169),(1541,423386199433142297),(1542,4722929486155085381664),(1543,106115489988768),(1544,37783101295547713162223652),(1546,495453140528439366),(1547,576529479565664348),(1548,4722929490004449828941),(1549,63777849122883),(1550,1139544861982597308),(1551,307042983687519092713074475052),(1552,9335137997463043432629),(1553,139104396099806),(1554,140754468716703),(1555,1153060609002889438),(1556,522476387627212836),(1557,139104395968702),(1558,1139542110049312935),(1559,132506050896053),(1560,1053966020816117913),(1561,1004420927289032734),(1562,4353900032388126400519),(1563,4353900032388327940143),(1564,4503165387915837660738304701071398),(1565,316948317206122673910615498784),(1566,869298644079050780),(1567,139101174407316),(1568,140750441906352),(1569,1135029716073283614),(1570,9445818460808339390640),(1571,4280131071041889673284),(1572,139101174407332),(1573,141304223629376),(1574,141295566585920),(1575,1157564202925031452),(1576,1058464123421859945),(1577,1085494518957662409),(1578,9445732883068228214939),(1579,72846340826363998915141768),(1580,108312969494662),(1581,3837359656632179695633),(1582,1026940575633997924),(1583,76171551048213166906933438),(1584,508960090515644448),(1585,134702322122836),(1586,1085495069048881318),(1587,70126110225834137407889544),(1588,138551351058529),(1589,77380144857966262831390865),(1590,8265105203313335500945),(1591,1008928926910218396),(1592,1098994319703179412),(1593,42540427933790804778689814218281549996),(1594,70730204196258027646017668),(1595,4722929486155689402400),(1596,4722929496600915697724),(1597,1085495069049110703),(1598,139104395632813),(1599,981902380337037398),(1600,1085494518689226953),(1601,130857119236286),(1602,972895731106521223),(1603,1139543212581175477),(1604,522468140417458244),(1605,1085496167956488364),(1606,139101174210713),(1607,126459138875433),(1608,972895730300952708),(1609,8634058124478226407589),(1610,126457260343401),(1611,4612235521360111607837),(1612,995365892903387168),(1613,1126021966526472382),(1614,4722929486155689238557),(1615,1085496166010273969),(1617,648571678293106761),(1618,594282856124500891624589729940),(1619,1130537659036631188),(1620,38689463587328064641073184),(1621,122060220809287),(1623,37783101295547713162223684),(1624,8560068465856640852101),(1625,8275540065096004141077500741042208),(1626,70125667467949770584162437),(1627,70126110225834137407783044),(1628,8560262142083443769477),(1629,70126110225837986101665990),(1630,9445858997602965242062),(1631,9445872508401847353550),(1632,1013431976379072665),(1633,123708548317337),(1634,1153058959735111855),(1635,1153058959734988959),(1636,9335097462319832539309),(1637,5192923328738667914020240177209492),(1638,562996688168656921),(1639,73752924623204365970473093),(1640,157909629654286698483545790378371950616637),(1641,7933050321730756821124),(1642,896273505820680260),(1643,1153059506269577376),(1644,4722803376019267125279),(1645,104465551450281),(1646,85770296369245),(1647,1031423832416788613),(1648,1085494518957547718),(1649,454914145603756037),(1650,1153056210285240527),(1651,1076488417469587590),(1652,9298190443029546107028),(1653,139104194666718),(1654,106114818891945),(1655,9445602264933595340953),(1656,1581234),(1657,139103925969056),(1658,7121199901310246518812),(1659,1085496168560468145),(1660,3837377677628094857224),(1661,69521536635570077950345353),(1662,77380144830940816776732848),(1663,131404995559591),(1664,139104194404542),(1665,1153050162366922924),(1666,7785431306752970793092),(1667,4722803382616873762847),(1668,4722875442960026304529),(1669,8227824370958781906973),(1670,123709488152729),(1671,9335065932722111774748),(1672,1581203),(1673,4612140928723895689241),(1674,38689795687281930933903377),(1675,454914145604149268),(1676,77380144799411771631280288),(1677,77380144799411771564171424),(1678,1153060606586691772),(1679,35667370430758769427931209),(1680,436895897662758932),(1681,50583374045204),(1682,9445732869321916678303),(1683,4722875442960160514065),(1684,77380144799411771899830473),(1685,563003286044246048),(1686,8560104498502420471974),(1687,130305551278212),(1688,1071978771534889150),(1689,38690238350575859155574801),(1690,1040449725517078681),(1691,1031427680908943508),(1692,1153058959735447774),(1693,1139540462862344349),(1694,9445818439363701498009),(1695,972888031773270164),(1696,4722803382615934238737),(1697,981888633220071579),(1698,1031430430090764457),(1699,1044962118485704840),(1700,1004371442890670112),(1701,35667370430758769629257801),(1702,76473782561666368001384636),(1703,139104395583647),(1704,77379554490087314904318097),(1705,118761685926095),(1707,761195758468890769),(1708,4612194978517769330720),(1709,4722803383716721205279),(1710,4612122919273994133535),(1711,8818075149170713051206),(1712,1139544861311647922),(1713,8560081976655523029127),(1714,1153054008711389344),(1715,8560329707622726180999),(1716,138003609223383),(1717,76472860125378542650794137),(1718,9445872508950931742893),(1719,8449478080004202143892),(1720,77380144848956864553558185),(1721,761196308224704647),(1722,9445746396616225120464),(1723,77380144857966262831538351),(1724,9003056070092773687460),(1725,9445818460806728720560),(1726,8560081978854747472005),(1727,73753035317191154398240964),(1728,12752216230),(1729,1013430877135978650),(1730,140751515803838),(1731,1139544861982818492),(1732,8781695141207319584934),(1733,122060489294039),(1734,38689795687281930933903401),(1735,138550612819998),(1736,1153060609002873020),(1737,138546787024926),(1738,1044928033289609351),(1739,8265105208261607628948),(1740,77380144848956864486310063),(1741,9445818463007429755087),(1742,67405584369311056089612424),(1743,1153027620231053373),(1744,9335137997463043424445),(1745,4612208489316181753924),(1746,14698610903),(1747,123709488251078),(1748,139103322169537),(1749,118757524570133),(1750,16980492481),(1751,72846340934460285912645768),(1752,262472306053458110236139733022),(1754,972888031169290375),(1755,1360019),(1756,122060489285830),(1757,11419275129165534473241578837830406115883382521860),(1759,972877036053012627),(1760,8818336396986193051784),(1761,4169401057655868620831),(1762,1126026915335356591),(1763,138554572284001),(1764,711654512695975969),(1765,8523413684433733386406),(1766,1080973868241920017),(1767,16443564201),(1768,77380144799411770892746909),(1769,12953370783),(1770,4722875446807511818279),(1771,127006546477225),(1772,139103322226847),(1773,77380587633871626845257901),(1774,633901773896676373163666931885),(1775,1044931881915850887),(1776,7896107245602079424593),(1777,8412679160296561352741),(1778,9298059812248247607377),(1779,32038674249289998237229062),(1780,38689795687281932074819632),(1781,1008926177124515936),(1782,77380587593335931865243849),(1783,262470492037476332790507159556),(1784,9335047910074916995096),(1785,1139516820744765464),(1786,153825244147689483557369369362417890902020),(1787,4722803383716251164701),(1788,122060287959187),(1789,485326600881513494463178973208),(1790,12080971928),(1791,8744747577974843482260),(1792,589330189420618157237992784041),(1793,67103352950413652806238343),(1794,1728702),(1795,67103352950438944727679108),(1796,4746561748331088942179590742327429),(1797,70730683874654888498970757),(1799,119687567288493311217205314),(1800,1126030764431622316),(1801,138551351058545),(1802,17614096571487847391846150224063021060),(1803,7969912284130894413977),(1804,414377899526103069),(1806,4612208489316181753876),(1808,963883583378350217),(1809,4612208491515607687241),(1810,8892402627248280846502),(1811,463926292795146247),(1812,2150187984958800258232302042628102),(1815,134705074331846),(1818,108308070047764),(1819,4722929496601989472347),(1820,15772164137),(1821,71939757281747201695604808),(1823,20771479616327491572077834781940203566),(1825,112163609419925),(1826,604186074354943536044875022504),(1827,129208187412649),(1829,129208186904678),(1830,720662262310830213),(1832,1843368),(1835,65289336770480575704268934),(1838,7342313103625336520777),(1839,122060287959206),(1842,995359295028215876),(1843,15089828501747556081668),(1847,1482918),(1848,12752167078),(1850,4722929496601989439573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080702,get4 s2080702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d410982b9014d 0x25843068438814f 0x3e4053860b1c8e 0x25a43bc86c08427) (w 0x1bc6ef823c84fb 0x365c3e080a70c16 0x22ec003858f034a 0x84c47687c11c72)) (q (w 0x272430c827c847b 0x182c03786510ca6 0x23b471c88bb014e 0x29c446a42b98426) (w 0xae400384cb10d6 0x2582003c943047a 0x194c30b86291c76 0x8f6053860b0caa))) (q (q (w 0x19443298c5104f9 0x1be053860b00de 0x1bc49286151c95 0x23b4003823d1176) (w 0x24d4053860b0426 0x11d423686ae800f 0x29e0228a3a80df 0x132c388897d09d6)) (q (w 0x15f46ec42138006 0x9f63b98bd6847b 0x399c3ca83d909e1 0x113432e86b08573) (w 0x10ae1ec842a8697 0x10e637d853318f1 0x2b6c23585310fc5 0x1c444d484eb0896)))) (q (q (q (w 0x216221fc76f0996 0x2d1c42b4473866a 0x23bc3ae8c028a63 0x1c744d18a010e8a) (w 0x2fac44645b58e16 0x153c5fc45d391e2 0x1d7c35546478a92 0x30bc3af89668ca3)) (q (w 0x26416e4653982e 0x175c06a80dd038a 0xe5c1ce88db09c6 0xe7617e87468133) (w 0x195643a82c300c9 0x21d232bc6ab12cd 0x6b444047a7984a 0x1c6c36e47c1832a))) (q (q (w 0x6b41b08b488e37 0x1f4643289490666 0x1ac4143824305fd 0x26cc43948258ebe) (w 0x236411e88cc90b3 0x5c455486b90e6 0x226e081886a9113 0x222245dc7930581)) (q (w 0x267a444c011002a 0x23b638488d58676 0x242e0c5876f0b3d 0x2c4a492cb991101) (w 0x24d600388f11356 0x106a4a1c0071625 0x253e28686310972 0x2e824accb9910f5))))) (q (q (q (q (w 0x37cc4264961867a 0xccc5d049699066 0x3cc508496d81e6 0x235c3b981449363) (w 0x272646688d9119e 0x14c438680f31705 0x27f600388c111ce 0x2b761d783c91bdd)) (q (w 0x2d2619a87810725 0x2d24446877b13e9 0x1c343f44ba18366 0x1f440798333176b) (w 0x21523e8c3770a62 0x1c3e888cd15ea 0x1db41498be28fa3 0x23c44d8885695eb))) (q (q (w 0xf4c0f889e297c7 0x2f9e5cc888a83e3 0x23c423985b510ad 0x2fae5f188c08b6b) (w 0x21ba4b6c1a512d9 0x1b4a601c96d134a 0x30161bb85310586 0x233c476c8ed10a9)) (q (w 0x2d1c4724c1391b2 0x20d263cc8cd18a3 0x300c4b44be397c6 0x323442a4c0397c6) (w 0x300c6fe88c111b2 0x14bc29c8c8d8a76 0x22c07c8c79073a 0x31f45894ca18b96)))) (q (q (q (w 0x2c4e00388f111de 0xd8467886e5170d 0x348a656c8d911ae 0x1c5b84ca19942) (w 0x3556103860496e3 0x300c4b4870d1809 0x14e4297839d17c6 0x22c07c8c790a76)) (q (w 0x1c4c182ea9807 0x300c60988c0980b 0x31e429785390a76 0x3284601c08b01f2) (w 0x15046f74c139a46 0x1b722a0c0e30a6a 0x106a650c64f0c9a 0x36ce28684b90c6e))) (q (q (w 0x2b04071816f0f15 0x23026dec0c50006 0x1a3c5c44be397c6 0x1c244cf4dd98c56) (w 0x275e0d389d69bdf 0x2852521c0071485 0x14cc3f14df3800e 0x15444324e0d8a7e)) (q (w 0x154442e4e1b9292 0x18dc2f24e1f923a 0x343c4724e2b8cd6 0x219461888e69a1f) (w 0x38b600389491086 0x235c546894f11a1 0x31e24a7c3a7119a 0xbd407c8c798116)))))) (q (q (q (q (q (w 0x21345be8dee9c63 0x15444274def800e 0x5544b34e33911a 0x239c0a288ee9c73) (w 0x55446b414591e2 0x300a71dc8cf11b2 0x6141094c0385ea 0x1bec26f8adb003e)) (q (w 0x38f61ce82138996 0x29a298c53110a9 0x25f426f84eb003e 0xc26587110df6) (w 0x23bc5a28d90814f 0x313446088f111ce 0x1c245c34d91800e 0x1c46788d706c2))) (q (q (w 0x2d1c46c4e41987e 0x36466c88e411c8f 0x25f427580451b79 0x36426dec4cb0e22) (w 0x29c6de87610ed6 0x304c06a8c031c7a 0x300e718839d05ea 0xb726c8c1790f15)) (q (w 0x14bc6464e3d9602 0x2c4e58988c0991b 0x2d1c656c0071959 0x36f40534b139626) (w 0x3234589876b1b7b 0x300c2e58e31073a 0x2c4e07c82f51826 0x2c4c29c87611b79)))) (q (q (q (w 0xe7471882f51826 0x19e450a8bd69627 0x1c384871d0e7a 0x1dcc3b88950942b) (w 0x304e3b88c249807 0x3532646c95b1106 0xa0434e8aa114be 0x59c3ad81310912)) (q (w 0x21b41b9819102c6 0x28543b8884b1116 0x1c38e8c8d0e12 0xbc402782089a9b) (w 0x1d6437586970d1e 0x297c279404f8eae 0x33ac2dd86970d6a 0x256c4328e1b034e))) (q (q (w 0x1c60189491086 0xea41e78adc9c37 0x291418089e49c63 0x2d4c715825516f6) (w 0x21ea4f2c0070e3a 0x4240de4e2b984a 0xea4718843109e2 0x3462720c0db0996)) (q (w 0x15ac7204d198a1a 0x13c0b34e498ada 0x15444eb404f86e6 0x275e61288808aa3) (w 0x1544725c19b109d 0x154671589d71a32 0x275e3b88c271109 0x25444778c3110d9))))) (q (q (q (q (w 0x386a613c0071096 0x11443584a15942a 0x392452984491c37 0x1be2b580e700de) (w 0x125624a8e1b0861 0x239c70dc36117fd 0x393e08484f09c57 0x21344a98c3110dd)) (q (w 0x2392729c00711e2 0x21d272ac7750ee6 0x396638e8775158e 0x1d5272dce1b0f4d) (w 0x287468c4e618d1e 0x20d442b88e511be 0x171c3478e249cc7 0x39a61b087569c4b))) (q (q (w 0x11c42b6810b09e1 0x6f400584310f56 0x36c07380030996 0x42e3bc8e688017) (w 0x144e42085131095 0x254c4728c491199 0x2f8c3ba8e5a8f57 0xe742b3853b1b26)) (q (w 0x3e417a8b130abe 0x23944d288cc9893 0xbd42978c4912a6 0x1bec27080f90116) (w 0x1df446b4c498996 0x393c2b74e5b919a 0x1ef452987ed079e 0x300c50a40018002)))) (q (q (q (w 0x25743868b828adf 0x22223f6c00711b2 0x235c2a3854d0012 0x1c46687731392) (w 0x285638e8e689113 0x1b9c2f04b839182 0x150606c85409c9f 0x254c4668c3f11c9)) (q (w 0x35417a808b01f2 0x2e6443a4e6b9892 0x2e0a739cc3f1cdb 0x39cc5c1c8c10eea) (w 0x39ac2b38d9301f2 0x2c4c2af8c4901aa 0x18ac2f04c4985ea 0x6cc57d838c9cd7))) (q (q (w 0x19e40f24e73800e 0x39ae2e38e6a9cef 0x23444cb88d70e12 0x1c4c14e79919e) (w 0x8fe003823e9307 0xd624c4c0071311 0x1c4fd4359800e 0x216e003885a93f7)) (q (w 0x297a341c0070d05 0x1c5554a5f800e 0x292e0038a4a9557 0x2c0a554c0071551) (w 0x1c47a4b03800e 0x2c860038b2091eb 0x1fba5afc00716bd 0x1c59947ef800e))))))) (q (q (q (q (q (q (w 0x2df60038b7c9667 0x2e72527c007149d 0x1c5a24b9d800e 0x2b960038ae4968b) (w 0x425dfc007177d 0x1c5734011800e 0x280e0038a0295cf 0x525ecc00717b1)) (q (w 0x1c00b4015800e 0x321e0038c86802f 0x322a5bac00716e9 0x1c57d4c8b800e) (w 0x2e1e0038b8695f7 0x2eda64fc007193d 0x1c6104bb7800e 0x33de0038cf69843))) (q (q (w 0x2c8a679c00719e5 0x1c63a4b23800e 0x340e0038d0298eb 0x2a024bac00712e9) (w 0x1c6184a81800e 0x2a4e0038a929863 0x103a202c0070809 0x1c0a5440f800e)) (q (w 0x324e0038c928297 0x3842587c007161d 0x1c7004e11800e 0x38260038e089c03) (w 0x368254cc0071531 0x1c5344da1800e 0x1e0038e0a94d3 0x3122705cd1911ad)))) (q (q (q (w 0x305a73dc20b0e52 0x317a73ec96b0ec2 0x2f9a73fc8e91be6 0x1de446b4e81976e) (w 0xd841c68e811d07 0x1f2419182411cfe 0x28ec27883dd0fb2 0x159c2c7855f0006)) (q (w 0x2c21eec30f0aca 0x91c02c820f007e 0x1eb4191818f0486 0x3a43d187a10f96) (w 0x50441283dd000a 0x1cd438a871902d2 0x114422988490b3e 0xe7426584490752))) (q (q (w 0x82c589856705ea 0x1bec3b0801f09ba 0x27c058403f8e22 0xc8c11582430496) (w 0x27e12481ce80b3 0x2c614a82430cc9 0x7dc1158dd50cc9 0x1cd404f80b1041e)) (q (w 0x1c642cf818f00b2 0x13c436e83fd0802 0x1e5406280d9018e 0x294c2b382f50996) (w 0x1eec3da879d003e 0x6fc21887af0f9a 0xfc3e287f71c1e 0x1c4462487611cfa))))) (q (q (q (q (w 0x158437d8e7b09ba 0xe740018b130aca 0x6bc09240598416 0x27e41988c11026) (w 0x27c058cb471cd9 0xf3c02f84090932 0x294c1fd850f00b2 0x7c6248e7d007e)) (q (w 0xbd437d84e709ba 0x35473d839d0006 0x15842b285670b1e 0x368a01fc20b1626) (w 0xfc62480598df6 0x301201fc20b0996 0x2394161870d156a 0x27e0458949119a))) (q (q (w 0x6fe00180c50f15 0x27a0e7c9fd1069 0xfe01f80d505ea 0x1d641c6869d1601) (w 0x2aa204fc77b06ce 0x6cc739839104ea 0x1c3452e41f78ef6 0x32844ab8733057e)) (q (w 0x8ae324864f11a6 0x1cac39783210cc9 0x1fd461a8a9b0daa 0x1e545ab83cd00be) (w 0x17e2188a530f22 0x11442cf81410e69 0xc06c805f0892 0x2c4c2b08565073a)))) (q (q (q (w 0x16400f85390416 0x1c4437d87610996 0x2d5c06280e880bf 0xc2188a530f4a) (w 0x3a047364249803e 0x235c3bc804e8497 0x5a412588731182 0x1124228859f104a)) (q (w 0x164115805f0492 0x132c62485390ec2 0xbd41ce87110df6 0x159c01f80d50abe) (w 0x82c58985610aca 0xfc17a8c78807f 0x21040d0882c807f 0x30bc4a8404f9342))) (q (q (w 0x6940d9886280bf 0x7de0fb87588457 0x1e0c5af424b95f6 0x132c57681ce852b) (w 0x82c17a803f073a 0x348a0e7ce7b11e2 0x249446643dd8a72 0x2d4436988628803)) (q (w 0x2524466870d0586 0x82c17a839d1082 0x114e01f83dd039e 0x1dec16188931a05) (w 0x137671687d11056 0x13744198c3110a9 0xbd41ce845316a2 0x73c1058b130abe)))))) (q (q (q (q (q (w 0x2a0201fc03f07ba 0x4445541cf8ef6 0x82c01f8c4888a7 0x13765cc884e807f) (w 0x2192369cbb51291 0x3e401f473399d2 0xa1424f403f8416 0x6646364287850e)) (q (w 0x20cc46088731026 0x83c05781c505ba 0xde01e8037015f 0x13c401d8041015d) (w 0x167c0f78287006e 0xc840a0814313c6 0x35400184e7061e 0x31b440940378b1e))) (q (q (w 0x167c0b480b11066 0xf41368285050e 0x10c43e783530b1e 0xc3e287ff0d16) (w 0x2aa41c4403d83de 0x235a020ce6d06c2 0x5a402088c10216 0x83c14182870b3e)) (q (w 0x7bc01e84f10076 0x198c32d89e304c6 0x1cbc39a87150ba2 0x35400184e7006e) (w 0x383c3c681f3062e 0xc2b385650ac2 0x1cd201bc7110abe 0xf632d8bcb130a)))) (q (q (q (w 0x22c46688e500be 0xe7417a80370083 0x3541058b130abe 0xb5453980e301b2) (w 0x1bec26584df007e 0x233402f88e4806f 0x2a3450b8e0a80bf 0x394402f40af9066)) (q (w 0xbd401b87610ebe 0xde1058b130abe 0x2f9a058c24d0645 0xd84085c7590ef2) (w 0x30e20a1c55f1cda 0x1a140a188c106c2 0x198c32d81f116e6 0x1b7438c80b10e6a))) (q (q (w 0x31c2788e290b86 0x1f340748005018a 0xecc70784310f42 0x1d8402c83b5075a) (w 0x132c2b385650ac2 0xc17a87110df6 0x82c589855f073a 0x102002c037007e)) (q (w 0x82c589855f05ea 0xfc37d800501aa 0x398c5a380ae8083 0x309c02f82d509be) (w 0x14020875d0ebe 0xe7437d84cb006e 0x82c589855f05ea 0x132c270803f0b96))))) (q (q (q (q (w 0x25b443140058df6 0xde42088cd11ca 0x2ba020c2310f8d 0xe32057c8c10f06) (w 0x394401b40b18666 0x1429785390a86 0x82c1ce82f50b96 0x7146144005807e)) (q (w 0xde079833305ba 0xdc43485430ca5 0x1442388d311d6 0x157c17a839d0df6) (w 0x1601f820b1626 0x2aac01bc1391c21 0xb8c16e86df067a 0x233443182c301e6))) (q (q (w 0x1ddc28941439082 0x3e400241ef9096 0x30fc46640058416 0x285473641f192a6) (w 0x157c2b38d931706 0x2e0c3ba8e6c83e7 0xbd42b381f31b26 0x141058b130abe)) (q (w 0xcd416d81e683e7 0x254c3d588cd03e2 0xbd404581f311ca 0x1401f85cb0416) (w 0x223404f8964800b 0x2e0c46c403f92a6 0x79e2a084e2813f 0x1d142328dff0cfd)))) (q (q (q (w 0x82c07c800483e3 0x384409c8a4e800b 0x1c740f9cab505c2 0x1d5a107c70b0586) (w 0x1c744d582319be6 0x2104426824d8ee6 0x5c401426d9066 0x7c60f88150850b)) (q (w 0x4400b80151011 0x1260028048850f 0x10c216dcb471069 0x306c06b83b30572) (w 0x132c67184e109be 0x258a191c7110df6 0x237a1a9c8e9185e 0x167c24587790836))) (q (q (w 0x1b9c3a944658eba 0x18cc347860108ca 0x144e1618dd688cb 0x11961a9846511de) (w 0x248441180870839 0x194e31a841a8ba3 0x2a941618b3b11bd 0x122c24e85d10ca6)) (q (w 0x44c232876b0b3e 0x1cd412381cc8227 0x44a232c65b1822 0x10c473384f1078e) (w 0x137c19183a70766 0x26467184e105aa 0x1438886fb0996 0xb6c2b085650abe)))))))) (q (q (q (q (q (q (q (w 0x139c2c785110092 0x174634b8aa88227 0xb0c5978aa90719 0x1004027877b06ce) (w 0x194e1678835105a 0x36c423884751339 0x132c26f8c1b0766 0x1952331c7110df6)) (q (w 0x1f0405846559596 0xd4c32a877b06c2 0x194202fc2cf00be 0x174c298805f0cb6) (w 0x17e06e82cf000a 0x17a01fc99b007d 0xecc6d8846d08ea 0x198c04c84e109be))) (q (q (w 0x17e2af86fb0996 0x22ec3dc822d03e9 0x26742f883d90f26 0x389c45d40998b86) (w 0x264346822d04d2 0x138406382b91002 0x1bec26586dd19c6 0x2c62e180050e22)) (q (w 0x2662e180990db9 0x254a058c2cf0161 0x1d643ae877b15ae 0x384c56b41f586c2) (w 0x26434281f511e2 0x1b7467184e1018e 0x1438886fb0996 0xa6458040998b86)))) (q (q (q (w 0x26405840c7871a 0x144c32a4099859e 0x1d7c56b40b186a6 0x7d401f88f083eb) (w 0x10bc28e80990162 0x1437d805f085a 0x44c02486530abe 0x17e1928404807f)) (q (w 0xd9c3bd8391071a 0x20d44168841009e 0x1dec3bc89508133 0xcc436f8a948163) (w 0xb0c6818e6903a2 0x3641ec878c8227 0x13843f184f101c6 0x1c4437d84cb14e6))) (q (q (w 0xc963bd8112845b 0x10b641a88410092 0x10be19981ad13a5 0xc9428983231295) (w 0xb72191c049085a 0x138406a80dd155a 0x1ddc681823303a2 0xb0c37d84cb11de)) (q (w 0x2ea412387b288eb 0x37c5398bcb0e6a 0x11d4709865b1a46 0xc8c46d88f111ca) (w 0x157c00286fb085a 0x15b42b382cf0092 0x1cd201fc03f0ad6 0x304432d824785ae))))) (q (q (q (q (w 0x2a043bc884b0647 0x1d841ee80e51056 0x1bec426882d1066 0x6543bc8a30885b) (w 0x384543887311ae 0xf7417b88d888eb 0x383c3d884648a27 0x23643b580590766)) (q (w 0x38406f84751186 0x132c1b0842d0a26 0x1242af80050df6 0x384289442d807e) (w 0xfc21688c1106a 0xe443928404885b 0x2104027877b1cd2 0x21cc0e788cc88eb))) (q (q (w 0x11d427080e1150e 0x12437d84cb06c2 0x1a542a4890688eb 0x210442581ef1ba2) (w 0xfc2af847483df 0x2a1441a442d885a 0x2dca289c6fb1182 0x375c59d884503da)) (q (w 0x39a43ac86eb0d0a 0x124420877b06c2 0x174e26587110a26 0xe441c682991605) (w 0x6b4328c3610ef6 0x38454388cd0ca7 0x159c2e984e10cab 0x12401f8513085a)))) (q (q (q (w 0xfe2af86fb0996 0x8b426e81a5176d 0x1a141a9899d09d2 0x11945f3810b0d1e) (w 0xed41d98e0f0f62 0xd846c9876100b2 0x157c38886fb0996 0x14167810d0006)) (q (w 0x42e2b08565007e 0x22cc57d877b03ed 0x10b65db895086a7 0x2edc445836703ed) (w 0x43402780b1085a 0xf63af803c83ef 0x2e841b3877b018d 0x7dc01e888d12a6))) (q (q (w 0x31e086804f06a6 0xd9c4fa805f19dd 0x2b4c063405f9116 0x1437d84cb0216) (w 0x22f2063c03f0abe 0x214c54087790646 0x21c4452876101ca 0x42e00286fb117e)) (q (w 0x249c0fbc0890241 0x16444583ad0332 0x3542658c4d0ef2 0x394540886c8647) (w 0x2da2216c8d71116 0x39442785d3834a 0xac44fa88730cc7 0xc8e2af8323085a)))))) (q (q (q (q (q (w 0x196c608824708c9 0x24a40cc81f688cb 0x383c3d88465111a 0xb5426f83b50766) (w 0x132c08583230ed6 0xc2af80050df6 0x354063803f021a 0x2a04429410b9a46)) (q (w 0x22cc452877b01ca 0xb5443d432390e2 0xac44fa888115b2 0x43402780b1085a) (w 0x11b4603446581aa 0x1d7c32d8e371b62 0x254c56c89288d17 0xb5426f83b30d16))) (q (q (w 0x119408680030df6 0x157c00284cb0646 0x434085804f018e 0x235a027c0d5007e) (w 0x1382063c8731a7a 0x13e37d84cb009e 0x39442b81910241 0x3540448e6d1182)) (q (w 0x132c02c83dd14ea 0x14453803f0b96 0x237a085c87511e2 0xc8e2658ad905aa) (w 0x3540cd8005114e 0x42c270887511ca 0xfc37d84cb009e 0x6cc5698352809f)))) (q (q (q (w 0x1437d84cb1166 0x1a0c2e8838a8217 0x22431e8a2f1306 0x44c08543538562) (w 0x1bec06a803d0162 0x1dec0d9824a8217 0x35408589530227 0xe4c19889828217)) (q (w 0x260c1c6424b8722 0xa641518aa908cb 0x42c691424b8496 0x2dfc61888528217) (w 0x132c45f88b3114a 0x2dfc11545d1800a 0x1a0e2b384cb142e 0x2c44a882b11641))) (q (q (w 0x196c1238bca8d17 0x394431868b0ebe 0x132c46684e10df6 0xb5449342478df6) (w 0x132c05784de8d17 0xb5442e40af8df6 0x132c58780af01ca 0xd94158877b0b96)) (q (w 0x132c34582b10722 0x2a32057c2470ef6 0x2f2c531873505ae 0x2b64057875f0cb6) (w 0x4342e586fb01aa 0x132c34184e1048e 0x2be2b3855f0df6 0x35456c82d51251))))) (q (q (q (q (w 0x254c0d984e112a6 0x174437d84cb015e 0x13c2b3855f0216 0x18f46d740af807e) (w 0x26fc1d3810b8112 0x239416a84df11be 0x17462868d3e848f 0x132c01e824711dd)) (q (w 0x1447888a70df6 0x91e37d84cb15a6 0x39442b8a1d0645 0x239400288a701aa) (w 0x2bc12388c109c2 0x132c01f804f0ace 0xccc436403f8df6 0x256c4258d3701ba))) (q (q (w 0x2f3c6fa404f81aa 0xbfa057c3970b3e 0x1aac12182670282 0x294c46e834b0e6a) (w 0x10220a0c01f072e 0xe5c06b81111c62 0xb8c6fd87348223 0x34dc0ec870d061e)) (q (w 0x50408882479086 0x12416780af0b2a 0xe9c06a85610aca 0x1d842658059003e) (w 0x1c342ae42ff8df6 0x2192191c1d90c72 0x220c06e824b032a 0x13c3bc83231086)))) (q (q (q (w 0x132c02c83a705fe 0xbfe06a85670092 0x213469b80dd1879 0x35417f833392ba) (w 0x1bec26584e10092 0x68442742ff807e 0x218a2aec7c110c6 0x92a341c9491ade)) (q (w 0x1574341868b8ef6 0x26606a809901ba 0x35442080dd0d05 0x99c38c80408abb) (w 0x212439a86ab0486 0x294c46e84490696 0x37406b84f11c62 0xe9c00f82470206))) (q (q (w 0x132c3af84df1836 0xb3c02487110df6 0xcc4645404181aa 0x1a0e42182479a6e) (w 0x1a0c06e824710c9 0x1dec020804f085e 0x157c04c856d0ad6 0xccc024855d01aa)) (q (w 0xbfc024803f01aa 0x10637d84cb09c2 0x1d641c786971605 0x13e1b387790562) (w 0xa8c2028a7f1671 0x6541b38c0f0532 0x1c642288e3e8133 0x2c0c397873504c6))))))) (q (q (q (q (q (q (w 0x26402442ff861e 0x212c17f80e51056 0x164072882b009e 0x2134419882d0ec2) (w 0x12437d84cb0006 0x165408881408133 0x16402788d7015e 0x38446c88730ec2)) (q (w 0x158404c8a8701be 0x1bec26585670aca 0x260a027c0490abe 0x18e43ac86c10cde) (w 0x1dec42581ef0562 0xe4a04cc841035a 0x1bc17f81118506 0x137c23a856d0ad6))) (q (q (w 0x20ac0d680990ebe 0x2104419877b01ca 0x139c001884d1086 0x13c024855f0df6) (w 0xfc02084cb0e22 0x26600a845280df 0xa8c4c141ef802e 0x1ba17fc38d0726)) (q (w 0x12401f804f0caa 0x19bc2f140418082 0x1382027c63903aa 0x10637d84cb0082) (w 0x38c40c7805b0811 0x125452987af037a 0x39400f80030696 0x143a3405b81b6)))) (q (q (q (w 0x1dec1c38d9680df 0xcc437589830eae 0x7643868d3705c6 0xcce2af84e712b6) (w 0x220c02c83a70645 0xd2e2658567111a 0x2edc0d982471291 0xe1e0b48d96848f)) (q (w 0x1dac26f801f015e 0x139c2c785650ac2 0xe3e06a86fb0996 0xc3c26f83a711f1) (w 0x1c3469b875f16b2 0xe3c4a4895303b2 0x35408986fb0996 0x27d41a541138abe))) (q (q (w 0xccc3bc82b1048e 0x44e06a855f0226 0xe24202812f02c5 0x492123c367034a) (w 0xe3e1fd83338a1e 0xc3c39a845114a6 0x371c02c888b048e 0x163c2b385650ac2)) (q (w 0x157c37d84cb09ce 0x6944b7810d0006 0x249c72484de885f 0x2c44a8842d15b2) (w 0x39c43681a5085e 0x1bec26588d701ca 0x434001855f0e22 0x198c063442d81aa))))) (q (q (q (q (w 0x8aa063c9f50ace 0x2da4217ca1701ca 0x10b43bc82b1018e 0xfc020806f0226) (w 0x23641c78140818f 0x16a0a0c16901aa 0x91c1c4886f0506 0x5a43b5810d06ce)) (q (w 0xa0c607438f81ca 0x4341c7888d00b6 0x137c00f80af02d2 0xe3e37d84cb0ed6) (w 0x278c3d7828d031d 0x90c38c84510862 0xc02d872f0e6a 0x1dac26f801f015e))) (q (q (w 0x16e07286fb0996 0x21bc19b836714d1 0xe3c187805b111a 0x16540a080e5021a) (w 0x1dac26f801f015e 0x163c2b385650ac2 0x157c37d84cb09ce 0xfc020806f0226)) (q (w 0x1c54734405b818e 0x1dec17f830f0e5e 0x1bec46c88cd0ebe 0x91c43140af8abe) (w 0x50617f877b1102 0x143c4e081cf13b1 0x48402b80890812 0x36c4238846d024a)))) (q (q (q (w 0x1cbc39a851d08a2 0xc273875f09be 0x157c0a0830f021a 0x21ba0a0c4cb0df6) (w 0x5044a9888d039e 0xb4c39a41418abe 0x1d7c26f8e4111ba 0x39c38886fb0996)) (q (w 0x137a0c7c56b0ada 0x254c56c89291c82 0x5042b6856b031e 0xc38886fb0996) (w 0x10bc05780e5021a 0xfc08980c700b6 0x106020806f01aa 0x18e40ea866f0bc9))) (q (q (w 0x2d6418788f880b7 0x1060208d22815f 0x2be38680af05b9 0x229c063c0d500d1) (w 0x239c2658513000a 0x237a089c03f0082 0x44c2704141935e 0x2ba089c6fb0996)) (q (w 0xdcc53440af83b2 0x1d5a0c7c875114e 0x73e1b989b30dd6 0xe9c0c7805b0f0a) (w 0x163c2b3805910ea 0x14453855f0996 0xd1a02cc8e711e2 0x4b40b181490602)))))) (q (q (q (q (q (w 0x20c03887fd012e 0x6446e8812100fa 0x394724885710ea 0xc8c2e888c111be) (w 0x35446d855f0e22 0xe9c02d88e50eee 0x229c37d84cb09be 0x16447788e7000a)) (q (w 0x25e020803f0226 0x8a20c7cdf316f5 0x59a121c3c100fa 0xdcc4d98d570bd6) (w 0xc8e43a82479ae6 0x157c56c88df1c92 0x215c50e88e511b6 0xe9c05788c101ca))) (q (q (w 0x384c38884cb09be 0x23c447380d5012e 0x16437d8005114e 0x1384089803f0082) (w 0x386c01fc6fb0996 0xb1420240418abe 0xcd416e82e113f6 0xca420240598e16)) (q (w 0x25e0cc89f505fe 0x27a2057c77510e6 0xcd402f81139842 0x10141c8405f8eea) (w 0xce419483479306 0x10b63ba838f85fe 0x44e19a87750225 0x28bc35185fb043d)))) (q (q (q (w 0x1d4c11982a303a2 0x155c21e81130cfe 0xbfc23181b30236 0x269402c8c1d01e6) (w 0x1dd438e870b066a 0x114e0d9842c885f 0x10b423ac199139d 0x10144c1838a892b)) (q (w 0xcd42178d450e06 0x1c84639442f8eea 0x17142028a031a8a 0xcd45a489d30532) (w 0x284442b455d8e16 0x144c41a80d501ba 0xfc0208d230996 0x1d746848c4c8b2b))) (q (q (w 0x31f46638b9c8b8b 0x1dac68445eb8e3a 0x20542e285eb11de 0x365c3948169032e) (w 0x91a2e2c58f09ce 0x39442b85eb8322 0x229c06a85c51182 0x1bec26584e1000a)) (q (w 0xfc2af856710ea 0x1fa22e2c5950082 0x3542fdc70b168a 0x33ac35a8cca8cab) (w 0x1c743a084f30e12 0xd0c11846638b76 0x215c6878a1d0cc6 0x35432a88c101ca))))) (q (q (q (q (w 0x8c6472871d0abe 0x11ec35a84270d45 0x138232ac5bb09e6 0x165437d84cb0462) (w 0x1042e2803f1caa 0x210c2158844807f 0x2a34020c0e1037a 0x317c3ad86b90bba)) (q (w 0x14441bb8785074e 0x384439423189ce 0x35c15c4595905a 0x1c44265883311a2) (w 0x12f431e842481af 0xb54405883b010e 0x242c2cf8843031a 0x1bec3b784df074e))) (q (q (w 0x17760e889428b8b 0x10406b466385ba 0x16c11886e71786 0x122c224843114d2) (w 0xddc3c2801f074e 0x171402d8a688083 0x157c2ca83730082 0x306c2b085650ace)) (q (w 0x1bec26584df074e 0x1241bb87851a46 0x1062c784e70a22 0x25e41b982fb1059) (w 0x21da020c5670082 0x170c2788231986a 0x2efc20f8885078e 0xb544ac80890c7a)))) (q (q (q (w 0x1edc5cc88710696 0x1424584491c1e 0x306c69180d50ace 0x132c38884df074e) (w 0xddc2c787850df6 0x31b4408434b8082 0x167c0b4818d1b2e 0x35400284e70696)) (q (w 0x1042c7876f1a46 0x30e4468434b807e 0x26b45d981ed0402 0x21cc12383730322) (w 0x1716179851191b2 0x1d1c06a85670abe 0xd2c002876f1a46 0x2ad2020c03f0082))) (q (q (w 0x20b46818373146e 0x159c2af82fb0586 0x10401f8d2301aa 0x340c0e88a2c8697) (w 0x256444580890c7a 0x364c44182d5007a 0xd2c1618b9900d2 0x157c26582cf00de)) (q (w 0x1bec69180d50ace 0xc64397434b8082 0x1bec17d80d7109a 0x242c42640d78ede) (w 0x35c21884491092 0x1bac38a82e90402 0x306c2ca83730eae 0x1bec26584df003e))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c2e2876f1a46 0x159c2af80050696 0x348c06a85610aca 0x106020803f0ede) (w 0x35e206bc2fb1099 0x5414243198c5e 0x9744d742858022 0x340c0e882a705ba)) (q (w 0x20ec425863d0eee 0x210442182d5007a 0xd2e03482c30df6 0xd2c2e2c2fb007d) (w 0x354020855f0092 0x2b92341c4cb1a46 0x252c116814303a2 0x24744a88089177e))) (q (q (w 0xb0c16786fb1836 0x1a3626582d5021a 0x35cc3f889771a05 0x3a442e80c3034e) (w 0x43416182cf01aa 0x241469c89208d57 0x1ddc355813d045a 0x1e9434685d1124e)) (q (w 0x157c23884e90862 0x7c60d804106ee 0xb54341806f09be 0x348c06a803d0996) (w 0x2482116c6fb007e 0x21444a584718ba2 0x8b421382ed03da 0x1a0c03782c30082)))) (q (q (q (w 0x348c06a84cb05aa 0xba44bb8df2845b 0x25546b982010fce 0x3643998249034e) (w 0x1f8c000878d0186 0x25245cc88830ada 0xddc0378069045a 0x7c60d80d50082)) (q (w 0x1bec265871109be 0xb0c167803f1a46 0x2b62061c683021a 0x247c432822d834e) (w 0x1b4c170870d116a 0x114439a830f0636 0x1a0c06183b30752 0x348c06a8041000a))) (q (q (w 0x132c01f876309be 0xd2a061c2c30df6 0x354265804905f6 0x2f1c441434b9a46) (w 0x69c56c8b9912b2 0xd2c03784dd0802 0xc3c18d82e10e1a 0x30c2b5851d0e5e)) (q (w 0x1042af82cf0586 0xfc3b18d2301aa 0xbcc41940c38df6 0x30c01f834b85f6) (w 0x147617d883289d3 0x2334341c5d11519 0x1a363a382f30b96 0x92427881c111a1))))) (q (q (q (q (w 0x43c680d9018a 0x7c38884cb0fc6 0x69c5d941c1919e 0x1144463873515b2) (w 0x15b42b581c10752 0x306c2af88cd0a22 0x137c061868d021a 0x348c06a86fb0996)) (q (w 0x1401f80410ec6 0xfc17984e900de 0x2e7c48085d080df 0x2e4a061c005117e) (w 0x137a124c50d0112 0x172c2e2884d0186 0x1bc4a986fb0996 0x2b4c03440c38082))) (q (q (w 0x1bec26580c312ba 0x30e002806f117e 0x2b644468e491251 0x213443781a7048e) (w 0x137c06a80e101ca 0x254c06188d909c2 0x10403788bf122a 0x1438886fb0996)) (q (w 0x19ac2f240418abe 0x19dc483406f8c72 0x348c06a81f28187 0xf3c27841f38e3a) (w 0x42e286810a89d3 0x3492288c5c30bad 0x1c7401b45c586ea 0x157c0f94037949e)))) (q (q (q (w 0x17ea0f9c2c30e16 0x240410745d78ee6 0x7ce0f98040841f 0x235a346c77113c9) (w 0x20ca355c84b01c2 0x1ae6543882b01ca 0x1d1404880930cfd 0xdd46e246d382a2)) (q (w 0x2b3c1f183a086eb 0x2a8425280a5083e 0x2a82096c12d0262 0x52c4ea854b014a) (w 0x209c044863b025a 0xcbc11f412d924e 0x1dc45a9805b0b8a 0x218a096c71d025a))) (q (q (w 0x202a0a5ca1f1c96 0x5a40c9859f093a 0x8fc04a890687c7 0x5440a6812f0262) (w 0xdd434d8a5f1be2 0xa040b340958e3a 0x1d6c35583e3012a 0x165461283730ee2)) (q (w 0x159c38e855f0d72 0x235a04acd2301aa 0x222a098c8731826 0x644627414d93ae) (w 0x12641db43e3984a 0x5340d1842b101e 0x2c3ea83e3109e 0x5a42cf84491c1e)))))) (q (q (q (q (q (w 0xc2b085670abe 0x132c38884df003e 0xede69180e50df6 0x309409687711179) (w 0x222c346887a825b 0x30940968c4e87c7 0x32342cf818d07c6 0x111c1d984490752)) (q (w 0x91c45e412d874e 0x10a1f1cc250ee2 0xf6452284f10d0a 0xf8c445814d0ee2) (w 0x3941db812d0016 0x159c2af80050262 0x137c69180d50ac2 0x25437d84cb0e22))) (q (q (w 0x204a021c76f05f6 0x65c0b4812d9a12 0xbcc4528873048e 0x348c06a80950086) (w 0x142b3876f05f6 0x297c27940438abe 0x132c54684de812b 0x26ba098c5cb0df6)) (q (w 0xa9c098814d8c7a 0x222446b8df30ce6 0x1ca400288a5119a 0x174442e41319806) (w 0x89a1dbc1a710a6 0xa9c4a589490cce 0x1a3c044868d0c7a 0x22cc4a8891d1be6)))) (q (q (q (w 0x1c440a58e49076e 0x1a145eb810d0006 0x3542af8c03148a 0x37aa1dbc3a701ca) (w 0x19cc50484f30a96 0x218c6f9869514be 0xf8e1b88c0312a2 0x38cc2a882d51a99)) (q (w 0x300c08687291116 0x22f456c89268857 0x26741ec800a8aa3 0x248470f856f0766) (w 0x39242a8868f1a32 0xedc1f1842b0ad6 0x138426f80d501ca 0x29145eb86850262))) (q (q (w 0x1bec2658c03184a 0x43400180050e22 0x1040f980430696 0x1c6a005c55f007e) (w 0x17341888ba90582 0x1ab41bd84490cd2 0x204c06c82970d5e 0x5a40d381b110aa)) (q (w 0x348c1a5810d0006 0x1c44005876d09be 0x15ac2b686fb0996 0x33ac342872910d6) (w 0x2f5c6f9824106a2 0xfc02188cd0ee6 0x2e0f9855f0082 0x231c2e583a90381))))) (q (q (q (q (w 0x15ac0058ad9151a 0x2294466886b0ada 0x4340018729000a 0x1040f980430696) (w 0xfc26f8d2301aa 0xfc17986fb0996 0x1e9c3428e588017 0xba201fc9a50b6a)) (q (w 0x19fc6f9843503fe 0x2a543a281d103b2 0xd045338a6b1346 0x106385871d0586) (w 0xfc02082fb1055 0x14bc2af80491b1e 0x164429d85390ace 0x26c46c9403f8016))) (q (q (w 0x14e429d803f09ba 0x1f9201fc00b0ace 0x76418c404380fe 0xbec62841318e1a) (w 0xda0e0c03f1082 0x254c3858a95067e 0x4342ee81430a86 0x157c00288b30382)) (q (w 0xde161803f0016 0x250c0a1c89312c1 0x214c07981c1834e 0xb06002804903e7) (w 0x336a188cdf314d1 0xcf455683419be6 0x279c3fe43b38586 0x25ec33183b781de)))) (q (q (q (w 0x2aaa1ecc2c30766 0xb0c331833d0682 0x150c1ec82c08683 0xdc0d6800b0a5e) (w 0xbec4f3883887b3 0x3bc07b83d907c7 0x14bc2a182c10682 0xf6616180370016)) (q (w 0x10ae41582fb10ad 0x54416e82571285 0xecc4bd83b70893 0xc9421583d90586) (w 0x14bc01b85430582 0x27b21dbc55f0016 0xf661b88df31556 0xd0407780f707c5))) (q (q (w 0xb0c192842b076e 0x14bc01b85430582 0x11221dbc55f0016 0x3cc1a043b38766) (w 0x21744ec8d3e87c7 0x8044338851079a 0x1a44328e6f03da 0x3d44f380188857)) (q (w 0xf8c161842b01da 0x14bc2a182c1076e 0xb0601b803f0016 0xede002824d117d) (w 0x93419282fb11e1 0x24a2136c3b704da 0x8044b285d1167a 0xc963f68e6f03da))))))) (q (q (q (q (q (q (w 0x3b407a89e71005 0x9341db82c3064a 0xfc01b82c104da 0xde2af800b0a5e) (w 0x7b41008b3d12c9 0xc9c19b8346807f 0x14345c9424d85fe 0x59c100828084db)) (q (w 0xa5c409819305de 0x1d6c46b86850d5e 0x30941b9871d0ee2 0x21cc46c809f10aa) (w 0x14e42c9853b0b22 0x2294005855f0ace 0x23020c9c037000a 0xc960d682c185f6))) (q (q (w 0x20cc19286510581 0x64c4668005114a 0xdc005854310aa 0x20c582840a864b) (w 0x231c452812100ae 0x2e9402b8bbe864f 0x16ec24584030816 0x231c19388d70eee)) (q (w 0x2e92193c8a515b2 0x41c27883c71152 0x2a341d780010f2a 0x2b644638327075a) (w 0x2294297855f0996 0x215419281a7000a 0x10c438888cd0a86 0x64c29f85191b62)))) (q (q (q (w 0x601b88c30016 0x2a340ea8b5d043d 0x37cc37286ef0a1a 0x1c417782ed0252) (w 0x138c45583a703fe 0x69c06a80eb01e2 0x42b68872864f 0xc940d38327048e)) (q (w 0x1bec265854310aa 0x14452800b0abe 0x601b8193119a 0x4fc084809b02b1) (w 0x1a0c271409b8a82 0x230c37d84cb0136 0x21540b48005114a 0x4fe0d88813034e))) (q (q (w 0x231a0acc6fb1649 0xa9c04d8159029a 0x229446188d70ce6 0x23643848773000a) (w 0x1abc24585b68137 0x1db414b813f023a 0x6c442a88130136 0x14bc2af8169034e)) (q (w 0x2364384856d0ee6 0x33ac52f86548137 0x1d5c1b88a930dca 0x150208ec7730e3a) (w 0x132c2718403079e 0x2a3408e88550df6 0x16ec286848b118e 0x1c2428e809b0b72))))) (q (q (q (q (w 0xd441b88df31526 0x33ac2b687570d0a 0x27c435871d0ee6 0x64c466800111b2) (w 0x1401b88c3114a 0x6005852f0abe 0x401bc2f71081 0x287204dc00b0a72)) (q (w 0x7dc459413f85e6 0x22520a6c4e70666 0x5340acc0eb01e2 0x26c09f836113ee) (w 0x218c00288b30002 0x26e00585390a86 0x26c09fc2f311c9 0x26e000800b0a72))) (q (q (w 0x53614e82a7047d 0x20d20c9c63d0446 0x20b4612877505e6 0x159c2af82f7109a) (w 0x26c00080370002 0x11d40c8887483ef 0x22fc123888c864b 0x33cc19188a6848f)) (q (w 0x200a123c325048e 0x22fc44688f113f2 0x1ff41b989f68647 0xc8c67988a710ea) (w 0x91c19280eb01e2 0x21bc24a8856848f 0x14179824710a6 0x7dc2b3800b0a76)))) (q (q (q (w 0x7de000855f0136 0x42af8e1b027d 0x26e04d81f712a6 0x7de41586531069) (w 0x7da123c2f70001 0x26c000824705e6 0x386c41a42478092 0x150c17b82f3109a)) (q (w 0x4005855f048e 0x214c61888a6848f 0x3ac07887fc8647 0x21d41b985eb13ee) (w 0x1dec0e743258ca2 0xc8c1928857109e 0x215a0a5c58f0296 0x237a192c1b3034e))) (q (q (w 0x6f456c810909d2 0xc38884cb01aa 0x22a44744333821a 0x237a19bca75079a) (w 0xcda1a3c9bf136e 0x163c1e3834707f6 0xd1c1d7878c866f 0xcdc27881070212)) (q (w 0x132c32883331416 0x434001858f0e22 0xc9400283230296 0x2e041518a7e8667) (w 0xd8417f8e690722 0xccc42b83b78ef6 0x1ca429f87e30862 0x4167800b0a32)))))) (q (q (q (q (q (w 0x52c2b6810d0006 0xc9400283230abe 0x215a0a5c09b048e 0x52c7298e1b023a) (w 0x157c0028323064a 0x26c2c7800b0a5e 0x41798247021a 0x12846e786a28297)) (q (w 0x26fc46f85b70972 0x2c22199c1b30b1e 0x2a4c384833307f6 0x1dcc3a9875706e2) (w 0x132c47888a70e3a 0x394297855f000a 0x2c0a585430002 0xbcc123809b0366))) (q (q (w 0x386c45343338002 0xedc478442b917e 0x2a4c3848b08876f 0x2f5c2dc83710a1a) (w 0xedc38e87731c36 0x157c00284cb0856 0x91c04d82cf0a5e 0x150c00080e5027a)) (q (w 0xbcc199800b0296 0x194446f40018002 0x1c340ec8a948017 0xdbc1b4823e8137) (w 0x91e3b08c768297 0x363c23989011629 0xda64b488348667 0xda419980dd1a45)))) (q (q (q (w 0x1a8a199c169048e 0x1b941198201170e 0x34041758a691ba6 0x21cc46c858b06c2) (w 0x132c199809f0a26 0xcce0b482470092 0x371c1ec8c3d13d1 0xede3ae886f11e2)) (q (w 0xede1db84731629 0x91c1b48c0b0665 0xcce0b48adb02d2 0xf74123810f1b79) (w 0x302c6c7442b8ec2 0x11d65a38b0a8893 0x236224ac2c312fa 0x125428984e9885a))) (q (q (w 0xccc02484cb06d2 0x43c6c843338856 0x13ac56d801f008a 0x348c06284df1836) (w 0x1bec265833312fa 0x10442b410f8e22 0x14bc0248449134a 0x1a8a199c53b0a72)) (q (w 0x1b9414c82b11bae 0x34044cf838b090a 0x21541b087750676 0xccc04f88c111b2) (w 0xda429d852f0092 0x2132199c10f0a72 0x10441544498892 0xbec0248833109a))))) (q (q (q (q (w 0x14bc29c853b0666 0x9e2087c001021e 0xd8453482798546 0xf7412386b902d2) (w 0x29a2199c2cf0092 0x12561b0838b0546 0x1dd424a833914d1 0x2a12278c84d06c2)) (q (w 0x144c19984f10df6 0xcce16780490996 0x20ac3ba833b0929 0x12417b8835109a) (w 0x43c199853b0a72 0x43e08782f30002 0x1bec265821309c1 0x22945a388a68427))) (q (q (w 0x28e442a4333800a 0x2f8c1db88d911ae 0xede3b5875d021a 0x230202fc05f1cd9) (w 0x17e6c9805f015e 0x371c6f2806906a5 0xe2a057c75d11b2 0xd4e1b082b11b42)) (q (w 0x6bc057805911ae 0x230202cc76b0eba 0x13a2057c8f10bf6 0x1662cc80590496) (w 0x162274cdbd1a45 0x3541db80af02de 0x13a43ae842b0666 0x6942984059821a)))) (q (q (q (w 0x1382057c10d17c6 0x13a43b5805f00b2 0x43437d84cb0856 0x10b472340598666) (w 0x14e429d8be3015e 0x166086833300b2 0x17e437835310d9 0x6942168b231b8d)) (q (w 0x1dac3b0875d00be 0x11fc2408752815f 0x10c28743b787f2 0x69409081250096) (w 0x138453880d510a6 0xd8467882ef0596 0x1bec26584e7114e 0x166a021c0050b1e))) (q (q (w 0x139c69180d5070e 0x29c405743878b1e 0x12142c6442b8996 0x237a274cbd7158a) (w 0x13c6265863d12e2 0x2824289c54b17f1 0x150633983431312 0x20542c184b717f1)) (q (w 0x5bc0c188750f4e 0x11ec2cc854110ae 0x13c451a86c10916 0xa9c3398ba711d2) (w 0x10ac47888ef0622 0xe1c3ae87610ed6 0x33d445340438086 0xc440d28278870f)))))))) (q (q (q (q (q (q (w 0x203213cc86f06c2 0x6bc2ce805f093a 0x1dd42168169034a 0x141c380af04f2) (w 0x2be339898880bf 0x205213ccc4b11de 0x5a40d1859d093a 0x964129821e8857)) (q (w 0x7fc17686e50e8a 0x48407880eb0ffa 0x3ac09244f18686 0x1c404487fd0a1e) (w 0x9e421584f100fa 0x1c742c784e70622 0x1dac13c831089e3 0x17c478885709e2))) (q (q (w 0x14bc29c853b070e 0x10e00280590086 0x293a02cc6851339 0x37b439f86c904ea) (w 0x17e3858671095e 0x293c0a686970d89 0x1cf439f8459065a 0x9e6385871d0ce2)) (q (w 0x10e08780010085 0x2362109c2f30425 0x13c645f886f07c6 0x150642989b11149) (w 0x231c3b8863d1469 0x122c24e8be111ae 0x68c4d488731026 0x15463b781690322)))) (q (q (q (w 0x233a057c771015d 0x10fc3c68679076a 0x1b940bc81070e8a 0x7fc4d682ed10e6) (w 0x3c407584e31156 0xd0c2a88d9701aa 0x1bec27380410622 0x11408680030b1e)) (q (w 0x1c74265871109d6 0xcfc0e88a948083 0x21541dac9430e16 0x1427885410082) (w 0x14ec29c852f12fa 0x43c08680430426 0x95427940418002 0x18f415386730452))) (q (q (w 0xbcc020410f8ee2 0x7dc42040418086 0x7de32988c08087 0x11d2109c00112f9) (w 0x7dc466443f8586 0x10e09e8043087e 0x7de35c80dd05b5 0xb6e5a3843f1069)) (q (w 0x10c29881f71a45 0x7de02480410426 0xb6c2a1889b1065 0x7dc4be80430a62) (w 0x10e02480410002 0x35403485d115a9 0x2d1c37d84cb1a46 0x7de1998b4711ca))))) (q (q (q (q (w 0xd841c882a30621 0x285c46088cd0ef6 0x3cc1d942138666 0x24d216dc13d143a) (w 0x239416d88570a86 0x84c0fb852f168e 0x293c3a041f78666 0x10a16dc70b0427)) (q (w 0x2492021c04103ee 0x213a0fbc8410206 0x25f405381030682 0x1122199cd2301aa) (w 0x7dc0248333047a 0x17ec426423d92fa 0x348c06a823d01ba 0x5b461b837a8683))) (q (q (w 0xc6c0df8843108a 0xccc1a887bf01ba 0x26cc4bc84270482 0xc4c161831100d2) (w 0x1e3406a80490086 0x7c06284eb008a 0x306c69184cb09be 0x44be86fb0e22)) (q (w 0x3743b9884c837f 0x7dc0df823d0682 0x104000897d1a46 0x7de0fb897c837f) (w 0x8f644681031099 0x2b4c16189b30bf6 0x6fc3ae876312fa 0x402186fb0996)))) (q (q (q (w 0x3bc07b8838837f 0x20ac1ec83339056 0xf6407788788683 0xd04081884f12ee) (w 0x26cc4bc82ed03fe 0x1242a182c30622 0x26ac11e434192fa 0xd0416183111366)) (q (w 0x14bc0fb804912fa 0x6fe0208001037e 0x17c46dd86d51091 0x6c1fd83d3111e) (w 0x22ac5d288d10d0a 0x7b40ff82010eb6 0xb2c2be89ad06e6 0x21cc27587630dd6))) (q (q (w 0x414080886b10b2 0x20cc466897d0206 0x1bec26581bf1186 0x10c02080010e22) (w 0x122c205401b8092 0x4160448bbe8203 0x22cc4a8891d1296 0x3e46e78470837f)) (q (w 0x6fc1618943156a 0x137c22887d30cb6 0x43400180e30e6a 0x138406a831b018a) (w 0x1bec00287630996 0x172c32d83d3129e 0x1c5c56e87d30862 0x1e5439a872f08a2)))))) (q (q (q (w 0x31405380e30636 0x43400184e109be 0x1bec2758045078e 0x1d8c4be84cb0e22) (w 0x22cc1f18862814f 0x21741e68866837f 0x174416183e3084e 0x7dc0e0885283ef)) (q (w 0xb0c4f341c1800a 0x3b407a801903ef 0x140f981c101e6 0x140df85430a5e) (w 0x150c265871109d6 0xb2c45541bf814e 0x4845d2807d084e 0x132c1938d730ba2))) (w 0x21540e0c1a7114a 0x29c2a181bf119a 0x1c4437d84cb09d6 0xa7800a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,477438741481971797),(1,548888),(2,57180443811881),(3,8523427199081778659461),(4,1153060609002840271),(5,68009456812148683390386240),(7,98966516727957),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,5608287637148648775732),(16,515044718053547161499015979150),(17,118757994471557),(18,1044931881915957381),(27,123155503644725),(30,448179029088841898906497097820),(31,76168562387387866105438281),(32,477438741616189525),(33,3911178165822132060212),(36,756688307261988949),(39,9003096601389706879145),(40,1035941177416278159),(44,8818075149170713075782),(45,1085493417432424617),(47,633901773896662857965731651765),(50,11946737823),(52,125906229469332),(53,685850821877394178768682688578),(55,9335137994714465509540),(69,1843241),(70,62871559003799854209179781),(74,9445872506202152616093),(75,9445872482559229943961),(76,8043708269822869651508),(77,125906699329705),(78,9298244508218461790415),(79,999898081644773428),(83,25424020983061696470097150423096369204),(86,1648379043718479911),(87,1139543211641249949),(88,141300197097568),(90,720662262310903941),(97,76473302878760408888573976),(99,125906229469205),(101,837758051981418645),(107,138548666662977),(124,1376321),(126,98966516703367),(127,1085494517548261569),(128,941309501624582152),(130,1085494517279563929),(133,8892344063958235553945),(135,76473450412171253855363208),(136,1153027620096704561),(137,1139543209829376169),(142,76472860125378539496407197),(150,445701940195118468574000611360),(152,1040457421158785193),(156,16040476847),(159,123158187999285),(160,5192893616968946841751801333088320),(161,66497598579374392717058196),(162,77379369887488005076975680),(165,12819202207),(166,132503634845865),(170,139104396026076),(171,119860593524820),(172,8264848494286016135264),(175,968384432145899668),(199,140753663410348),(201,72845197060661489580671112),(207,9445746394416664535185),(222,15089819494550180372486),(224,37388188603938834254342034962080235560),(225,1153060608666992733),(230,10773132750418941878276),(231,17181687967),(243,19275956104581807240535029031027056646),(247,981897982156111924),(248,42041906573286160531337529889851154580),(250,4612235521361185644636),(251,12148088967),(257,8560329705974398263431),(262,9224218816401206665373),(263,9335052399926286409813),(265,77380587633871626240958638),(266,138554573168781),(267,968384432145957017),(268,761196308224704645),(277,869283249036984348),(278,8301940149613669589140),(280,727944410248868925175312482327),(283,4722803382616404271133),(285,35062686146501874832449572),(287,12483674284),(289,574465840824801729019882274969),(290,174245177189639822946320413744069488508994),(291,563003286044188704),(292,8892344063958369771673),(293,1153027619627016352),(294,1153027618821636253),(309,19608222563471558257265569583452962820),(310,72846082571946965169545352),(315,815235655193903188),(316,9445872508949925109929),(318,139103322226878),(320,131957436235919),(322,1135026966690889852),(323,1035947774888738918),(327,1248986025796747394734326425294449235749904430),(330,1085491218207908000),(347,1035941177416278183),(348,8295797712875854511016283685928964),(350,18777597050402363529304283675741339692),(352,105565196288025),(362,454914145604223049),(365,9445872513898734067886),(366,103366241058964),(371,9445872482560035258516),(383,1153027620096778400),(385,12752232635),(387,9003029036947452944562),(389,140752388055195),(392,1409193),(393,4722929496600915484731),(395,4722929496600915435549),(396,9003051565391419875492),(401,8301791522023631290396),(402,1013398437112578076),(409,6678405983748827086872),(411,37388432022566756002479635982237343808),(419,58034675061659173676187712),(420,1135012671898681500),(421,12080840769),(423,9224471039423098011795),(425,1153060609002578089),(426,4722803382066983731231),(428,106115691282591),(429,8744279165676485886020),(433,972883633055670408),(436,684615317376630808),(442,1126026915335233695),(450,1040453574210543748),(451,6198795127683413245980),(455,1153060605781156000),(458,80273342496835),(462,1376281),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(469,4612154448320548937801),(472,3837377671030823256069),(474,16980025513),(475,9445858992104333172870),(480,112163609419908),(481,1031427681311695017),(482,125358017388676),(490,995365892903272480),(492,860287045972762772),(493,12027664488512367419431),(494,563003285574426644),(496,1044962122311262409),(502,999917878962151559),(504,1035945575865450695),(505,963883583378350214),(506,1035941177416278150),(507,1035945575462789254),(508,1035945575865442438),(512,123151745187870),(514,106115355779241),(515,123709555400851),(519,633901773564598946092073427101),(523,1085494515534733448),(531,15503605929),(533,3894621308049754313930021215649856),(534,139101174309024),(535,9335052406529329537177),(536,15053020595190753755202),(538,112709740839044),(540,576529477887762492),(541,113809252466820),(544,120406322233476),(545,623997346186962259453308027039),(546,5704802357),(549,576514084926234656),(550,576529477485076557),(553,1139534413736255641),(562,1153027620096802976),(567,4353900032388126875727),(569,1139514621720789020),(586,140750441906345),(591,2271892346101135253292025345753104),(617,463918595274121235),(621,119861130453138),(622,99516271542300),(626,50583239688212),(628,77380587516763741875585182),(630,51682885550102),(633,1153060608667254972),(648,4280113056093489889316),(649,76472712479359561232523328),(653,522469789684899860),(654,98966247579700),(667,4722803378768113672224),(674,1153052361591742654),(684,138553499295900),(686,77380587521253595392843936),(714,6641539518845151330325),(720,54708616267050325069439049),(740,15436906723),(744,1013420428419604628),(745,1153027619291373721),(746,35667149065321336745304102),(747,139103321890964),(748,37783212016546201601605668),(751,125906229428372),(754,1062977070777794724),(777,4353940564784773193801),(801,1049465172316979241),(803,8302030241949530955840),(808,1013416030373150877),(809,123708011520157),(811,72540272038815959947739216),(816,576529478558851149),(818,13429734148748914294828),(819,91816603738213),(832,1135039063399170220),(837,1013416031178530976),(849,1080995317645164718),(852,37480722203630075017445425),(857,70125667467947571225632921),(860,810733705034899477),(870,54432000286740),(871,9445746396616225054880),(873,344407298648360227072717044857660658319505),(876,4722929496600915443763),(890,76473782561672966145056988),(897,139103590424749),(915,9003029041897000100018),(918,38690238400132502117711932),(929,972895731106570438),(931,1376296),(947,4612194980715517452305),(963,1751936540138848260),(964,4280081520999218257940),(966,1787965337157812228),(967,4722929499899450531900),(971,945855437886095507),(972,1153054010859184318),(973,1581222),(975,163423802254450952530827460612),(980,15053034108739421585474),(986,3350821),(987,3252519),(990,14499618272979467206722),(993,1842030525603495980),(994,14942340130748496445506),(1001,247610980104290664207699984388),(1003,277331515718200808123054522372),(1005,3252551),(1006,252563344724350999821138575364),(1007,139104396042430),(1008,80273342496875),(1009,14610298737421724516418),(1010,756685010740740136),(1011,1026900988382969956),(1013,8560149533948669903012),(1014,1134988478280138804),(1015,105015844151461),(1016,900800198816596040),(1017,80273342496852),(1021,1765472634030112814),(1022,864771401797632064),(1025,1134987379439861884),(1026,1080944183911415920),(1027,963850593599782998),(1028,1035908187637710950),(1035,887308094182588581),(1036,657604719426961424),(1037,900799097895395409),(1047,1040449724912705683),(1051,1085491220020134095),(1052,684627416702812184),(1064,56631627399206),(1068,98967992303646),(1069,15503704236),(1077,810716109090488350),(1084,711649014467035166),(1095,60480052568102),(1096,4722929499899114987597),(1097,125906229502109),(1098,1008886589873487968),(1099,562997787881611289),(1100,9445872508951535780027),(1102,8892362091551219982469),(1103,1139543212245295261),(1104,1139510222869700741),(1105,1085494517078286505),(1108,127008962560169),(1109,810728206269186100),(1111,3726656680789190877209),(1122,508946894631018513),(1130,1139544860908855453),(1134,309519165997544756919897989124),(1142,76473007690309087248416796),(1145,711647912471830561),(1146,1139536612759609504),(1149,711652310518341665),(1150,125357748199465),(1151,8265145769249180598430),(1153,38690238436157449772236860),(1155,981897982155882520),(1156,42540427911503349861769561325069213852),(1158,623994626029937016361509421204),(1159,77380144857964065217847501),(1160,1139534415481462938),(1161,633901773896676373164203933900),(1163,59380540940324),(1185,1482924),(1196,109963310071838),(1208,463922444504809545),(1209,463924093772251215),(1210,8449622213886123122823),(1211,99517413433477),(1212,1556661),(1214,51682885672982),(1215,6383316631413488566420),(1216,38690238436163497556090948),(1217,12953575596),(1219,1071984270167023791),(1220,1153060608667254941),(1221,1071984270166614182),(1222,140753462083795),(1223,4612208489316315996180),(1224,137453853196399),(1225,56826191963905616159858828),(1226,123709488226505),(1227,8744567407048492089396),(1228,1067421288924741716),(1230,4353927054535982620742),(1231,1139544860908855484),(1233,1139543211641372853),(1234,139102986444981),(1235,8302034753247350628512),(1237,1139534415548293293),(1238,1360031),(1239,77380144848956865694474416),(1240,139100368904345),(1241,1458335),(1242,8597047484457519939624),(1243,972888031773327513),(1244,1044962122311188649),(1245,1040450275608510665),(1246,1013428127752511641),(1247,8006751703237483102272),(1249,1153060609204256956),(1250,999917878962102407),(1251,972895730502197383),(1252,66497561465179073204191284),(1253,9445872513900143747292),(1254,1026943867390058592),(1256,131956831232073),(1261,344407298648231451081537893374559454101536),(1262,9445872508951536042172),(1263,1153060608666992819),(1264,139104663273524),(1265,262470492037476332793191841836),(1267,11946762375),(1268,9445818439365111021737),(1269,968384434159108228),(1271,9445818463007429492911),(1272,77380587593332633128796335),(1273,9445872513898734166197),(1274,1153027619291390105),(1275,12752068743),(1276,106114214781063),(1279,77379443782600725261574342),(1280,9445872513898734067869),(1282,118761685926047),(1283,8560262140434176327816),(1284,9445872508949925167261),(1286,1080989265095893016),(1287,1040442028197224580),(1289,12752117929),(1291,6641553030194527731764),(1292,725163659089313856),(1293,7895931627206777421888),(1294,725165861937872960),(1296,4722929483406306213948),(1297,1728678),(1298,9335052421375286984858),(1299,72544109330912000043253896),(1300,1153060608667254963),(1301,1080947482110205976),(1302,8892375573760652378248),(1305,77380144848956864553394345),(1306,77380587593332631719485609),(1308,77380587593311188625367193),(1310,972888031169290385),(1311,130856783601854),(1312,7969714102104837128325),(1313,140754468847788),(1314,140754468847838),(1315,262468981064678267941168398340),(1316,9445732883618252595407),(1317,623995533130310267332200071364),(1318,76171182140357687318487176),(1319,139100905971886),(1320,130856783429811),(1321,2150183033198643116711202311913476),(1322,76473561146694288360972484),(1323,6973445756352802979872),(1324,9335097462319832735908),(1325,9335151503865355395219),(1327,139100905914525),(1328,4280131071041755308100),(1329,3984965149814021595204),(1330,1126034062429536443),(1334,9335151503865624019122),(1335,4280059003001081602077),(1336,436895898602479645),(1337,563007134804648013),(1338,8412616123095850721344),(1339,4722875442960026640416),(1340,633898146676441616215547707565),(1341,9445818464106941382829),(1342,8523409192380991725769),(1343,16845750444),(1345,4722875442960160522257),(1348,941322697374924832),(1349,1153027620096827559),(1350,8412616116498780954676),(1351,38690238463189493366759493),(1352,1031423831812808851),(1353,77380587633871626241040558),(1354,134153036538020),(1355,6641476438213530296372),(1356,1040433780048076967),(1358,972895727750684807),(1359,1099004215777730733),(1361,38690238436163497556090900),(1363,122609975590942),(1364,106115557138606),(1365,103915996954781),(1366,7084401004151520624668),(1367,4722929496600915632188),(1368,468429892288651341),(1369,4169419070955336572998),(1370,1098977826827509908),(1371,8560081976655388778629),(1372,6641530481409864146996),(1373,73753367372096930460377261),(1374,9335097462319832473764),(1375,887272903971323924),(1376,4722803383716251172893),(1377,140753931976897),(1378,140754468847806),(1379,137454927200415),(1380,62870636653085369849487502),(1381,1040437078246555688),(1382,9297861642867715055701),(1384,436896998315434013),(1385,671100122327326802),(1387,38690238463189494776242268),(1388,8301940149613870915732),(1391,9445818464106941358256),(1392,927833343063613574),(1393,1080989266169634856),(1394,1458348),(1395,1153027620096704657),(1396,633883637463353124092700229648),(1397,120411020517574),(1398,562996688168656916),(1399,66497856833787026402869393),(1400,131407143190700),(1401,633897844481704544924962390160),(1402,508965588744806441),(1403,1013430327178879174),(1404,118761685827731),(1406,77380144848956314797605031),(1407,137454054727873),(1408,869298644079460476),(1409,106115557081245),(1411,454910297112084500),(1412,68916151280401209981665300),(1414,2056382),(1416,13356122247),(1419,1085494519158989001),(1420,8486475169637500076200),(1421,126457998540934),(1422,6161744005855139651682),(1423,118761685827750),(1424,1153027619291398301),(1425,1153054008711315613),(1427,77380144799408473029337248),(1428,7969898751339095335045),(1429,1458215),(1430,2007230),(1432,1130537659506532500),(1433,1153054008711544992),(1434,127006345150639),(1435,549710364953677121268910669862),(1437,12953469094),(1438,463926292795432998),(1439,9003029036946714640556),(1440,9224412490427845296295),(1441,103366240018453),(1442,140754468446389),(1443,1581237),(1445,124807187701924),(1446,1013416031782568096),(1447,126457259827241),(1448,562997787881611284),(1449,9445872513900143747260),(1450,1013428124397019272),(1452,124806717800596),(1453,123709555400902),(1456,725149915261157468),(1457,131956697014313),(1458,15503605895),(1459,9261364533069014925476),(1461,1031423832416747653),(1462,140754267127919),(1463,1482927),(1464,139105066721452),(1465,4353927054535982620710),(1466,132507124637873),(1467,123709555400914),(1468,576529477954854972),(1469,1153054010657718444),(1470,139101174472878),(1471,562996688168853533),(1472,1135011022027219100),(1473,1139532763595538484),(1474,140753461821619),(1475,1139544862318141630),(1476,1071984270167023814),(1477,37783101119885884734701600),(1478,12080840745),(1479,9298194926832661831741),(1480,9298059818841827450941),(1482,138554572283969),(1483,131954817966121),(1484,1482911),(1485,77380587570812985120686244),(1487,9298185943824139460677),(1489,113260906135695),(1490,8486403092793753395252),(1491,9445818463007362384041),(1493,1139510222869659781),(1494,1080989266974941236),(1495,131956697792617),(1496,131956831232101),(1497,810733703222796349),(1499,132504104640672),(1500,15302295669),(1501,1026930678283706420),(1502,1135032463845720169),(1503,132506654679176),(1504,1085494515803168934),(1506,132506655170729),(1507,54708616267050324733894729),(1508,1098981675319574661),(1509,38690238400132502117908516),(1510,307042983687519092713074475045),(1511,4722875442959556911136),(1512,6087948019062310453316),(1513,56826191711672146827321412),(1514,118211593625671),(1515,140754468716734),(1516,106115355779217),(1517,1080994217999442092),(1518,125359158239364),(1519,125359158239381),(1520,4722803383715445858321),(1522,968373436022988947),(1524,12953469087),(1525,7084238843221471821852),(1526,9002826357370961207429),(1527,522470889196527684),(1528,9445872510600199241915),(1529,139102650900639),(1530,77380587633871627382005948),(1531,972895731106570441),(1532,981897982156210240),(1533,62870636594536924620849285),(1534,3837377677628564643848),(1535,139103120662718),(1536,5192923331761572830885178405175316),(1538,12953469100),(1540,4612194981816908292169),(1542,4722929486155085381664),(1543,106115489988768),(1544,37783101295547713162223652),(1546,495453140528439366),(1547,576529479565664348),(1548,4722929490004449828941),(1550,1139544861982597308),(1551,307042983687519092713074475052),(1552,1139543209829458101),(1553,139104396099806),(1554,140754468716703),(1557,139104395968702),(1558,1139542110049312935),(1559,132506050896053),(1560,123708011421849),(1561,1004420927289032734),(1564,4503165387915837660738304701071398),(1565,316948317206122673910615498784),(1566,869298644079050780),(1568,140750441906352),(1569,1135029716073283614),(1570,9445818460808339390640),(1571,4280131071041889673284),(1574,141295566585920),(1577,1085494518957662409),(1578,9445732883068228214939),(1579,72846340826363998915141768),(1580,108312969494662),(1581,3837359656632179695633),(1582,1026940575633997924),(1583,76171551048213166906933438),(1584,508960090515644448),(1585,134702322122836),(1586,1085495069048881318),(1587,70126110225834137407889544),(1588,138551351058529),(1589,77380144857966262831390865),(1591,1008928926910218396),(1592,1098994319703179412),(1594,8043748802220925706372),(1595,4722929486155689402400),(1597,1085495069049110703),(1598,139104395632813),(1599,981902380337037398),(1600,1085494518689226953),(1601,130857119236286),(1602,972895731106521223),(1603,139104395968693),(1604,522468140417458244),(1605,132506050896044),(1607,126459138875433),(1608,972895730300952708),(1609,981897982156251301),(1610,126457260343401),(1611,4612235521360111607837),(1612,995365892903387168),(1613,1126021966526472382),(1614,4722929486155689238557),(1615,132504104681649),(1617,648571678293106761),(1618,594282856124500891624589729940),(1619,1130537659036631188),(1620,38689463587328064641073184),(1621,122060220809287),(1622,869293692451422260),(1623,37783101295547713162223684),(1624,8560068465856640852101),(1625,8275540065096004141077500741042208),(1626,70125667467949770584162437),(1627,70126110225834137407783044),(1628,8560262142083443769477),(1629,70126110225837986101665990),(1630,9445858997602965242062),(1631,9445872508401847353550),(1632,1013431976379072665),(1633,123708548317337),(1634,1153058959735111855),(1636,9335097462319832539309),(1638,562996688168656921),(1639,73752924623204365970473093),(1640,157909629654286698483545790378371950616637),(1641,7933050321730756821124),(1642,896273505820680260),(1643,1153059506269577376),(1644,4722803376019267125279),(1646,85770296369245),(1647,1031423832416788613),(1648,1085494518957547718),(1649,454914145603756037),(1650,1153056210285240527),(1651,1076488417469587590),(1653,139104194666718),(1654,106114818891945),(1656,1581234),(1657,16980123808),(1659,132506654875825),(1660,3837377677628094857224),(1661,69521536635570077950345353),(1662,77380144830940816776732848),(1663,131404995559591),(1664,139104194404542),(1665,140752387981484),(1666,7785431306752970793092),(1667,4722803382616873762847),(1668,4722875442960026304529),(1669,8227824370958781906973),(1670,123709488152729),(1671,9335047902374241239068),(1672,1581203),(1673,4612140928723895689241),(1674,38689795687281930933903377),(1675,454914145604149268),(1677,77380144799411771564171424),(1678,1153060606586691772),(1679,35667370430758769427931209),(1680,436895897662758932),(1683,4722875442960160514065),(1684,77380144799411771899830473),(1685,563003286044246048),(1686,8560104498502420471974),(1687,130305551278212),(1688,1071978771534889150),(1689,38690238350575859155574801),(1690,1040449725517078681),(1691,1031427680908943508),(1692,1153058959735447774),(1693,1139540462862344349),(1696,4722803382615934238737),(1697,981888633220071579),(1698,1031430430090764457),(1699,1044962118485704840),(1700,1004371442890670112),(1701,35667370430758769629257801),(1703,139104395583647),(1704,77379554490087314904318097),(1705,118761685926095),(1706,1044962122311188615),(1707,761195758468890769),(1708,4612194978517769330720),(1709,4722803383716721205279),(1710,4612122919273994133535),(1711,8818075149170713051206),(1712,1139544861311647922),(1713,8560081976655523029127),(1714,1153054008711389344),(1715,8560329707622726180999),(1716,138003609223383),(1717,76472860125378542650794137),(1718,9445872508950931742893),(1720,77380144848956864553558185),(1722,9445746396616225120464),(1723,77380144857966262831538351),(1724,9003056070092773687460),(1725,9445818460806728720560),(1726,8560081978854747472005),(1727,73753035317191154398240964),(1728,12752216230),(1729,1013430877135978650),(1730,140751515803838),(1731,1139544861982818492),(1732,8781695141207319584934),(1733,122060489294039),(1734,38689795687281930933903401),(1737,138546787024926),(1738,1044928033289609351),(1739,8265105208261607628948),(1740,77380144848956864486310063),(1741,9445818463007429755087),(1742,67405584369311056089612424),(1743,1153027620231053373),(1744,1139543209829449917),(1745,4612208489316181753924),(1746,14698610903),(1747,123709488251078),(1748,139103322169537),(1749,118757524570133),(1750,16980492481),(1751,72846340934460285912645768),(1753,72846230253987597116801177),(1754,972888031169290375),(1755,1360019),(1756,122060489285830),(1759,972877036053012627),(1760,8818336396986193051784),(1761,4169401057655868620831),(1763,138554572284001),(1764,711654512695975969),(1765,8523413684433733386406),(1766,1080973868241920017),(1768,77380144799411770892746909),(1771,127006546477225),(1772,132506655170758),(1773,77380587633871626845257901),(1774,633901773896676373163666931885),(1775,1044931881915850887),(1776,7896107245602079424593),(1777,8412679160296561352741),(1778,9298059812248247607377),(1779,32038674249289998237229062),(1780,38689795687281932074819632),(1781,1008926177124515936),(1782,77380587593335931865243849),(1783,69219120609620348250325016),(1784,9335047910074916995096),(1785,1564844),(1787,4722803383716251164701),(1788,122060287959187),(1790,12080971928),(1791,8744747577974843482260),(1792,71939646596761015184359593),(1793,67103352950413652806238343),(1794,1728702),(1795,67103352950438944727679108),(1796,477901076598062975933941399685),(1798,119688268305299409180672066),(1800,137454927200428),(1801,138551351058545),(1802,17614096571487847391846150224063021060),(1803,7969912284130894413977),(1804,414377899526103069),(1805,16980361409),(1806,4612208489316181753876),(1808,963883583378350217),(1809,4612208491515607687241),(1810,132506655170726),(1813,1139536064949289024),(1814,8412165710355145916440),(1815,134705074331846),(1816,2150158273491421285300415744196626),(1818,108308070047764),(1820,1139536614570983531),(1821,8117378108542367334452),(1822,7121258459652959666300),(1823,20771479616327491572077834781940203566),(1825,112163609419925),(1826,604186074354943536044875022504),(1830,720662262310830213),(1831,9261364533069216522436),(1832,1843368),(1833,9297717512284261285912),(1834,141304223498304),(1835,65289336770480575704268934),(1837,9482765963555997745204),(1838,7342313103625336520777),(1839,122060287959206),(1840,1153058959735447742),(1842,995359295028215876),(1844,140754267390145),(1845,9003096605238333579460),(1846,105565263495198),(1847,1482918),(1848,12752167078),(1850,4722929496601989439573),(1851,76473302878739515617616004),(1852,626456903884949910397247062068),(1854,1134970884953219164),(1857,1157531219186810932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1445983b512a5 0x3b400a87e4837f 0x2fb42bd85730a9a 0x1c2c10789ab156a) (w 0x1445f82c31286 0x2ad43858b9e83e7 0x137c161894300d2 0x2b4c2e886fb0996)) (q (w 0x6fc37d84cb03e6 0x104021801b014e 0x2e9427541f38002 0x1c2433c85e90b8e) (w 0x137c1d38a8d03aa 0x229438886fb0996 0x229418888d9000a 0x2b4c2e8420f800a))) (q (q (w 0x229437d84cb041e 0x29c0f988cd000a 0x402080430036 0x1dcc5b7821283e7) (w 0x22fc107c71d0e16 0x18f43634213800a 0x7fc401423d8972 0x39bc01f8928864f)) (q (w 0x84c2e885d70fda 0x29c0f981bf0a5e 0x6c00080410086 0xc9e1938e6e807f) (w 0xc9a1a0c3c709d5 0xfc07680f5041e 0x7cc0df852f0426 0x104021801b014e)))) (q (q (q (w 0x224087403f8002 0xf2471881e6821f 0x6fe29a86fb0996 0x16a425086a30ea5) (w 0xe9c210841d0c6a 0x143406a812909c6 0x6fc46380890ba2 0x13ac1e381c110aa)) (q (w 0xc38886fb0996 0x22941888233021a 0x2cf446341bf800a 0xbb40f6810f11a2) (w 0xa9c4e48a29174e 0x41c0df86a50ce6 0x229443583110212 0x23643b9871d000a))) (q (q (w 0x14bc01f897d119a 0x10c00d80a703e6 0xdc00dc0010082 0x5646cb403f8082) (w 0x2dfa021c22b10c6 0xce41c540a78996 0x10c05389530eea 0xd8418889f70546)) (q (w 0x1445988e509ce 0x29e24d8d148087 0x10401f82f30085 0xeec233403f8036) (w 0x168c1e689071076 0x96c2d4857b0ae6 0x39a441c884504ba 0x7fc100838b0722))))) (q (q (q (q (w 0xbbc15186eb0596 0x1dec1b0831105d6 0xfc02482f7106a 0x1c4426584eb0036) (w 0x18d463240438002 0xbcc02140498402 0x2c42e40438036 0x23a461888668017)) (q (w 0x383416a8e2d1152 0xf341e483cf0f1a 0x43400184cb078e 0xc8c56c800b09d6) (w 0x400287110996 0x39c06d80d50082 0x10c00d80e5064a 0xb2c213400b807e))) (q (q (w 0x26246ff8310820f 0x33cc72a8d0f10ae 0xc9408683871ca6 0x1406a80e50016) (w 0x10c01f801b0082 0x138c19b84ea8017 0x194438886fb0996 0xe42084c3250646)) (q (w 0x43e3bd83610546 0xc44087810910ad 0x2dfc00283250646 0xfc00d80010996) (w 0xc42000c00b0086 0x15cc5fc89890cfa 0x343c42b811d0af6 0xe1c7298cf31caa)))) (q (q (q (w 0x33ca084c10d064a 0x229c45f811d8366 0x16a43518a4482b3 0x108420e86350942) (w 0x8cc37d826d157e 0x6fe28680890622 0x2b2c5df8635144d 0x174407e81bf076e)) (q (w 0x1426584e70112 0x6fe38e81b30362 0x2c2429787091bb5 0xc440df81c189c2) (w 0x6cc478871d1caa 0x140ac86fb0996 0x39541fd81c0837f 0x43c47883470e3a))) (q (q (w 0x4f40ac81bf0622 0x1437d84cb0212 0xb3c020800b0002 0x6021803f0036) (w 0x18cc34782a70d81 0x6c17980008017 0x6e16184268003 0xfe21386ef1371)) (q (w 0x18d44dc40418c6a 0x1e042ae40439012 0xcd459889f28213 0xc3411f41598e16) (w 0x7ec038821e837f 0x89c31c81ea8383 0xebc70a41e7843e 0xe9402187f083e7)))))) (q (q (q (q (q (w 0x83e1b78a128087 0x2c8a109c1d91af1 0x18cc01f422b8f06 0x237c12488ee807f) (w 0x237c08588ee84db 0x1065078040861b 0x249c42e877f1471 0x1f8a191c8df1252)) (q (w 0x17c44af43278f6e 0x193432581ed0402 0x8b6079822c866f 0x1b7419b82bf05d9) (w 0x1bec32684cb0c9e 0x1c4400080051172 0x160d2824c8003 0xce2f282150065))) (q (q (w 0x87c10ac2511be5 0x33b455442bf85d2 0xe1e2af8990868f 0x5921a3c2c3068d) (w 0x388411343b38502 0xf260ea8abc876b 0x8321e7c6930c05 0x3502106c23f14fe)) (q (w 0x159c6ad43d3831a 0x10fe3be89ca87c7 0x112633586390bc5 0x2e2a238cabd047d) (w 0x6cc0844475852e 0xf0c5a584708213 0x894114826f149e 0xf0e0ec80890c76)))) (q (q (q (w 0x200a238c1a90711 0x178a278c07d00e2 0x2aac16e45319a5e 0xbc697453581e6) (w 0x8fa2a0c5e70bc6 0x74411f426384c6 0x154617082dd058a 0x38fa2aec7011c39)) (q (w 0x153c00b456b8cba 0xcec460456d8a92 0x6b4126456f90aa 0x19b41dc85e4849b) (w 0x164e2318c6e8b07 0x166669b8b4b0a81 0x2662a4856d0131 0x16a62a3854d03dd))) (q (q (w 0x262c240814d0769 0x804213803f0592 0xed61408a50807f 0xa060b382810eb5) (w 0x18ec0ed83bd0bc9 0xed61da81668b6b 0x34222e2cb110741 0xdbc17845cd8312)) (q (w 0x375c2bd86a286df 0xdf453f87568baf 0x12bc364437d8546 0xdf416485d68bbb) (w 0xe4a1beca7f0eaa 0x262a2ebc1a51606 0x17a617482c915e2 0x8fa2f5c63b1acd))))) (q (q (q (q (w 0x2a4a14dc2a50536 0x5346cc45fb8dca 0x1cf2197c32f14be 0x1c2433b83b91c9e) (w 0x144e2a985128ca3 0x1d5c32ac7031305 0x1d542428bd68cc7 0xca45ec46698e3a)) (q (w 0xd7c0ce8ae70722 0x7ce1cb81f28cff 0x1a8a341c7131a3d 0x19cc4c1468d84f6) (w 0xf0419c8d1c8d57 0x17842f18031102e 0x171c384866b0c56 0x69407982e68063))) (q (q (w 0x1ab603f8e4c85cf 0x165a303c26f0c0d 0x39dc2f3448f891e 0x1b0236ec7090bc2) (w 0x33dc34787df0d56 0xef40f185e68d57 0x1cce68e83c08e37 0x30c4e1478b83c6)) (q (w 0x1a746f78b7d0a3e 0x260c5eb8d010cd2 0x186442187090e06 0x1ca442286ab1096) (w 0x1b22061c0010c16 0x327c1dc8c930946 0x1c0e2f185e10e3e 0x1e36456803111f9)))) (q (q (q (w 0x1e4645986211291 0x2b8a3c9c2f50e8d 0x1014113479596c6 0x226437387028f3b) (w 0x1c0e335870916a6 0x1b723d0c60b0d55 0x5400b8011073e 0x19545eb86690a3e)) (q (w 0x171c4cf89c308c6 0x182c3d087950e12 0x1e8e34e8d008dbb 0x1e843ca865516fa) (w 0x29c443646dd8dba 0x29c443247a58996 0x1e9626587a50c32 0x1e944a886191291))) (q (q (w 0x1e96002842d0366 0x267c5eb851f09d1 0x2542274c7090caa 0x6cc27447a788a6) (w 0x1e9404bc097085a 0x13a630586ab09ce 0x171c3d2c69d0c05 0x2a64012822103d6)) (q (w 0xce41948b7d080a 0xb3c30586dd09d2 0x2df464f89ee804b 0x258c3358b530652) (w 0x1c743058c8f0c4a 0x6cc538894a83d7 0x22dc002842d10ce 0x132c061802503d6))))))) (q (q (q (q (q (q (w 0x188442140258002 0x233c31088a48187 0x235c31288a489d3 0x189438189628f57) (w 0x23fa3d6c60b191e 0x2f5c33481b30332 0x1e5432a89a511ea 0x22da3d7c6dd0f42)) (q (w 0x1ebe3d781eb83d6 0x270a3d8c0971759 0xb9c4d2842f0b26 0x1aac3d8870b0212) (w 0x2552084c60b09ce 0x23441e181131762 0x22411342e79242 0xcd42028a99118e))) (q (q (w 0xb9c08483390652 0x139c01283690f5e 0x96000860b0e52 0x178c2f083350f15) (w 0x1c242e3866b0062 0x182c64a88bd116a 0x76c39985e08063 0x1c242e384490cd6)) (q (w 0x2ebc04b884a8213 0x130a04bc4e70f42 0x6cc0d7845908f6 0x27741c986c90d82) (w 0x21144aa82b10cd6 0xc4305809713a2 0xfec31486230c3e 0x210c6b183f2812f)))) (q (q (q (w 0x1b04700866b08ee 0xac45be86930d8e 0xb9e19483391532 0x21b446b8a710f4d) (w 0x132c27382e71096 0x2df2173c3350676 0x27444aa82b113e2 0x187c018809705ce)) (q (w 0x941fd86290c46 0x258a012c0010c16 0xc6204bc8b70c4a 0x92173c3bd03b6) (w 0x9d435140258eea 0x212c38188428633 0x1c0c45a442f9076 0x31022c9c8ad117a))) (q (q (w 0x147c73446ab8562 0x270c4cf84630aae 0x1c7400287090b1e 0x164c355895b0f4e) (w 0x3134000860b085e 0x430b86110c1a 0x1b02217c0250e52 0x19ac355c79d04f6)) (q (w 0x2194202808916fa 0x1ca4429886d0646 0x2522191c33b0652 0x9ec11e86c10cd6) (w 0x27c211ec0890f3a 0x212c4218b7d080a 0x22d2399c3291062 0x114c48e478b93e2))))) (q (q (q (q (w 0x327c3c58ad1047a 0x430686170c16 0x2240fc879c847b 0x2df411e8927117a) (w 0x184430b860b0652 0x10bc39983230002 0x183430886170c16 0x1aaa11ec0250002)) (q (w 0x265c0448b7d080a 0x231c41988a511ae 0xcd41948729047a 0x184430b860b085e) (w 0x313401280010c1a 0x9439480010c22 0x8f430a8000847b 0x260c3d14025804a))) (q (q (w 0x1c0a11ecb7d0672 0x1e345cb43238c6e 0xca630b820b1242 0xb3c19486dd0f59) (w 0xca600086170416 0x231c46b832309d1 0xca45a386250416 0x1b740f543298002)) (q (w 0x185c1948335085f 0x1fc2194c0010416 0x1aae00b8011002a 0x171c1618cc91809) (w 0x1b7630588b5012e 0x164c3d0860d03d5 0x7ae00084950c16 0x7ae0f584951179)))) (q (q (q (w 0x7ac3088495085d 0x125436e45938002 0x186430886a50b26 0x7ae194800103d6) (w 0x184452186971179 0x260c509442f885e 0xca40008b7d085e 0x7ae0f583350672)) (q (w 0xca64ad861112a9 0x2df20f5c77503d5 0xac408486c10d26 0x2eec46b88d1132e) (w 0x327a084c60b0e52 0x7642cc442f9132 0x9417b81088b27 0x313430f80310c2a))) (q (q (w 0xfec31186290e52 0x256a012c00103d6 0x1c2c19a85930226 0x182c6268031004a) (w 0x431486230c3e 0x9639481eb07f6 0x1b0438f869117f1 0x9541278d1d16a6)) (q (w 0x171c2f18e450bc2 0x23bc47487090cd6 0x1884312861711ce 0x2422018c60b0416) (w 0xf0422b845d081e 0x171c22485e103b6 0x239c474866b0e12 0x188c30f861511de)))))) (q (q (q (q (q (w 0xc4453860b07f6 0x229c08288348213 0x408488df0062 0xcbc2894113804a) (w 0x7ac537885683d7 0x5143358b530a5e 0x44c474860d11ce 0x182c37d87290996)) (q (w 0x1c7401888a71182 0x44e35280250002 0x1a3c52186730015 0x229c30688e90017) (w 0x51601280010062 0x239c384866b1801 0x132c08980e1028a 0x9438e88c10df6))) (q (q (w 0x8fc54c87a48227 0x2fe41dc8a54828b 0x7ae16686f309b2 0x1ff41e483e1028a) (w 0x1c242f585c705ce 0x186430888e711d2 0x237c38e811311de 0x182c01888a70212)) (q (w 0x290a018c0250002 0x18344748c7d0d1e 0x42601880250002 0x2fe434984a30d7d) (w 0x2d4c44c871f047e 0x103430341138cd6 0x293c34986bf0d82 0x33242f083b90226)))) (q (q (q (w 0x185c46f88e90b8e 0x19ac385860b0c52 0x30b420a81928227 0xa7446f86c10d92) (w 0x23a4527832d0c2a 0x178c37385c716a6 0x44c45381d900de 0x182c08488e70cd6)) (q (w 0xc438580250002 0x2a6434f86028213 0x1c7c3908bf9047e 0x1bec73287408227) (w 0x44c3858213074e 0x171c0ec8a59157a 0x44c19681448227 0x23a40ec85c7157a))) (q (q (w 0x186430888a711ce 0xc408488ef0c4a 0x94000860b0996 0x1ca430c8c4c8063) (w 0x28b2084c0310002 0x1a94626411383aa 0x1ff2018c0310e52 0x17ac1f0814503d6)) (q (w 0x171c17383c90e3a 0x184445388df11d2 0xc447786250c46 0x182c08488e70e12) (w 0x1ff2012c0250002 0xb8417680ed040e 0x19cc11f40318586 0x1b7c099852c8213))))) (q (q (q (q (w 0x1a5c52141338dc6 0x218a0c9ca5f0686 0x93c2f141eb82fa 0x97c0a442139c8a) (w 0x10363518ac4865f 0x103e33b85530e79 0x103220ac45b1225 0xc041a2440d8cd2)) (q (w 0x105620a873c8893 0x297c11f867d09e5 0xdbe102836e88af 0x261a26cc18510a9) (w 0x1a1c15e45938d3a 0xa061b98280857b 0x346068852b09b5 0x36e22ccc50714f9))) (q (q (w 0xb0c66f45eb8afe 0x160e31b85828c0f 0x2bd2004c7730011 0x1c3438d469f8c4a) (w 0x103e384840e8dbb 0x1e7a1cdc39b148d 0x1c4c6a547038006 0x1cce1cb87d28e37)) (q (w 0x39e23c5c7691939 0xe643ee478d8e52 0x1e763828e228733 0x17620fac6f903e9) (w 0x2aac10645d98dfe 0x8ae0d6822a841b 0x2b5a3cfc7791ac9 0x1dc413c46ff8dfe)))) (q (q (q (w 0x64e3b8819284f3 0x17523d0c7011205 0xe5c52945d58e26 0x15ae324856a872f) (w 0x168215ec64b0579 0x1dd424a45a18ec2 0xfe319803e892b 0x287215cc7130571)) (q (w 0x1be401e442b8856 0x1be6307871a807b 0x10aa38dc1af1c11 0x186401e442b834a) (w 0x1e8e29d859e807b 0x307a3d2c3ad160d 0x1c8408447a78922 0x1eb652f874109e6))) (q (q (w 0x1a6625186990d8d 0xbc23d7c45d0e79 0x28d418847b18dd6 0x270a3d9c7730972) (w 0x2f7c20e47b797ea 0x18f43d947b98256 0x6140c5882a8f67 0x9c428f87588f77)) (q (w 0x18dc02f86c10aae 0x1a5c44f89cb0cd6 0x1dc438e8b53149e 0x1546527855080bf) (w 0x22f2061c0c31061 0x1afa3dfc6110c2e 0x2d4c25c8a4f0d2e 0x19ac38e877100be)))))))) (q (q (q (q (q (q (q (w 0x157c1a0860080bf 0x1f1e37782ea8f83 0x2a3e4c0f90049 0x29e40a2400b8ee2) (w 0x1f0469c47cb829a 0x132c38e87710d1e 0x1f0638880010c16 0x53411f8673174d)) (q (w 0x1dc43ef8d4f06da 0x11a41cc436d8f92 0x163406283ff003e 0x14bc28f84e109be) (w 0xf1c02288a31526 0x34e42af84ef09d6 0x1b841b687710fbe 0x132c27387c10dce))) (q (q (w 0x1c442f687c90002 0x80463240458df6 0x34e42af84eb078e 0x132c022877d0e3a) (w 0x1f24000860b0e22 0x233c30688d0808b 0x402282f3018b 0x27344a5436d804a)) (q (w 0x137c29781548733 0x28b21ffc6fb0996 0xc045eb44ef8112 0x1b8617980248b1b) (w 0x224089c1130621 0x1854463851d0efb 0x182c01286e111a2 0x1143e4836d0002)))) (q (q (q (w 0x12142938286808b 0x1dc464382791486 0x149c62e428798fa 0x321c13c8a43090a) (w 0x1dc463e82870c1a 0xb0c00585c91ac2 0x1c2c2a842798e16 0x210c3068844850f)) (q (w 0x1f2413c800086db 0xe9c1ff4279808a 0x9e402281d900de 0x2fc411f40458f92) (w 0x2482037c70b149e 0x255213cc61f0c1a 0x9e613c891f0c2a 0x1a4c20b8e211c01))) (q (q (w 0x441d243ff8472 0xca220bc015002e 0xbcc5d643299762 0x6c0008045004a) (w 0x402283290f92 0x1bbc16481448a4f 0x5161008df305d2 0x15463b6876f12a1)) (q (w 0x1b8646b861111a1 0xf24000860b0289 0x149c000860b0b8e 0xbcc37047c18f92) (w 0x9402280010f82 0x7e43f582e8804b 0x179439c873b00de 0x26c19f82c303b2))))) (q (q (q (q (w 0x182c37d84cb157e 0x401285270f92 0x1f242938025018e 0x249c3088920804b) (w 0x31e38f873c808b 0x20aa293c3610cd1 0xe34405833b0306 0x19fe0b4835f0cfe)) (q (w 0x20ac405833b15cd 0x19fc416816f02ee 0x8f44cf467f82d2 0x1cee37e88c88e73) (w 0x55a3e0c0a502cd 0x23823e4c5470a9a 0xe844dc47cd85e6 0x19a43e447cf874a))) (q (q (w 0x64e0c98a088fa3 0x10323e9c98310b5 0x260c6d047d584f6 0x1c7c4e547d98672) (w 0x1fa62b98d388fbb 0x108a3f5cb2b1679 0xd942a247ed8946 0xb0617b82c08a8b)) (q (w 0x1a0e4b886db0d05 0x15123fbc55f0d0a 0x274402245458d42 0x76437582de808b) (w 0x20d2408c33513e6 0x12842db48179456 0x209635187589047 0x943c98b471191)))) (q (q (q (w 0x1dac470893706a6 0x24b4012875d0ede 0x15cc5bd4831804a 0x19c412e81571be6) (w 0x1f2438e87410dea 0x394441846f58012 0x1b1425981569093 0x33ac33982a70ae6)) (q (w 0x24c437c86851486 0x943ae800b0012 0x214e17b88c88017 0x28643e4883d134a) (w 0x1db4470838f0a4e 0x1d74424800b126e 0x163c012892f1232 0x35b4037400b9062))) (q (q (w 0x1c743ec8b5280df 0x1dbc3b588e1126e 0x24b4012800b0eba 0x216e728838f804a) (w 0x195438487d11021 0x1d74229883d10a6 0x216c1c7800b004a 0x1f242538d9a8fa3)) (q (w 0x24dc4cc81550c72 0x1ca43e888e10eda 0x2c2e5875d004a 0x20c2005c85b071e) (w 0x2e424800b0f66 0x21241c7c3350929 0x2384229883d10a6 0x20c400589370eda)))))) (q (q (q (q (q (w 0x245a005c0251092 0x82229c4f30cb2 0x15ba010c0bd04b6 0x6bc1c840bd88e6) (w 0x11ce10382e884b7 0x23aa24ac69f12cd 0x2564463456f8eea 0x1ece3bf8d708d3f)) (q (w 0x1f2632586f912bd 0x195e324864b0cad 0x2cf43de82690ff5 0x212a134c7c90df2) (w 0x239a37cc8450c22 0x21b23dec8e90c1a 0x231a3e4c8670c22 0x20ea3e8c8d10c2a))) (q (q (w 0x23a23fdc8450c2a 0x239a408c8ef0c22 0x792418c8ef0c32 0x1841d840298052) (w 0xf34269826a83cb 0xec61008e7084d7 0x9ec2ff84810d45 0x1d6437487b10a0a)) (q (w 0xeb465748498eae 0x14942aa485b8c36 0x15dc28384fc90d7 0x180453c823e90e3) (w 0x1b9c391872518f6 0x1de43478cf70eaa 0x1ba4438487786c2 0x14e4499488995fe)))) (q (q (q (w 0x1e6c47548999cfa 0x226e3c982f30402 0x2d1c00d80f911d5 0x181244dc89b11a6) (w 0x195a44fc3e50c6a 0x24ca32bc967092e 0x226c4af48a38df6 0x7b438785f69137)) (q (w 0xf1c326864b1cbe 0x23aa2fbc5771a1a 0x18f46be48ad85f6 0x2c3457f48b38102) (w 0x22d617d88eb06c2 0x25aa44cc6f71131 0x21a454a8c97067e 0x1c34475889303be))) (q (q (w 0x193e3278b471286 0x149c1778b870d19 0x23ac2b783611a02 0x193c17b88d28adf) (w 0x1e6c456464f9146 0x245c0e388b9066e 0x71e306870f0c92 0x234c161866705d9)) (q (w 0x192c3278957038e 0x250444d88b5129a 0x5400887e0838f 0x362c3718a930a9a) (w 0x2f5c38e8df916ee 0x2f5c24083710aee 0x2d6c2bb8ceb0ee6 0x193e30b85ee8c93))))) (q (q (q (q (w 0x17ea0e3c1c7108d 0x1c7417782ed06e2 0x184471c89568bf7 0x17ec0f685f1111e) (w 0x17ee387864d0c96 0x5a40bc8cf311d5 0x15bc3728cf08ccf 0x32642fd456f91d6)) (q (w 0x162444386670abe 0x1c3c3088b1c8bf7 0x1dc43a6896705de 0x17ee326864b0bf6) (w 0x248c1e3850b163d 0x22e432b85ef066e 0x192c4b384950c22 0x234a19bc70f0c9a))) (q (q (w 0x17ec19b8c8705e6 0x15bc3b785ed0ade 0x142432443378bda 0x17da19bc337129a) (w 0x22644a644958a12 0x71c19b896b092a 0x2e220e3c9411136 0x1b8c27e43378d22)) (q (w 0x15be108838a892b 0x37a22fbc5150a05 0x114433245fb8c4e 0x11b436d84ea8c4f) (w 0x1dcc65f446d88de 0x20f417d88e08c93 0x20fa326c0250c97 0x199e471865785f6)))) (q (q (q (w 0x6840cd864d1b16 0x1ac20d0c5470b72 0x251414b876d0c32 0x13cc32c8d8b127a) (w 0x244c371852d028e 0x1c7c012848b086e 0x51c48886568c9b 0x1c7c32687090e82)) (q (w 0x12ec0db84b9004a 0x151c2dc83770b6e 0x176c5ac464d8342 0x10546ee86f3068a) (w 0x1c7c21b87410e7a 0x1c2c17988ca8bb7 0xb1c2ed4657804a 0xc141a280cb026a))) (q (q (w 0x1c7c21b87411bba 0xddc2a386570a56 0x3942065c4b9034e 0x4d62c683450786) (w 0x1b8c3a084151bba 0x69c6c580cb0a5a 0x1c7c21b83770c9a 0x16dc25c81a10b72)) (q (w 0x362c50d40cb8a8e 0xd162a385b90b1e 0x232a1e1c37f17ad 0x1c7c4f9852b85ee) (w 0x942a388e3107e 0x16362cc8cbe8a5b 0x10f406583450a5a 0x151c2db84b9004a))))))) (q (q (q (q (q (q (w 0x32c2c6881e8197 0x16dc21e84b90976 0x24fa065c0250a8e 0x10fc49e8d39188e) (w 0x232c385873d0cb2 0x24f430f83ad05e6 0x10fc6c588e31236 0x10f46b581b1098a)) (q (w 0x16e42db871f086e 0x32c37d80250a8e 0x362c0128666868b 0xeb466a84fc8a5b) (w 0x20fc42184d50c3e 0x942db848b1076 0x151c38f843f0196 0x187c5fe458d868a))) (q (q (w 0x207c49e891b00c6 0x10fc25f858d1b16 0x151c2db848b0e3e 0x14b22c6c0cb004a) (w 0xd142c684c5036a 0x16dc21b843d0196 0x2782065c5470b72 0x131447086f505e6)) (q (w 0x10dc21e8d6b0362 0x32c2a385b70b72 0x23840ac88c8868b 0x46417d82f701aa) (w 0x24ac48c810300c6 0x151c43e883d103a 0x5640da864a82b3 0x16e40b481a1068a)))) (q (q (q (w 0x5660658d8b0a8e 0x6da1a2c2f71079 0x280416043c38786 0xf0e41e83c3035a) (w 0xf0c6b581a70269 0x10dc3a084151bba 0x12ec0d085b90e3e 0x151c2db81590972)) (q (w 0xbcc50c41358196 0x4d44f085b90b1e 0x27841a280cb0a8e 0x2a4a065c0cb026a) (w 0x14c17841358dc6 0x68619c84f282b3 0x9446543c38ce6 0xbdc41f44c59192))) (q (q (w 0x16362b98e688a5b 0x176e41e8b4710a5 0xa2326c3df09f9 0x119c2798b9b0672) (w 0x1e0425683b90cee 0x119e2ba88228053 0x14aa32bc3ad188d 0x946d4883f071e)) (q (w 0x14ae728838f8bb6 0x176e2ba85070c99 0x27146fc8cb90745 0x141c25083df0bb6) (w 0x153401445db8aea 0x47608e852a8053 0x14ae63f802502ad 0x193623b801507e9))))) (q (q (q (q (w 0x32a2bac5751aa1 0x1bec39d46678ae2 0x1cc436587348cef 0x1a6c1f586008d97) (w 0x181c6ca87f08deb 0x6c13c8a9103b2 0x15dc0dd47318c16 0x397c0ad83a101e2)) (q (w 0x85c0af8b1f190a 0xbbc1658a230a16 0xbb416484050536 0x239463088ee82b7) (w 0x318446b473591be 0x233239dc2f3118e 0x15dc39a873b05e6 0x4a472f81690abe))) (q (q (w 0x10140a6821d0586 0x8760ad82ed0592 0x2a60ae84870151 0x365402a84f90439) (w 0xa6c05487ef00e2 0xbbc13882ed0592 0x87403e8d4680ab 0x13e423f83f50742)) (q (w 0xb2417787ef0596 0x15602a815b05da 0x9f2054c14b05d5 0x214463414b8aee) (w 0x14c712415b9026 0x1964365415d9bb2 0xa24145849e843b 0x238400088e284fb)))) (q (q (q (w 0xa2e1648c9e8513 0x121e38c87170ad5 0x29322b5c3ab13c5 0x1f43e7473b804e) (w 0x41c10082251b2a 0x208e012892c903b 0x211e2c2857f03dd 0x1fca429c5090b79)) (q (w 0x15dc67548698002 0x22663b78ac0910f 0x11be23783cb0805 0x2d4a3c4c6fb0f11) (w 0x34c244dc71d0ee2 0x161c0b384830912 0x161e1fa85048913 0x1d5c3ac86e90d2a))) (q (q (w 0x22b623b83f49147 0x214a45acb7909c1 0x21a2429c77b0aee 0x19744c048b78c46) (w 0x339c28248b98752 0xf6c2f748bb8eb6 0x1bdc55143db8be2 0x2de457648f58a72)) (q (w 0x1bec45a48f98a86 0x196c1d6872c916b 0x142417d88388e5b 0x15dc1d183a109fa) (w 0x24062c4850491fb 0x5e443c83a30742 0x10ec22088fd1bd6 0x31843f84903886a)))))) (q (q (q (q (q (w 0x3244282850b0abe 0xe8417d80f9120e 0x23f46f589030746 0x23f622084350876) (w 0x3582481c3551965 0x22e2482c2c30e16 0x15bc54a49098a7e 0x15be161834705d2)) (q (w 0xf6e3f187db07b5 0x165a3edc0a31605 0x125c40187e38a72 0x1a8c3f887f31a02) (w 0x284c28082010a16 0x1a943c9836105de 0x23f45fc83a30742 0x15dc6f5876b0abe))) (q (q (w 0x242e22084350876 0x22ac47e8b4717f1 0x110421d84351216 0x242e1d183a10a0a) (w 0x22ac488c3470135 0x2fe417e82f70fca 0x10d4220843b11fa 0x1bfa48bc90b1072)) (q (w 0xf406a84e10dae 0x22ac48288030a72 0x1c141d183a505ee 0x20e43f989170fce) (w 0x1b7c2b749179216 0xbdc4558aff06c2 0x245a2b7ce510ef6 0x20e42b78deb0ed6)))) (q (q (q (w 0x10ec47e8bf91216 0x21a22b7c4350882 0x10ec2b78c7f0c4a 0x10a434c441086a) (w 0x1f941d080010c22 0x15bc63f87f310d2 0x10e21d84350882 0x182430082010c89)) (q (w 0x31fc45b80428c13 0x110421d84350ade 0x19162b884fe8087 0x18023f2c1b3134d) (w 0x1b9c39187250f96 0x1ddc69c868f0c66 0x21a60ff821e8f97 0x107a065c7730195))) (q (q (w 0x35fc52548b78962 0x150c01e48fd8836 0x1ddc1db490b9256 0xdac61c43b78492) (w 0xedc49d8d2b0abe 0x251431e8229029a 0x5b45e3891b1216 0x7e429a88610a86)) (q (w 0xafc36f876303da 0xb741718947061e 0x75c03e88a11256 0x2e6443f82c3001a) (w 0x24fc034893d0c1a 0x20fc17988cb0036 0x246a1dbc0f905f6 0x20c2d082290c7a))))) (q (q (q (q (w 0xa9c29a81bb128e 0x365c49e8c7d03a2 0x3b45488ae516de 0x2e64495893b0586) (w 0x22844f388069143 0x3d41db48a18586 0xbcc46582fb107e 0xa1c01e8946876f)) (q (w 0x74429a88610a76 0x24f41618ae516de 0x22840768a91128a 0x24ac0fb83b7100e) (w 0xbec41f80f906ee 0x228649d82f31196 0x1d8c485c543178d 0xa1c48d8861128e))) (q (q (w 0x2dbc2e8893d07b2 0x24ac0768a9105d6 0x22840fb83b7100e 0xbcc41f88cb0586) (w 0xb62143c2fb01f2 0x137a16cc7010db2 0x9aa11dc7050476 0x176030805d0e26)) (q (w 0x2da135c3eb066d 0x2c0a19bc0c108fa 0xb2411f43b7853e 0x367428146d9980a) (w 0x120424285029143 0x245e3b0859e890b 0x1b2a491c78313d1 0x34ca190c3210cbe)))) (q (q (q (w 0x362a32fc7610306 0xac411049258ae2 0xb406683a0926b 0x3363bb8c44805b) (w 0x1da40c5855f18ed 0x177633a85dc8ed3 0x253663a83df0021 0x227c4558a5b1531)) (q (w 0x171c17382030792 0x2eb43d586e10e12 0x1a9426282038c16 0x11e422c81ee85cf) (w 0x12a40f7451f8a3e 0x2bcc3aa44b5896a 0x253e13f823e913f 0xf6e5e78c3b07b5))) (q (q (w 0x255e25384b303dd 0x16e42df85710969 0x15d42a781ee896b 0x6ae0d584b50a92) (w 0x2c9c6e880990b71 0x12d665c88aa8133 0x253a2b8c3c71339 0xc0436486c704ba)) (q (w 0x119e23381ee8aeb 0x178c2f3845f0e75 0xc641c5473b83b6 0x177453f43198eaa) (w 0x35ec36381ef0d2e 0x253e3928723193e 0x21524acc28b0715 0xedc573495f82de))))))))) (q (q (q (q (q (q (q (q (w 0x182c43b43b79642 0x2586000861711a2 0xddc4668a1710a5 0x14e46e48d2a92cf) (w 0x233446c85d304b6 0x2e1c64f855f0b12 0x1b94164875715fe 0x232c1b082eb0dd6)) (q (w 0x96e1058dfd12c2 0x10ba4b0c4af19f9 0x39aa217c2a116fa 0x211c27f49698cda) (w 0x1f4425c86e092db 0x25f631188d692f7 0x12ec25f8981918e 0x262e00088c8930b))) (q (q (w 0x265e28489919196 0x1d743b08a4511b1 0x20cc28585029333 0x1c74563499b8312) (w 0x33aa4d0c51f08f6 0x167a4d3c47b0a3e 0x29143ba88c102f2 0x23344cc852f0916)) (q (w 0x266628f847b134e 0x26664cc89a110e5 0x6144398bf31181 0x14bc245859f02de) (w 0x7bc2a58855098a 0x26642d488cd08b2 0x1dbc73488c09343 0x7bc291851f0eba)))) (q (q (q (w 0x26642d488cd08b2 0x1dbc5c149999342 0x1d842978a889343 0x269e4cc88cd11b2) (w 0xd7c1c487db02c9 0x5cc4398dfd055e 0x624409818b1182 0x14944d381691066)) (q (w 0x147c2ac84590aaa 0x167a3edc8cd1332 0x2f1445249a782e6 0x13043e88bbb0c52) (w 0x142c27f49a9918e 0x22a46ec87aa9357 0x31408284e89373 0x32c42634105975a))) (q (q (w 0x80408381450f9e 0x23cc68344e9978a 0x21dc56388c110e6 0x13a43d584bd0d1e) (w 0x147c29789b907d2 0x236446687610c16 0x11644d481051332 0x185c3be88a489d3)) (q (w 0x41427488d10dc2 0x147c4d489ab1196 0x14843ed84590c16 0x11642aa843d0a46) (w 0x5741f944e99332 0x330c28e415d9bb2 0x235a28ec4e90b66 0x18a431188a50f96))))) (q (q (q (q (w 0x147c28e87cf918e 0xd3228ec4e912f6 0x385c1c8830100b6 0x230445282b10726) (w 0x21cc1af81628fb7 0x5ec03181190206 0x21543ed88330d72 0x235c4ab85490a4a)) (q (w 0x231c5dd86290c46 0x16c44cc84590a3e 0x261440985b30b56 0x230446488cb09d2) (w 0x225c41941198a3a 0x15244db816390aa 0x128425c81ef0f56 0x236422c88cb0232))) (q (q (w 0x16cc2d588c91332 0x16640f7411989d2 0x4643e7817b8942 0x116428f84e912f6) (w 0x2c0c05983888233 0x6a41b3837502ca 0x156428f85250a46 0x26642aa843d098e)) (q (w 0x232400088cb02f6 0x167a059c4590232 0x2cc46041658ebe 0x5940b9818b10e6) (w 0x148427e850b1066 0x5ec1f288cd0aaa 0x122c46480011196 0x236422c851f0a5e)))) (q (q (q (w 0x2ce46b81191332 0x13041bac43d0aa9 0x427f88ca8983 0x147c0f785211192) (w 0x131e2d5811908b2 0x1c6414682910ad5 0x7d435886d50e2e 0x1802146c75f0cb6)) (q (w 0xa3446785c70c5e 0x11a424588d31186 0x12a4409847708f6 0x46429784c71ca2) (w 0x231c4cc88d911ae 0x266422c84c10166 0x148c69c40b38166 0x2cc28f85b112ae))) (q (q (w 0x23040c5859e851b 0x11a63bc8d388523 0x167c0bc8ac710e5 0x14bc46c88cd0ec2) (w 0x11a4460868f0916 0x116414685550a46 0x2ce28f80b31332 0x2534290850b12d9)) (q (w 0x147c285850308b2 0xd9c1d9875a851b 0x12940f785230a4a 0x5a40b9881310e6) (w 0x122c2cf82910b9a 0x20cc22c851f0a5e 0x236446b875f051a 0x1aba148c0b31332)))))) (q (q (q (q (q (w 0x230432e82bd0222 0x1b5c1878bb30e56 0xc5c19084e1116a 0x152446488550d72) (w 0x16cc25081ef0a2e 0x1d7c14888cd0b62 0x14bc24588c311ae 0x266446c86f708b2)) (q (w 0xa3405988d10232 0x23340c489168223 0x44425e84b91026 0x14bc245828d1066) (w 0x582088c99911b2 0x2bac146c8ad0142 0x12ac0f785250a2a 0x6240b9881310e6))) (q (q (w 0x44422c851f021a 0x2cc2cf81690b1e 0x17aa148c52f0916 0x174a146c873051a) (w 0xece15a88330ef2 0x12a62c789990ab1 0xecc46081790519 0x12ac0f785250952)) (q (w 0x5a408884590a3e 0x14bc24580b30b3e 0xdd4261428d8522 0x266422c858f051a) (w 0x3f4701428d8222 0xa444568aea8523 0x16ac04c89570222 0x23342d885b30a3e)))) (q (q (q (w 0x7ca1d9c0b3051a 0x133c1e884a98796 0x18c27084e50812 0x23241d988330d72) (w 0x255c04c88130a2e 0x16c42d585b3097e 0x122c469828d119a 0x236437b851f0a5e)) (q (w 0x2cc46881191332 0x191204cc111118e 0x23342d589570a42 0x266446c80990ec2) (w 0xa4435c86cc8133 0x1c3c1e388ad0bde 0xc5c19082bd15d6 0x152446488551172))) (q (q (w 0x147c29788c30a2e 0x235c3af81190dee 0x234408888c70132 0x16cc4cc88d90166) (w 0xa464c68742851b 0xa340f7864d13fd 0x44422c851f0b62 0x26422c84c10166)) (q (w 0x1302059c9990222 0x44404c80b30b56 0x4644c8899908b2 0x2ce23a88128133) (w 0x122c24e815b0839 0x1ae41d3850b0b3e 0x6145bc88b509be 0xc6c09e86f70eda))))) (q (q (q (q (w 0xfec00088cb0a86 0x22d468686b88223 0x232c2a1831b027a 0xd4405941198002) (w 0x1fc09482eb0362 0x37e427f80430de2 0xf9c283831b02da 0x2ce00088cb0aee)) (q (w 0x281426b80230745 0x141c05988730336 0x343400088cb07ce 0x22d2059c0011196) (w 0x1c5465e41b18d72 0x157c08883df0e5e 0x23343c281851a56 0x1ca435283770166))) (q (q (w 0x6c400088cb0dee 0x1db409e831b0a86 0x2cc1f281108167 0x2332088c0011196) (w 0x2cc1f281111a1a 0x150c0d880011196 0x2ce3b6813d0636 0x381c378800703dd)) (q (w 0x15dc4cb84ff124a 0x137c54683ef07d6 0x4f40d88b790dee 0x150c059876d0232) (w 0x1e00088cb0636 0x1c5c088c2bd0bdd 0xc84189872f0daa 0xf1c00388d10e1e)))) (q (q (q (w 0x137c1d488c30232 0x1bdc3b6831b16f2 0x1e05988c70a86 0x1c4668497046d) (w 0x1db42a180b3118e 0x1c3c69a88d0800f 0x6c631e86b28167 0xc8a11bc8471a71)) (q (w 0x8da146c77f16fa 0x1c743b8868f1bda 0x31426282030c16 0xc8e3ee81ee846f) (w 0x258436486990132 0x182c3bf842f051a 0x131410182370cd6 0x26425183228767))) (q (q (w 0x19ac30589610d92 0x1dc42628203046e 0x1e32191c4c50406 0x16d41de88a50c2e) (w 0x8dc33585cb05ce 0x234223ac4c50406 0x229410986170b8e 0x141c33342138c16)) (q (w 0x128e26288cd1cb6 0x10fc2a6899503dd 0x1c8417388cd0946 0x1c243358213029a) (w 0xc8c2628203046e 0x160c10882ec85cf 0x25343f681ee887f 0x22ac07581ba8947))))))) (q (q (q (q (q (q (w 0xd2c4f3821702be 0xb9c2c782c90152 0x84c15382b3029a 0xecc460832308ea) (w 0x80c11b87090cd6 0x24940dd4203898a 0x57c25188ab01d6 0x2a421f89e7042e)) (q (w 0xa9c28586370592 0x224158814d0566 0x2a633584c50b6a 0x3e20a6c77f085d) (w 0xd2c0a688c10152 0x3e2054c14d1182 0x53631b834b0efa 0x31a109c01f072d))) (q (q (w 0x1b2434c81ef0132 0x23043bf828d12c2 0x19ac31b80a9029a 0x1dd439e40a98e12) (w 0x31e04c88c10e3e 0x167c29d8d3b10a9 0x204c466876b1336 0x253423c84a50942)) (q (w 0x122c05488d703de 0x53626280991192 0x194211bc1830f45 0x31c0a6828d8eea) (w 0x31e04c88c10e12 0x14ec0a6c8d510a9 0x23343b5899b0b3e 0x11e425284a11026)))) (q (q (q (w 0x235c38481ef129a 0x264464848b0152 0x23b446042e7898a 0xe5e5f988728647) (w 0x1dac262859f02de 0x2a4191853b11ae 0x199a1d9c8c11192 0xecc46685070f02)) (q (w 0x264063845b05ce 0x31e46084c50916 0x1e04333865108cd 0x19a2173c4c50a0e) (w 0x1dd446083b38caa 0x82217c8c103de 0x8614f819d0146 0x2b042af8739197d))) (q (q (w 0x1dd4010887302de 0x1dac19d8b7d017a 0x230446480a911ae 0x1c24460899f0e12) (w 0x8dc1914021887a 0x10bc0108813093a 0xb9c466876b051a 0x230405488d71192)) (q (w 0x1dd43314021818e 0x137c10984e08147 0x8de6fb8854818f 0x21cc2af88470aa6) (w 0x232438e8bf30146 0x2a446b84c50ed6 0x2332010c0211182 0x2304010828d823a))))) (q (q (q (q (w 0x199c1d981ee8043 0x131428387810052 0x86010863b1182 0x2322014c7750765) (w 0x157c423840f046e 0x1c745f980a310e6 0x1dac46084c50eea 0x2a446b8021119a)) (q (w 0x2a637885048043 0x84262850b0695 0x17941dc896c846f 0x19e41e481d50dda) (w 0x131407c863b0622 0x17ba010c2370042 0x12ec0cf4237878e 0x6aa0cfc5070ee6))) (q (q (w 0x233442a88130ee6 0x13140bc816d02ea 0x21cc0cf88128357 0x62c0b88187119a) (w 0x15dc3244187898a 0x215435c8788833f 0xc8e60a88d085cf 0x1eba1e4c3770581)) (q (w 0x1b8c27d841d08be 0x14042b888d0885f 0x233c1018d350166 0x2ce262850b0042) (w 0x341220ac0990829 0x1054217443f80fe 0x1c7401084c50e92 0xf9419144678dc6)))) (q (q (q (w 0x10fc2338503078e 0x2cc26b84d503de 0x233c1018685090a 0x131428586a50042) (w 0xa5c52b89da8167 0x36ac3c44297893a 0xa5c4098e5710aa 0x135c1a883e7087e)) (q (w 0x1d6c28186e30992 0x1c743b6820309fe 0x2cc46484c50a16 0xbaa059c3c91066) (w 0x1c7421783238e9a 0x2cc37888470a16 0x20cc26284d7087e 0xc8c20a442f8792))) (q (q (w 0x8437186f1085e 0xc8e059871d0d4a 0x2154409815b1cad 0xf9c2ce8ac1093a) (w 0x2cc2af83230a02 0x142c464876d07f6 0x2ce26283c91066 0x2ddc2d4827f0269)) (q (w 0x221c0a58773132a 0x20cc28580b3119a 0x2ce38e84c50792 0x48c46680f109b1) (w 0xf9421f80430c92 0x271c28184d707be 0x6ac4398589140a 0x5a40c388330a16)))))) (q (q (q (q (q (w 0x2ce35284c50166 0x13843c4852f0299 0x2ee421f812301aa 0x1b8c05988c10042) (w 0x131446484d70992 0x5cc1cb413582d2 0x2cc46081351066 0x2f640464135898a)) (q (w 0x53c369812f01f6 0x23604985530962 0x4bc1ac8bd91591 0x1294052816102ce) (w 0x2f4439808d03de 0x5fc0b9881310aa 0x13dc27a88331336 0x1a9401081350a16))) (q (q (w 0x1b8c37480b31182 0x5a426284d509ae 0x107459483c4811b 0x7c2052c1a5094a) (w 0x1b8c374802107aa 0x3c41e288a081f7 0x294409849d01f6 0x1a9401081ef129a)) (q (w 0x142c046876b09aa 0xcec26284d7087e 0x29605988c1034a 0x116c0788cd30839) (w 0x154c3a28ca508be 0x8419d81a5014a 0x1ba405988c10d4a 0x135c21f850b0dc6)))) (q (q (q (w 0x142c09440a5898a 0x131426b843f01f7 0x4bc0d7812c825f 0x230405288550a76) (w 0x234464876b0166 0x232426482e6814b 0x31541978982825b 0x157c3ba8bff183a)) (q (w 0x13842cd81a901aa 0x2ee42cf849d1026 0x4b4460833b0992 0x1b8c3b5808d014a) (w 0x131446480210166 0x23429788d4811b 0x2cc46080a5025a 0x2cc460828d0dc6))) (q (q (w 0x2965fb81ee811b 0x4b6059811d1181 0x29604680a50989 0x2b02097caeb0989) (w 0x2fcc26241358ed6 0x32f20a6c0b31182 0x4bc35283e5108e 0x29438f843d098a)) (q (w 0x154c4af859a814b 0xce433e84f30a5e 0x32fc43989830abe 0x26743428bf3158a) (w 0xf1c1f288d10e1e 0x1a9401088cf0406 0x10cc3b580b31182 0x4be09688cd098a))))) (q (q (q (q (w 0x4d20b0c55f197d 0x5cc541413582de 0x22404388331026 0x116c20d841d0c82) (w 0x2f42a98d1d09e6 0x1a940b0813510aa 0x4bc219876b0166 0x233405288c90042)) (q (w 0x2cc4608397025a 0x131404689bb098a 0x23605988c10eea 0xce433e81c30b35) (w 0x29144c1855f108e 0xf6c34287751a02 0x534439817306aa 0x230c468870f0b86))) (q (q (w 0x80c1fd84e711a6 0x2cc4608021119e 0x232409688cd0ed6 0x1314046850b1066) (w 0x204c0d48ae6814b 0x4d42ce8855093a 0x2cc460823d0eea 0x142c4198173014a)) (q (w 0x232409688cd0ed6 0x2e0a046c4c5011a 0xe5c059808d0abe 0x23626280b31182) (w 0x12e428385a90b6d 0x235c26288cd1cb6 0x16461140a5811a 0x235c01088cf0406)))) (q (q (q (w 0x234438783c7011a 0x2f626280b387ca 0x37b2096c4c50b12 0x233c101863d00b2) (w 0x234438783c70042 0x23446b84c507ca 0x96c44c88c080b3 0x235c3b88059114a)) (q (w 0x64c42a4059811a 0x2334464817700b2 0x157c3b88577108e 0x204c04688d7098a) (w 0x1314059812d10e6 0x229431e87b280b3 0x18f45e882228167 0x2142096c0870566))) (q (q (w 0xe9c2e1812d03da 0x80c31e8087084a 0xf1c0108bb9119e 0x16425e83e511a2) (w 0x2f427c808d11ae 0x1dc4521412d898a 0x235c156864f0d0a 0x170c38783c7011a)) (q (w 0x233c26283e511a2 0x4b445280590042 0x2343b888d6825f 0x1b14342864e826b) (w 0x4bc09a88470ce2 0x23442e1870f078e 0x12f401088cf07ca 0x2f404688d700b2)))))))) (q (q (q (q (q (q (w 0x16609688a5098a 0x233400485770149 0x29604688d7098a 0x10fc05ec63d1bf9) (w 0x135c22e841d0836 0x16457584fd03de 0x26404688d7098a 0x223c023839a825b)) (q (w 0xb9c6718c3b133a 0x20cc4d083d51562 0x14bc464812d0a16 0x1a14052820311a6) (w 0x170c38784c51846 0x1dc438e8d3911a2 0x84467808d11ae 0x20cc17d8b828043))) (q (q (w 0x8454984950a16 0x29402c885502de 0x13146118c2b04fe 0x23446b87710e3a) (w 0x13cc09981088043 0x28240f7854b0f5a 0x3094439405994be 0x308c13f80590042)) (q (w 0x23446b87711856 0x1dc412d80b28043 0x2152059c08d11ae 0x166c560852f012a) (w 0x1dc43648ded04ea 0x23446b8671095e 0x3e204ac0a51192 0x5e404a81098c7a)))) (q (q (q (w 0x232405988c10ede 0x211c43984af0ce2 0x1314010855f0b12 0x86052808d11ae) (w 0x235c01086951845 0x842628585011a 0x1a542c28c228043 0x256315826a811b)) (q (w 0x15dc06589570b6d 0x1dc426289970b52 0x123460f8a62814b 0x1dbc0c2859f0922) (w 0x19cc27987d91182 0x2894185823f0482 0x1a9430f88c30a2e 0x2a4c3718021118e))) (q (q (w 0x1c7461186971856 0x2ce29d87290ee2 0x298c1bd8bef0d51 0x1dbc0c2859f091a) (w 0x13cc18787d91182 0x14ec05981ef0ce2 0x1a5c1a8805910aa 0x187c4618c231856)) (q (w 0x1ca401088c70ee2 0x2ce03c8bfa80b3 0x17cc26784cd0951 0x1bec36684e109ca) (w 0x167c29d88c8825b 0x16e2097c8c70932 0x137a04cc5bd0132 0x1b2206fc0df0736))))) (q (q (q (q (w 0xb0441941338ef2 0x132c2b080c6826b 0x6a40d18134818f 0x27e2af809e826b) (w 0xe220a6c19b0131 0x1c8c65e41619606 0x2a4c13f8a44830f 0x33620d5c71d0eae)) (q (w 0x13e43ad41c3891a 0x3b40ef85de83e3 0x156c41b42039286 0xfe4219843d0447) (w 0xf02135c4b90846 0x1e92015c02b08c2 0x9d61d6865b14c2 0x1742146c46b08d9))) (q (q (w 0x17b413440fd81fa 0x13ac36d823084d3 0x11fc64d423189da 0xfa46aa42ad87e6) (w 0x261c13f82f08647 0xc04170432f840a 0x1c3406789790586 0x1c342e382c3167e)) (q (w 0x5a19cc2350472 0x150437983e10e46 0x117c12e82e5019e 0x8fc0ef85e70bc6) (w 0x1c3416185c7040a 0x1d3c37943598672 0x1c3416180cf05e2 0x33e2e383590c06)))) (q (q (q (w 0x77c2f1825d05c9 0x164c11f43598e1a 0x171c19c80cf06b2 0x136c18340cf8586) (w 0x19bc21e82e5047e 0x1b742f183f30a82 0xc1e386800d03c6 0xb94340832d047d)) (q (w 0x178c2a083bf06b2 0x78c36e83070bce 0x18044c382070742 0x1c3416185c70c06) (w 0x293c0df4307819e 0x1c7434e8df301a2 0xb0c2e38cc91ac2 0xf02068c3070e1a))) (q (q (w 0x178c0f18c590646 0x136c21b86811496 0xb0c2e38a7f0de6 0x1a3c06880cf0e1a) (w 0xc8c1cf40d1860e 0xd642f3802f0a82 0x1c3416185c703be 0xcbc06881bf819e)) (q (w 0x1c3455d40d18586 0x10e0218804860f 0x1a02191c3ef1aa9 0x178c008832d0d22) (w 0xbc62c83bf05ca 0xbe38685c7073e 0x78c2b7868f1009 0x8fc393802f0bce)))))) (q (q (q (q (q (w 0x18143008205037e 0xc8c067870d0586 0x1a02017c5c701a2 0x1bcc10283cf0e6e) (w 0x4439384d5047e 0x178c2a083bf05ca 0x6fc1d081e30bce 0xc8c067870d0586)) (q (w 0xbc1f583e50b8e 0x1354536402f81a2 0xbc2fe8e6e819f 0x260c5548a9e81a3) (w 0x3e441a41bf8e1a 0x8160b8884e83c7 0xcb67098b9511dd 0xcbe4a2876d11c5))) (q (q (w 0x25e40dfcb6f037d 0xd6617c88ee8673 0x18ac31788bd0672 0x2d940214397805e) (w 0xbc31582c30c0e 0xb0c55a8ae48783 0x150c18d88b4878b 0xbc31780f88793)) (q (w 0xfae17e883487ab 0xfce2a180dd1169 0x3de07780f70085 0xbc31782fd114d) (w 0xf02017c3d50672 0xf5401788350406 0x58c464402f8672 0xeb4531416391b2)))) (q (q (q (w 0xce616487ee8407 0x22421382ef044e 0xf061008635103a 0x2aaa0d0c67d0341) (w 0x34dc486860303fa 0x171c38681d90a82 0x1f2c45343d58c66 0x267220ac8e511de)) (q (w 0x2b63878851015a 0x33469c827114fd 0x1dec2bb882484e3 0x107667683611bae) (w 0x215206fc0df09c9 0x23642a1842f8ca6 0xb044668e51071e 0xff406f84971066))) (q (q (w 0x20cc37d88d30926 0xe6a22fc3cb07a2 0x45427184e50a7e 0x10ba030c40b00c2) (w 0x1ae208ac8cd15da 0xebc1cd81150ca6 0xf2c22f80610752 0x188c37d88d307a2)) (q (w 0x3944419838f11b2 0x357c3ad4061919a 0x22aa08ac7150daa 0x25a1c7ccfb09ae) (w 0x1dd429340978f7e 0xf2e3bd8544875f 0x284a065c5730195 0x8d438d442f86ba))))) (q (q (q (w 0x11ae0d9885288cf 0x2582236c7230b19 0x161452444758c6e 0x12163808e7488f3) (w 0xd4a22bc55308ad 0x187c67c43538eea 0x125638286568927 0x15d2251c76b0b99)) (q (w 0x12b40bd44a5842a 0xa462c2829082f7 0xa3202fc63700bd 0xeb411d428d8e26) (w 0xffe11983fe8477 0x172117c22f04f9 0x18e4089405d80ce 0x44e117828e80cf))) (q (w 0x30405c82730155 0x8be39888c68173 0x9ce494861512c9 0x9f6454801b1775) (w 0x181c0ec8d951011 0x9f446882791522 0x9f6305822f0c2a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,1153027618821611673),(3,445696197244032437878606168093),(4,139104395993295),(5,16979599447),(7,98966516727957),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,15503630505),(16,139101711269940),(17,118757994471557),(18,16979255381),(20,139103590539457),(21,13423386765),(22,896314743211597958),(23,15504023733),(24,604184561721744819536096428096),(25,5111761501465224958596606862622853),(27,123155503644725),(30,6678387956154769383516),(31,1085494518152233129),(32,127007083274372),(33,131951194325124),(34,131956832010345),(36,1085494517279801513),(39,9003096601389706879145),(40,1035941177416278159),(42,67405547439780915565609113),(44,2821372336706375135312968022744369839424962612),(45,1085493417432424617),(46,257522661627167865631523676169),(47,1139543212245459125),(48,32071276608407680632102044160552919092),(50,11946737823),(51,132506520461448),(52,125906229469332),(53,685850821877394178768682688578),(55,9445872508950931742894),(69,1843241),(70,139104395911375),(74,1085494519158989007),(75,131956831748201),(76,77379554490087313092378676),(77,125906699329705),(78,9298244508218461790415),(79,810716109023477812),(81,1139548160047956161),(82,626470505960996874165584461876),(83,38689795687281930464141329),(84,122060220711091),(86,110620845033842073299173446),(87,1139543211641249949),(88,141300197097568),(89,62870636635070971340005509),(90,720662262310903941),(92,515045321926098099812703469702),(94,1085495616791281816),(97,1026913084218613784),(98,1035953270701236276),(99,157908632550740746630493008076852240678984),(101,139103322202328),(102,8892375605650248040624),(103,9335151503865624060082),(104,127008962568373),(107,138548666662977),(111,2353021985120352418747718345891846),(123,1080963426908545158),(124,1376321),(125,968384431541919880),(126,68009493755181374446444679),(127,1085494517548261569),(128,941309501624582152),(130,8412620620102972022836),(131,15503532179),(132,132506789158977),(133,8892344063958235553945),(135,1013416030641660064),(136,160632054641749060741287430213405925392428),(137,152464114477142015958780081212701322723377),(138,67102393305367561158582342),(140,37388553744249386337282521745655758877),(142,16980385985),(150,19608263130768157608194022093646626822),(151,495230422098838128895461662737),(152,1040457421158785193),(153,8892393620597372362928),(154,810736454150004788),(156,16040476847),(159,123158187999285),(160,5192893616968946841751801333088320),(161,66497598579374392717058196),(162,127558852378793),(165,139103322169534),(166,633893310382795268852699832372),(170,139104396026076),(171,119860593524820),(172,109414159106183),(173,6641516992599805034512),(174,8892371100950370828488),(175,968384432145899668),(176,7121298993149788815517),(177,9297969746854648930356),(178,4612194978517769388064),(189,69823768085966836477624372),(195,9445813956108596502734),(199,140753663410348),(201,1153060609002676381),(207,9335133491666540486862),(208,9445872497405053116589),(213,1153060609204142300),(216,72845750562080486868721817),(222,15089819494550180372486),(223,125907034955957),(224,6494042136800291659911),(225,4722803375469108658207),(227,876630),(230,10773132750418941878276),(231,17181687967),(241,105564391800856),(242,3837377671030823395333),(243,596741507091464576815783280772),(245,8264843959344669401113),(247,981897982156111924),(248,9224444012877531635902),(249,262470492295739760873408970758),(250,563017031214735452),(251,12148088967),(257,3984965149814021595209),(258,5829873724570430832665),(262,815247201609703581),(263,11745435807),(265,262473514794756239832910438421),(266,12819341489),(267,968384432145957017),(268,761196308224704645),(270,1067423488820346940),(273,623994625882480176606148657308),(277,132506252222621),(278,8301940156211544694937),(279,7379458821940532805684),(280,727944410248868922977430323240),(283,7342335626572550955106),(285,3837377681477190885412),(286,139103724642493),(287,12483674284),(289,574465840824801729019882274969),(290,174245177189639822946320413744069488508994),(291,563003286044188704),(292,8892344063958369771673),(293,1153027619627016352),(294,1153045212618367133),(301,77380144655273485018759209),(305,12483657775),(308,2271884921785777626877429379833922),(309,343044673555767540237058955404694447521926),(310,557132866590802964610403598400),(312,5192893615759984128665519562154156),(313,1135033563357347945),(314,309520072839546483521494786068),(315,815235655193903188),(316,126459139653737),(318,7379589435129041068084),(320,9224453027224081399967),(322,1135026966690889852),(323,14362001473),(324,117660629925952),(325,132504104624305),(326,468430991934496847),(328,9445804941212290506950),(330,1085491218207908000),(331,344407298648082893743019751250594596388881),(333,102266461036689),(342,9224335917139552092294),(347,1035941177416278183),(348,1012666085185398941849200246788),(350,279808000370424893023302664236),(351,6973670993515756421256),(352,12886376473),(362,454914145604223049),(364,316950432383504056055675256852),(365,9445872513898734067886),(366,103366241058964),(371,54407417951409785621069876),(383,1153027620096778400),(385,12752232635),(387,8892375604550803300525),(389,140752388055195),(390,557132262127893157295816245312),(392,1409193),(393,4722929496600915484731),(395,4722929496600915435549),(396,633900866833313711629301956796),(400,4722929494951647879197),(401,1044962122311327879),(402,1013398437112578076),(403,10884056434532395089986),(404,131956832239721),(406,138554572800129),(407,1080981571199049814),(409,6678405983748827086872),(411,7637744768020833730696),(412,105015374389413),(416,896281203341713490),(418,10201235509),(419,106115557138601),(420,1135012671898681500),(421,12080840769),(423,9224471039423098011795),(425,139104395731113),(426,4722803382066983731231),(428,131954281152553),(429,8744279165676485886020),(433,972883633055670408),(436,684615317376630808),(438,1035953268822188056),(439,127005539819679),(442,1135030266232430796),(446,348489025130934597170422857621378444918953),(450,1040453574210543748),(451,137451705065567),(455,38219868955832237085426758931448889396),(458,80273342496835),(459,127008962420848),(460,1035953273654026336),(461,32039670540121858879045636),(462,1376281),(463,108311694327940),(464,109411205955716),(465,116008275722372),(466,124804368744580),(469,4612154448320548937801),(471,16980238529),(472,127006345175209),(473,1153060608197386433),(474,72544035679055239770800287),(475,1153027618217631889),(480,127007083274393),(481,9445872508950931841197),(482,16376045716),(484,4722929479556673019924),(485,123708951240879),(487,8892375605650314879142),(489,4722803382615934509073),(490,5111763979158766194393977126822057),(492,860287045972762772),(493,784726025329338078242606543564087442943952637209086541856),(494,563003285574426644),(496,1044962122311262409),(497,4722803382616874033183),(501,105563317338153),(502,999917878962151559),(504,1035945575865450695),(505,4722929479556337475609),(506,1035941177416278150),(507,1035945575462789254),(508,1035945575865442438),(511,596757225156450586630701834409),(512,123151745187870),(514,106115355779241),(515,123709555400851),(518,9445872508401847091374),(519,9445872513899338244253),(522,69823657301866269429465128),(523,124809201172684),(526,72543851180098102316384425),(531,15503605929),(533,48665057206249088397066304),(534,139101174309024),(535,12953444521),(536,15053020595190753755202),(538,112709740839044),(540,576529477887762492),(541,113809252466820),(543,950370032562618505),(544,120406322233476),(545,623997346186962259453308027039),(546,5704802357),(548,7084410015749225414812),(549,576514084926234656),(550,576529477485076557),(553,77380587498732843241873444),(555,9445872489157440684189),(559,3651210096585198248157036365275188),(562,1153027620096802976),(563,7121222419309793493125),(564,1126032413497737409),(565,1013428127618572441),(566,140752589643969),(567,35667149065323535231688772),(568,7121298999746992775313),(569,127006345150599),(570,9445818459157327061168),(572,1153040266292764879),(578,576529479028662357),(579,37783470270965980770877486),(580,968387732090126495),(583,4722875442960161013839),(585,454910296508121096),(586,3984965150914137202761),(591,2271892346101135253292025345753104),(593,508960090381033489),(594,9445818460806795747517),(602,4706053881015717925524559109341236),(610,139102583685172),(617,463918595274121235),(622,99516271542300),(626,50583239688212),(630,51682885550102),(631,72846340826350253208010905),(632,9297920205609078169724),(633,1153060608667254972),(648,4280113056093489889316),(649,9335047910077265846336),(653,522469789684899860),(661,1139530566855147724),(662,117657945423925),(664,604184865318429931882050519172),(666,815247201072816281),(667,4722803378768113672224),(672,73753035317191153793925269),(680,131956428775489),(684,138553499295900),(686,563003285440184340),(694,1013431426018943123),(705,1085493418036633764),(707,69521425950599287018160262),(714,6641539518845151330325),(716,1040455223679312073),(720,6678284360168126455881),(738,109413353537668),(740,15436906723),(745,1153027619291373721),(746,3837386689776091471910),(747,9445602257236074406041),(748,4612194982366663966756),(749,1044958823038181577),(750,77380144830927622167199917),(751,125906229428372),(754,1062977070777794724),(756,1044962119895056550),(757,14698602694),(763,8265141262350078754968),(765,38689795687278082173304873),(771,125906229338245),(772,72544330867513709645332678),(777,4353940564784773193801),(787,13429734148748914237484),(801,1049465172316979241),(803,8302030241949530955840),(805,12886147156),(809,123708011520157),(810,139103590424767),(815,563003284634443793),(816,576529478558851149),(818,13429734148748914294828),(820,140754468593854),(827,1474677),(831,77380587377115861690359832),(833,4058752127208505663561),(837,1013416031178530976),(838,1080995317645164711),(847,109955995041822),(849,1080995317645164718),(853,981897982156275784),(854,905311496569036933),(860,810733705034899477),(869,576529479028670524),(870,54432000286740),(871,9445746396616225054880),(876,12953436332),(878,8560320698774204096645),(880,1080990366486569012),(890,1044962122311327951),(892,1080990364607520792),(895,4722929499900859949148),(897,15717068780756244143063044),(918,316950433158352898086532620348),(921,30225949719762040749342724),(922,72543814219048257260617760),(924,1139544861647274177),(925,623995533130310267332199784581),(929,972895731106570438),(931,1376296),(947,4612194980715517452305),(948,8227810860159900065817),(963,1751936540138848260),(965,563003286044024861),(967,4722929499899450531900),(968,1026943871617933408),(969,1376309),(970,131956697530473),(971,945855437886095507),(972,1153054010859184318),(973,1581222),(974,563005484866117705),(975,132504104542368),(976,4722929486155085283388),(977,4722803378768113303581),(978,454910297112125460),(979,20605305834442053353213813935374352428),(980,15053034108739421585474),(981,1080962877890568244),(984,16845881510),(986,3350821),(987,9445872513900344877244),(988,4624936624419614004798504805015688),(989,702645111263600673),(990,1035953271506542656),(992,8191286718314249969809),(993,1842030525603495980),(994,14942340130748496445506),(995,1859774),(996,1080990364875956252),(997,1085494518890610857),(998,12885590069),(1000,1035937877538447412),(1001,15503728812),(1002,77380587588832881859346599),(1003,277331515718200808123054522372),(1004,139104395731133),(1007,139104396042430),(1008,80273342496875),(1009,4722929486155689402448),(1010,8302034753247350628505),(1011,1026900988382969956),(1012,9445858998152788189403),(1013,801697365299486793),(1015,105015844151461),(1016,900800198816596040),(1017,80273342496852),(1019,8818548027131586863177),(1021,1035937875659399192),(1022,864771401797632064),(1025,1134987379439861884),(1027,963850593599782998),(1028,1035908187637710950),(1032,1080990367291875392),(1035,1080969473886789656),(1036,657604719426961424),(1037,900799097895395409),(1038,1044962118485704857),(1041,139103254085719),(1047,1040449724912705683),(1048,1080989267780247616),(1051,1085491220020134095),(1052,684627416702812184),(1059,1004420928095289396),(1060,1153053460902109374),(1064,56631627399206),(1068,98967992303646),(1069,4612194980717128228937),(1076,792726454156722311),(1077,1135030266232406171),(1080,1013428127752855750),(1083,132506722296001),(1084,711649014467035166),(1091,139104194666711),(1092,1013428127148851393),(1095,60480052568102),(1096,4722929499899114987597),(1097,125906229502109),(1098,1008886589873487968),(1101,139104396026044),(1102,8892362091551219982469),(1103,633900866833147069645318258832),(1105,633898146381248673390720958598),(1109,810728206269186100),(1110,1035942826683719814),(1111,3726656680789190877209),(1113,8892235963821739810949),(1114,4722929483406306148372),(1115,70125261608051102956265608),(1117,619040447763005447708058566790),(1122,508946894631018513),(1134,309519165997544756919897989124),(1145,711647912471830561),(1146,4722929492203204681748),(1148,4722929479556337475604),(1149,711652310518341665),(1150,41875631369449486008200264007363903684),(1151,8265145769249180598430),(1152,118211594469535),(1153,67793224213266465923706883321838698527),(1154,139103389237429),(1155,981897982155882520),(1156,38690238436166245865332809),(1157,54708616267050324264034333),(1159,77380144857964065217847501),(1160,125907034874025),(1161,633901773896676373164203933900),(1169,8892344059559786545321),(1170,123709756735703),(1178,8892375584755768672420),(1185,1482924),(1190,981902929958609095),(1191,5192918377280889747319341062717492),(1195,8892344073304956895284),(1196,9445818439365111021747),(1203,64987437519114675711377460),(1204,9003096602489420095684),(1206,7969961829224823554100),(1208,463922444504809545),(1209,463924093772251215),(1210,8449622213886123122823),(1211,99517413433477),(1212,1556661),(1213,8486515698733597663284),(1214,1080962873662447668),(1215,6383316631413488566420),(1216,1080973873812152372),(1217,12953575596),(1220,1153060608667254941),(1221,98963026534452),(1223,4612208489316315996180),(1224,117659824619572),(1225,56826191963905616159858828),(1227,8302012213254752632884),(1229,4503227306983391704624064150904849),(1233,1139543211641372853),(1234,139102986444981),(1235,4722803382616403992601),(1237,999917328870744217),(1238,1360031),(1239,77380144848956865694474416),(1240,139100368904345),(1241,1458335),(1242,8597047484457519939624),(1246,1013428127752511641),(1247,8006751703237483102272),(1249,1153060609204256956),(1250,999917878962102407),(1263,1153060608666992819),(1267,11946762375),(1268,9445818439365111021737),(1269,968384434159108228),(1274,1153027619291390105),(1276,106114214781063),(1282,118761685926047),(1283,8560262140434176327816),(1286,1080989265095893016),(1291,6641553030194527731764),(1293,7895931627206777421888),(1296,4722929483406306213948),(1297,1728678),(1300,1153060608667254963),(1305,77380144848956864553394345),(1310,972888031169290385),(1311,130856783601854),(1312,7969714102104837128325),(1313,140754468847788),(1314,140754468847838),(1319,139100905971886),(1327,139100905914525),(1329,3984965149814021595204),(1330,1126034062429536443),(1335,4280059003001081602077),(1336,436895898602479645),(1337,563007134804648013),(1338,8412616123095850721344),(1339,4722875442960026640416),(1340,633898146676441616215547707565),(1341,9445818464106941382829),(1343,16845750444),(1349,1153027620096827559),(1350,8412616116498780954676),(1351,38690238463189493366759493),(1352,1031423831812808851),(1354,134153036538020),(1355,6641476438213530296372),(1356,1040433780048076967),(1358,972895727750684807),(1363,122609975590942),(1364,106115557138606),(1365,103915996954781),(1366,7084401004151520624668),(1367,4722929496600915632188),(1369,4169419070955336572998),(1370,1098977826827509908),(1371,8560081976655388778629),(1372,6641530481409864146996),(1376,4722803383716251172893),(1377,140753931976897),(1378,140754468847806),(1379,137454927200415),(1380,62870636653085369849487502),(1381,1040437078246555688),(1382,9297861642867715055701),(1391,9445818464106941358256),(1392,927833343063613574),(1394,1458348),(1396,633883637463353124092700229648),(1398,562996688168656916),(1399,66497856833787026402869393),(1403,1013430327178879174),(1404,118761685827731),(1406,77380144848956314797605031),(1407,137454054727873),(1408,869298644079460476),(1409,106115557081245),(1414,2056382),(1416,13356122247),(1419,1085494519158989001),(1420,8486475169637500076200),(1421,126457998540934),(1422,6161744005855139651682),(1427,77380144799408473029337248),(1430,2007230),(1433,1153054008711544992),(1434,127006345150639),(1435,549710364953677121268910669862),(1437,12953469094),(1438,463926292795432998),(1440,9224412490427845296295),(1441,103366240018453),(1442,140754468446389),(1443,1581237),(1445,124807187701924),(1446,1013416031782568096),(1447,126457259827241),(1448,562997787881611284),(1450,1013428124397019272),(1452,124806717800596),(1456,725149915261157468),(1457,131956697014313),(1458,15503605895),(1459,9261364533069014925476),(1461,1031423832416747653),(1462,140754267127919),(1463,1482927),(1464,139105066721452),(1465,4353927054535982620710),(1466,132507124637873),(1467,123709555400914),(1468,576529477954854972),(1471,562996688168853533),(1472,1135011022027219100),(1474,140753461821619),(1478,12080840745),(1479,9298194926832661831741),(1480,9298059818841827450941),(1484,1482911),(1487,9298185943824139460677),(1489,113260906135695),(1490,8486403092793753395252),(1491,9445818463007362384041),(1493,1139510222869659781),(1495,131956697792617),(1497,810733703222796349),(1499,132504104640672),(1501,1026930678283706420),(1502,1135032463845720169),(1503,132506654679176),(1504,1085494515803168934),(1507,54708616267050324733894729),(1508,1098981675319574661),(1509,38690238400132502117908516),(1510,307042983687519092713074475045),(1513,56826191711672146827321412),(1514,118211593625671),(1515,140754468716734),(1517,1080994217999442092),(1518,125359158239364),(1519,125359158239381),(1520,4722803383715445858321),(1522,968373436022988947),(1524,12953469087),(1525,7084238843221471821852),(1526,9002826357370961207429),(1527,522470889196527684),(1529,139102650900639),(1532,981897982156210240),(1540,4612194981816908292169),(1542,4722929486155085381664),(1543,106115489988768),(1544,37783101295547713162223652),(1547,576529479565664348),(1548,4722929490004449828941),(1550,1139544861982597308),(1552,1139543209829458101),(1559,132506050896053),(1560,123708011421849),(1561,1004420927289032734),(1564,4503165387915837660738304701071398),(1566,869298644079050780),(1568,140750441906352),(1569,1135029716073283614),(1570,9445818460808339390640),(1574,141295566585920),(1577,1085494518957662409),(1579,72846340826363998915141768),(1580,108312969494662),(1581,3837359656632179695633),(1583,76171551048213166906933438),(1584,508960090515644448),(1585,134702322122836),(1587,70126110225834137407889544),(1588,138551351058529),(1589,77380144857966262831390865),(1591,1008928926910218396),(1592,1098994319703179412),(1595,4722929486155689402400),(1598,139104395632813),(1599,981902380337037398),(1600,1085494518689226953),(1601,130857119236286),(1603,139104395968693),(1604,522468140417458244),(1605,132506050896044),(1615,132504104681649),(1617,648571678293106761),(1619,1130537659036631188),(1620,38689463587328064641073184),(1621,122060220809287),(1622,869293692451422260),(1626,70125667467949770584162437),(1627,70126110225834137407783044),(1629,70126110225837986101665990),(1630,9445858997602965242062),(1631,9445872508401847353550),(1632,1013431976379072665),(1634,1153058959735111855),(1638,562996688168656921),(1639,73752924623204365970473093),(1640,157909629654286698483545790378371950616637),(1643,1153059506269577376),(1646,85770296369245),(1648,1085494518957547718),(1649,454914145603756037),(1650,1153056210285240527),(1651,1076488417469587590),(1656,1581234),(1657,16980123808),(1659,132506654875825),(1661,69521536635570077950345353),(1663,131404995559591),(1665,140752387981484),(1669,8227824370958781906973),(1670,123709488152729),(1671,9335047902374241239068),(1672,1581203),(1673,4612140928723895689241),(1675,454914145604149268),(1677,77380144799411771564171424),(1680,436895897662758932),(1683,4722875442960160514065),(1684,77380144799411771899830473),(1685,563003286044246048),(1686,8560104498502420471974),(1688,1071978771534889150),(1690,1040449725517078681),(1692,1153058959735447774),(1697,981888633220071579),(1698,1031430430090764457),(1700,1004371442890670112),(1705,118761685926095),(1707,761195758468890769),(1708,4612194978517769330720),(1710,4612122919273994133535),(1716,138003609223383),(1722,9445746396616225120464),(1723,77380144857966262831538351),(1725,9445818460806728720560),(1726,8560081978854747472005),(1728,12752216230),(1729,1013430877135978650),(1730,140751515803838),(1731,1139544861982818492),(1732,8781695141207319584934),(1733,122060489294039),(1734,38689795687281930933903401),(1737,138546787024926),(1738,1044928033289609351),(1743,1153027620231053373),(1745,4612208489316181753924),(1746,14698610903),(1747,123709488251078),(1750,16980492481),(1751,72846340934460285912645768),(1753,72846230253987597116801177),(1754,972888031169290375),(1755,1360019),(1759,972877036053012627),(1760,8818336396986193051784),(1761,4169401057655868620831),(1763,138554572284001),(1764,711654512695975969),(1765,8523413684433733386406),(1766,1080973868241920017),(1772,132506655170758),(1775,1044931881915850887),(1776,7896107245602079424593),(1777,8412679160296561352741),(1778,9298059812248247607377),(1779,32038674249289998237229062),(1780,38689795687281932074819632),(1781,1008926177124515936),(1784,9335047910074916995096),(1785,1564844),(1787,4722803383716251164701),(1788,122060287959187),(1790,12080971928),(1794,1728702),(1800,137454927200428),(1801,138551351058545),(1804,414377899526103069),(1805,16980361409),(1810,132506655170726),(1813,1139536064949289024),(1815,134705074331846),(1818,108308070047764),(1821,8117378108542367334452),(1822,7121258459652959666300),(1825,112163609419925),(1830,720662262310830213),(1832,1843368),(1835,65289336770480575704268934),(1838,7342313103625336520777),(1839,122060287959206),(1840,1153058959735447742),(1844,140754267390145),(1846,105565263495198),(1847,1482918),(1857,1157531219186810932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc00d803f12f9 0xc42147c27d07e2 0x10921f8c10503aa 0x4140f784ad0772) (w 0x1434044860b0ae6 0x3944179857b051e 0x10a082c4e70002 0x2a44017860704d6)) (q (w 0x7dc116850d0112 0x32dc1e083f88953 0x12b465a44ab8112 0x7dc25484ab0022) (w 0x41428680890ae6 0xbcc2bd828f0c16 0x139c00080251ca2 0xfe45df8a0c820b))) (q (q (w 0x281c2128b110772 0x1241b6428f8c16 0x12620883b9141a 0x12420d804107f1) (w 0x12b414780750102 0x39443058573120e 0x139c1a582c305f6 0x106082857b0002)) (q (w 0xbc0ec85830df1 0x33415381448093 0x241c0248a0d06da 0x182c02085a50ae6) (w 0x15ec17d8e510002 0x210a020c1050696 0x188c30f8845072e 0x104024c83b0c2a)))) (q (q (q (w 0xbec00081050696 0xbec024834a8083 0x75c58887e68093 0x9e4161881d020e) (w 0x8bc30f860b1776 0x34401f88d680eb 0x23440ec8d94807f 0x188c03a803f07ee)) (q (w 0x9f4305822f0c2a 0x220a01fc2f30092 0x2572024c8850c1a 0x9aa03ac9650c1a) (w 0x314194822d03ee 0x224179860b0782 0x94728803f0a1a 0xe82068c4e70002))) (q (q (w 0x181c54881d91b2a 0x22403386e0820b 0x36541248042845b 0x181c54881d9020a) (w 0x8b41f8881c845f 0xbcc30580d1045e 0x139c0008e51007e 0x340c3378a3281a3)) (q (w 0x1be425c8e510eee 0xb0c17d860b005e 0x1f2c1b6422d8696 0xfc068822d141a) (w 0x427382fb0082 0x1014696403f9ca2 0x8041d883571306 0x94404d88308083))))) (q (q (q (q (w 0x19bc0a040d1854e 0x23a43de87770c2a 0x3441108acb1022 0x182c4bc8df303a2) (w 0xd84068ce510116 0x3320a0c001007e 0xd1c491422d8972 0x50402089110652)) (q (w 0x3944000860b01a2 0x2bb441540d1807e 0x9442686530d72 0x50672880d10996) (w 0x50417b865302c5 0x5060688e51004a 0x3440a082c11069 0xfa462c40d1807e))) (q (q (w 0x187c18688df04da 0x239c40e81070d4a 0x50630587bd1062 0x51640e81d50289) (w 0x4a40d380fd04d5 0x237c4df826d0822 0x23a43528615061a 0x163c0a081451022)) (q (w 0x4305802509ce 0x3f601f80d11ca2 0x504117810504f9 0x407e82cf0c16) (w 0xfe068803f1ca2 0x3f6044850d0251 0x2072082ce510366 0x129c1ff823f04aa)))) (q (q (q (w 0xe441c984a50602 0x9e45d787830562 0x394430581b3020a 0x754121805a820b) (w 0xe4c25284b31306 0x6cc3c182b10722 0x4160828e510c16 0x41402282010f35)) (q (w 0xfc0d980fd1ca2 0x42738e5101a2 0x22fc312896e807f 0x25bc308896481a3) (w 0x351454c893481fb 0x4162e3830703b2 0x137c2708c170425 0x5161dc89688283))) (q (q (w 0x10e42428cd11911 0x1bec26584290a66 0x1ddc39187e882c7 0x8be6f98d808427) (w 0x90e33782a7135d 0x12140b185cf1911 0x58e37d80010a66 0x9ae4ae8621117d)) (q (w 0x1b9c53f826f0c05 0x217430a886684db 0x24a4311896e84df 0xa3e008804284fb) (w 0x1c3409881d90a61 0x18a445f430d8b8e 0xbc46343579252 0x18a401788a48727)))))) (q (q (q (q (q (w 0x1adc11443938726 0xc341ea85e3004e 0x171c386813103b2 0xe8c2804027820a) (w 0x146439741058742 0x124429b41318e2e 0xe5e0098586861b 0x238a1eac98305d1)) (q (w 0x27a21f4c8e1007e 0x24c21f8c7791306 0x8fa1fbc93f004a 0xffe37782c9009e) (w 0x140c5638cff00c9 0x26ac28586e90de2 0x51414240658b12 0x102a0a2c6df0e46))) (q (q (w 0x12cc1424405973e 0x106c22e8cba8823 0x182c02080748837 0x10a60408d7c8083) (w 0x23c446c89110081 0xbf417d82f70e8e 0x3b440140418002 0xc42252c1f701ea)) (q (w 0x200c6ca8ddf049e 0x9cc27780fc8953 0x1d207ec60b103a 0x74c0ea84a9020e) (w 0x4188860b01fa 0x2a2a020c041109a 0x51456340759702 0x13ac2af8567111a)))) (q (q (q (w 0x171c6ec83e1078e 0xd5c30b89650d1e 0x10445f80d104d6 0x132c38880010c16) (w 0x22da020c03f12a6 0x335c15d40fd8772 0xe441c68251113e 0x1de4622410786c2)) (q (w 0x13542c08504828b 0x10462989468577 0x171c1ab80d11272 0x9ac45f861712ca) (w 0x251c020893881a3 0xd5e5db8dc684d7 0x2d944b2870f0259 0x129440180d1006a))) (q (q (w 0xf145f680d501da 0xbb40f68ae512d6 0x1712068c2c31272 0x4b616180f501da) (w 0x29dc10187a70b3d 0x2ef42cd85630ad2 0x2454068870d12ba 0x364c0bc8ae50482)) (q (w 0xb0c49c88f1059e 0xf6407c40d187f6 0xbac29d886f01e6 0x57a101c9390586) (w 0x24e40208947094a 0x34449480f902bf 0x9ca068c8f10406 0x182c13e8bbd004e))))) (q (q (q (q (w 0x80e63480d0804f 0x3182139c6df194d 0xddc61e8c4d02de 0x157c2bb89530406) (w 0x57c49487550eb6 0x9f649c8041128e 0x49a254c6e318e1 0x14a409b44ab89e2)) (q (w 0x36fc27f8305028e 0x251c50284ab0f2e 0x12a416e89390082 0xc161ab8c68828f) (w 0x5bc4148d571119 0x14ec24b859f0306 0xddc1258c3d189a 0x24e40af892901a2))) (q (q (w 0x2a44202424b860a 0x15c04184f11bca 0x24e40af8929004e 0x37943d1886e860b) (w 0x5a46ab819106af 0xe0c6e0827c8323 0x22341018b0106fe 0x9cc49c815f0322)) (q (w 0x22320c8c2dd0496 0xdfc0cc869704fa 0x6446348dc71602 0x14244a9824b023e) (w 0x251c16e8273028e 0xd5a0a3c9390082 0x3440b481af034a 0x27a2068c93902be)))) (q (q (q (w 0x322c4c1857f1a86 0x31a46e38199034a 0x1e5c0e880d10eba 0x51c0eb880309ae) (w 0x34649c8041128e 0x34606883050241 0x3444a9850916ed 0x51c0eb880309ae)) (q (w 0x34649c8041128e 0x80c11d81a51599 0x6440e281d912ba 0x4840af8929004e) (w 0x1c4093850912a6 0x24e4020894701a2 0x76411d895c828f 0x70471e4191838a))) (q (q (w 0xac4437853b0322 0x51c6348dc7034a 0x49c090850912a6 0x251c01380d100e2) (w 0x57c49489390082 0x133c0f94027894a 0x34627284e1099a 0x101a0a3c50b1b69)) (q (w 0x9c07c415f8a12 0xe6a013cb4711e2 0xeb427287a508aa 0x70667f81f08323) (w 0x18f4452825b1191 0x367c39741f18f06 0x1bdc1b087570e2a 0x235c15a87790ec2))))))) (q (q (q (q (q (q (w 0x92e0b7859e8407 0x1b2c2438569091d 0x5dc2cf427d8e5e 0xe1c35742b5893a) (w 0x56c07d43058b2e 0x231c0b9883301f7 0x3ec463415b82d2 0x255c53d827081f7)) (q (w 0x1ddc34782130eb2 0x57c1d1896c84e3 0x92446583b907ce 0x1434452803f0362) (w 0x31430b889d1192 0x9c446887d112f6 0x42c72841b18c16 0x2494082855b0776))) (q (q (w 0x8425c85b7138a 0x15dc04c81a702be 0x189a085c777132e 0x1b2c3c382410fea) (w 0x36400f818f006a 0x2de41fa82d51442 0x2ecc3b18119116a 0x230c219854d11b2)) (q (w 0x231c42a87770d4a 0xfb40f740d98a5e 0xfd457b4119924a 0x24111424983de) (w 0x69c08c8249087a 0x2322004c7770132 0x394446688c710b6 0x6bc51e41198416)))) (q (q (q (w 0x26ac1f28b1a8447 0x167c2af899b138a 0x88c409849d0b2e 0x232429c89910a16) (w 0x1dac6fe861d0232 0x23041058e51119a 0x2314463411985f2 0x6bc67942238042)) (q (w 0x23241d682231026 0x46446c8021118e 0x82c6fe82f91182 0x236468684c48233) (w 0x9266ae88728447 0x13fa138c5771321 0x21472b43578dc6 0x32d21bfc50307ce))) (q (q (w 0xf9c4a688ab095e 0x140c6c584d7087e 0x10cc1ba438789fe 0xe6e5ea859a86eb) (w 0x1fe421886650909 0xffe37283fe87db 0x141c0bd8af90969 0x101610388aa82f7)) (q (w 0x101e31781d51039 0x74c1278ddf1155 0x1d44282443f903a 0xfbc242c60908ab) (w 0x26040e988ab1322 0x29da243c4070782 0x1e1446687450a5e 0x397c3a981750a12))))) (q (q (q (q (w 0x94412980551026 0x22ac03e821f054a 0x1bac24285f907de 0x235c3b689ad10e6) (w 0xf04463879b1182 0x2f04243843f080e 0xbb437286ef0596 0xc4410082ef1446)) (q (w 0x20c14d821e80ab 0x131446c87671026 0x101c467848700aa 0xbbc18883c1118e) (w 0x1bbc3cd88c11446 0x2f0446b82c90596 0x23041a5820105da 0x264202ac2010f36))) (q (q (w 0xa6e02a88a50c42 0x26421f7c77b08d9 0x243c0f744078f56 0x10fe34782130eee) (w 0x121e11f8a7f14c9 0x1d6c06387151121 0x14e4275855f0aca 0x23343b188c90996)) (q (w 0x21dc21f83c71182 0xf84203868f1bb2 0x15446983fb0c5a 0x236437b88cb0e22) (w 0xa6c46785c7098a 0x31c1c98990818f 0x31e02a829b119e 0x1d642bb87611199)))) (q (q (q (w 0x1da4419429b8eba 0x1bb446688c11a6a 0x18c4629857710ee 0x8446c88c91902) (w 0x5940ad88728727 0x107c0f7848b0576 0x128c409807b01fa 0xef401088d91066)) (q (w 0x5ec46685c707c2 0x229408c88cf0c5a 0x231c1f2800d00aa 0x142c37188fc80f7) (w 0x18b42e383e51a6a 0x5ec466853900f6 0x464467862d077a 0xf9446c839311ae))) (q (q (w 0x15445288c70042 0x229203dc8c9001a 0x141207ec055171a 0x333c423415b9682) (w 0x1bac37281e102b6 0x33c4702879b0fa6 0x235c08c88cf0b8e 0x4660638055114a)) (q (w 0x16242ce817910e5 0x1c743c2415b8abe 0x1a140ad88490eb6 0x163c3b584971b1a) (w 0x31c46b807b0c52 0x15445281191182 0x1d6c2ff82f08233 0x34345bb86e90de2)))))) (q (q (q (q (q (w 0x46446689970aee 0x31c03d862901fa 0x1d6a03dc055114a 0x1ec34780fd961a) (w 0x5963bc825a8233 0x21cc0b28d5d1181 0x157c2bb8589119a 0x1ec3ef88d90232)) (q (w 0x31c02a88a51192 0x162412488cc80f7 0x3f408cc55f0aee 0x1f7c0b288d91182) (w 0x31c02a88a50d1e 0x1d6c34285fa81fb 0x1e14010871d118e 0x23043b682930b1e))) (q (q (w 0x265c5c6417b91ae 0xe14424817b119a 0x22943d580c700f6 0x23620bdc0fd00aa) (w 0x318446380210232 0x1624466887302f2 0x23040bd855f0aee 0x31e07e88d7018e)) (q (w 0x33c43cd82cb0809 0x1ee46480c700f6 0xd8446082f91149 0xd2a02ac05500f6) (w 0x131404687d1014a 0x235c46c88cd0042 0x1543b687630ede 0x2406c85b680f7)))) (q (q (q (w 0x2640858957034e 0xd2c28481b1124a 0x262bb80550eee 0x23340108d5d11b1) (w 0x4241c340998012 0xd2c28580990abe 0x22ac0ff81e68133 0x48406080eb0122)) (q (w 0x4d415980830166 0x204c245834b01f2 0x2b045f0859d10aa 0x233404c88c702f2) (w 0x16a052c07b0012 0x345c27288cf074e 0x8ec03388ce80b7 0x4d442a80e3039a))) (q (q (w 0x20c02d80d50242 0x90424c85911026 0x2bc42a405b8622 0x14bc29c853b11b2) (w 0x3e4188805b0b3e 0x16e03d834b05f2 0x38ec04683ad00b1 0x1bec297853911b2)) (q (w 0x16c05240598d4a 0xc340e184310f6a 0x26446387d106aa 0x234c00488cd02f2) (w 0x2603d80551186 0x104466853907c5 0x2446584c5007e 0x142c1bf400980f6))))) (q (q (q (q (w 0x204c24b88c70696 0x5e429c82b50b3e 0x235c00388551322 0x2403d80550dc2) (w 0x69c284802280b7 0x343427f86f10b8a 0x23341a5850902be 0x21544c8811900b6)) (q (w 0x2437088d7000e 0x12040cf400780aa 0x236402a88870446 0xd0c33c8d8680b7) (w 0x91438486851c22 0x230c2018ab3151a 0x235c24b815b0e3a 0x1543708991119a))) (q (q (w 0x1ec46c8021118e 0x97c0d1814e80cf 0xa5c09d8d871026 0x38441a8836b0686) (w 0x1c7402a86e10eb6 0x231c24b859f0a5e 0x233403d88d70042 0x2643a582ea8133)) (q (w 0x1b8c37884d70356 0x19c1e385eb0a0a 0x70c186835502a6 0x125c2cf852f02b6) (w 0x16c466817911ae 0x154370899100f6 0x236401088c70012 0x125c2cf8ab9000e)))) (q (q (q (w 0x235c02d88cd02f2 0x15400486e11322 0x1c46c8021118e 0xa02003c34b00f6) (w 0x26f42bc819b0dd2 0x204a004c0550d4a 0x2b1c0cb8685014e 0x8438e88c70502)) (q (w 0xdcc2c488490f0a 0x1a9430889910012 0x1ec1bb805511a2 0x167a004c00710e6) (w 0x16e0b48197152e 0xfd428286f11365 0x34c2033c5890d2a 0x284033848907ea))) (q (q (w 0x16c0b383d31026 0xdcc00488d700b2 0xfec00388730b12 0x53202cc07b00aa) (w 0x16e2c487770a12 0x142c032863d070d 0x16c4668059118e 0x235c00388730b12)) (q (w 0x216202cc9910012 0x314452820f07fe 0x2446b80590c2e 0x1c439805511a2) (w 0x99c2fa40078696 0x1c464400984ca 0x17540f6879a800f 0x15446888c70fa2)))))))) (q (q (q (q (q (q (q (w 0x127a02cc0071182 0x25cc0bb8163089a 0x132c63b86110b2e 0x234c46489910a72) (w 0x131446c85671186 0x234402c83fb09ce 0x3a0a02cc56700aa 0x1e7c452405b892e)) (q (w 0xad40b288d680cb 0x845f088c680cf 0x1ee00388d9013e 0xad4033806511ad) (w 0x2304464807b0a72 0x37a446e4065800e 0x1a24132801f0d96 0x288461c827d116a))) (q (q (w 0x303c46b86e1061e 0x234446182af0f3e 0x194409867700aa 0x15a42af88c90a72) (w 0x1c46083610ac6 0x13fc37581c08133 0x3814678879b0a0a 0x232c2af809906c2)) (q (w 0x26600388c100b2 0x215407d805b076d 0x165c0b9816f1066 0x14e403288130b36) (w 0x230402c88cb1192 0x230202dc099000e 0x16c46c800719e6 0x1c04f859a80b7)))) (q (q (q (w 0x2d82032c05b02d2 0x6a442a80998a76 0x1c46088c900b6 0x184435383da813f) (w 0x1b6c226872b093e 0x234c173859f0dae 0x154468870f1186 0x1940d781690cee)) (q (w 0x204c0d488550a76 0x230402c88c900b6 0x1662b18569000e 0x1642cf84970405) (w 0x14ec03281690abe 0x16c40981a910aa 0x27c00388c11192 0x253c73440599026))) (q (q (w 0x2294463863d0ef2 0x122c24c855f11ae 0x167c2cd82b500ce 0x5a402c807b0a72) (w 0x1c46088c900b6 0xac432c813280b3 0xb9c36b8dfd0e56 0x167c24586f71192)) (q (w 0x14f425188d702d2 0x65442a802111b2 0x67440981991066 0x1c460805910e6) (w 0x14f425188d7017a 0x664419802111b2 0x65442a819d1026 0x1c460805910e6))))) (q (q (q (q (w 0x6544098855025e 0x1c4608169033a 0x26aa010c05910e6 0x594452405b9c0a) (w 0x19646b88c90f3e 0x19e01080071182 0x1bac14085891321 0x1844352802119e2)) (q (w 0x230402a88d100ce 0x8602c8873000e 0x260c21783ff05d5 0x1e0c30587d10486) (w 0x229406280071182 0x16602a88d10c2e 0x19e01088cd1316 0x7bc33a81f10d91))) (q (q (w 0x63c1b087590d2a 0x2bfc3928c9f0aee 0x11b44ab80671196 0x233400388c10f06) (w 0x344c467407b8042 0x2294126804f10aa 0x1e0c08e88d904b6 0x231c46480071182)) (q (w 0x63c4b3883300f6 0x15dc36f86e712ae 0x19c4658aff08da 0x230401088cd0f06) (w 0x40c2764067800e 0x15f44658873174a 0xe3a03dc55f0aee 0x285c54e81290046)))) (q (q (q (w 0x844668007132e 0x15403386e11322 0x126c0308408813f 0x23340da881300c6) (w 0x235c00388c10042 0x231c46480670dc2 0x27c419805511a2 0xc5c266811080c3)) (q (w 0x150c57686cd0642 0x1c3c46188550d72 0x1d62050c6f71212 0x1a141b0877b00f6) (w 0x8446680071182 0x1ee04f883300aa 0x1dec32983b7020d 0x47446c80a1014b))) (q (q (w 0x1c4608021119a 0x232403386e111ae 0x27c02a88d1118e 0x1845a640a180c2) (w 0x28422f86af0506 0x1c4608021119a 0x234446388c9013e 0x19c37088d700f6)) (q (w 0x1c460836100aa 0x1bac1ef841c80c3 0x394403dcaff1112 0x844668991013f) (w 0x19c37080071182 0x2322010c06100aa 0x192030c8a502ca 0x8408e88d90ebe)))))) (q (q (q (q (q (w 0x2642032c0071182 0x168c2d78e691ad2 0x235c3ae805900ca 0x230408e88d90ebe) (w 0x233a032c021000e 0x2cec02781ed111e 0x1b7c37386eb14fe 0x264414d8aff0d0a)) (q (w 0x1641b0805511a2 0x235c1588c411702 0x8446c875d0ebe 0x1c460811d035a) (w 0x23643af88d700c2 0x8400388c1023a 0x13c13885ba809f 0x11b402c895700ca))) (q (q (w 0x47446c875f11ae 0x843ae80071182 0x1d843b58cac809f 0x2304010804f119a) (w 0x18cc0a24007800e 0xd9c24440218562 0x15621e8186809f 0x24ea028c48300a1)) (q (w 0x4741974059823a 0x1dac49d875f128e 0x14b40034061928a 0x19e14388e280cb) (w 0x2edc00340a1823a 0x1843cf8e50814f 0x2844a3876311c6 0xe4414582ea80c3)))) (q (q (q (w 0x2be55480068143 0x251a059c2f7000d 0x1dbc3b088e319e6 0x24fa030c0611276) (w 0x1f7c6f187d908a6 0x2694003836106a6 0x2f63ae8155127a 0x37f2062c0e51a2d)) (q (w 0x386c47f819912f2 0x2f41b08353075e 0x16205ec061023a 0x16605e89450ed6) (w 0xac4620834700c9 0x1d7c4a2875d1ca2 0x1d8449d83771436 0x1860308059128e))) (q (q (w 0x19a032c2fd1161 0xcd4003406180c2 0x2f62278a8e80cf 0xf12063c53b1271) (w 0xf043ca40d98dc6 0x15fc02a40e38652 0x1c1c070898e81f3 0x3f6012893681f7)) (q (w 0x40e4a2803f126d 0x1a083c4510fad 0x42e3c98109968e 0x1d746e383611589) (w 0x354c2af86a31582 0x21b44a881691356 0xf04217850b034a 0x4443788cf08223))))) (q (q (q (q (w 0x1046e38c768223 0x4444a280fd0ace 0x44649b816912a2 0x44408cc2f71095) (w 0x42e49381090216 0xb2c41784d71631 0x51c10b80230086 0x81c04b41118a16)) (q (w 0x21b4356804303fe 0x251400084cb14e2 0x1e6c16589370222 0x249c17b884b19e2) (w 0x25e084810b12a2 0x1cea085c2cb1365 0x27e40858043165a 0x182c07e835f0f8e))) (q (q (w 0x251449b800101c6 0x1c3c981990222 0x2d1c05940e3968e 0x222c071884b0167) (w 0x40a04bc927012e 0x249c04b8e5100f6 0x25e2bb818e80f7 0x25e417780750db1)) (q (w 0x256417540759306 0x1c44387893e81c7 0x40e15585dc81fb 0x42e430803f10bd) (w 0x4be63f803f02ad 0x1e0c1b0846d0f32 0x90c04b413580f6 0x51e728863d0f06)))) (q (q (q (w 0x51c65d846d1299 0x12e43c18e510c7a 0x24944a641478a0e 0x4d20a6c50715f2) (w 0x24c209ac07b028e 0x1a0a3c93f007e 0x40c188414f985e 0x4d472887830c7a)) (q (w 0x35a457f413580f6 0x246401f891b0aee 0xa542d38c2e82af 0x55c41d82f7000e) (w 0x33ea0abc13500f6 0x135c6db84b315fa 0x41435582ab04ba 0x8c094892500ea))) (q (q (w 0x142454e8b271666 0x246c0ab81b30456 0x1e0c09a8919007e 0x22d2011c07b023a) (w 0xbdc41d4075863e 0x55e013884c826b 0x1620adc0011259 0x208c49d40598016)) (q (w 0x2960d680a482cb 0x59e42f802510c1 0x420bdc35d1669 0x1020c3c54f0a92) (w 0x5220cbc02507ba 0xc3c3d0414990d6 0x67629c8bd30337 0x61e0c3856d0741))))))) (q (q (q (q (q (q (w 0x6b600b8015051d 0x6c6470802511c5 0x9d42ec830f1685 0x186c1d687050e5a) (w 0x1a6c2c28a44836b 0x79e6e688268383 0x7be2a585530359 0x156a0f8c4ad0359)) (q (w 0x10cc2db85bd034e 0x132c6d14203887a 0x1d0c2408a44840f 0x173c0a0420f8b0a) (w 0x50626588910e56 0x1f0210bcbc9000d 0x18c46c442238b16 0x2dc02688ac8487))) (q (q (w 0x13602880911592 0x1d52028c6310459 0x1a116c6971aee 0xb1c00340f381e6) (w 0x92636f8b66848b 0x11e2126c77f0785 0x1a12dc46b0ef6 0x774003425f867a)) (q (w 0x7460e8800683bb 0x1a132c2df000d 0x25dc003426785c6 0x9d64bc800684e3) (w 0x1a13ec2e1000d 0xb94003428b8662 0xa4e16e8006851f 0x1a14ac993000d)))) (q (q (q (w 0x3b400340ef81de 0x3d607a800681db 0x1a14bc70b000d 0x75c003429b8e1a) (w 0xaee161800683af 0x1a161c2cf0699 0xcac00342c5858a 0x7660ec8006858f)) (q (w 0x7a20efc1df000d 0xb3c1a441e9859e 0xb7e19f800685bb 0x1a170ca95000d) (w 0x2aac00342e3955a 0xb9e5cc800685cb 0x1a186cab5000d 0x2d140034311949e))) (q (q (w 0xcae4a180068643 0x1a197cb6f000d 0x2d2c003433196d6 0xcf65ac8006866b) (w 0x1a19fc2cf1701 0x318c00343439756 0xd2e64380068693 0x1a1a6cc7d000d)) (q (w 0x269400343539346 0xd7e574800686bb 0x1a1bfcc21000d 0x2f9400343859126) (w 0x9de13b8006870f 0x1a1c7cbed000d 0x1a400343938f2e 0xede2ef800680d3))))) (q (q (q (q (w 0x3a1e0cbc7000d 0x1684003400f859e 0xf4e5b880068787 0x1a1edc9b1000d) (w 0xf400343dd9cde 0xf7e7368006807b 0x1a1f2c2cf0b29 0xccc0034347868e)) (q (w 0x6e00d80068667 0x1a106c20d000d 0x1a2c003409b8136 0x50e0a1800687ff) (w 0x1a1ecc3d9000d 0x14d4003440589ba 0xc60188006880f 0xb0220ec6dd000d))) (q (q (w 0x17c00342c1859e 0xb3e167844880bf 0x1a1d8c3b1000d 0xb6c003406f80de) (w 0x7de0fb800685b7 0x1a217c905000d 0xf1400341bf837e 0xc1e1838006878b)) (q (w 0x1a07bc0f7000d 0x9c003402f805e 0x9ce1398006804f 0x1a096c12d000d) (w 0x55c00344319216 0x36606c800682af 0x1a0cec19d000d 0x14246d24007836a)))) (q (q (q (w 0x10fe18788b4836b 0x11260d9852d0211 0x1d21ffce5107fe 0xdf416140758a86) (w 0x1e7c17f8391067e 0x1dec618810f06c2 0x112408e83ff0a5a 0xb0e49d810f9ca2)) (q (w 0xbfe3018adf082d 0x8320f8c4a103e1 0xa3a1bec2e515de 0x152162c2c5058e) (w 0x16f468d81f10b32 0xcf42f340558aee 0xcf603d88ee858f 0xffe2a3854d1299))) (q (q (w 0x1d6a20bc9711231 0x1d4a1c0c7530702 0x102224c7230afe 0xb0400d4041804a) (w 0x13fa227c2fd114e 0x1284101445181b2 0x10f42ad86ce88a7 0x11643f2445f8866)) (q (w 0x1782235c57708d6 0xee61dc866d0c6e 0x48e039850b0245 0x11b615887791881) (w 0xe2a241c5390585 0x2182150c7790542 0x238c0d28a1b0cbe 0x2b1410a86c08913)))))) (q (q (q (q (q (w 0x126e6f0859e891f 0x6fe15d81bf05d5 0x127e31e82f51161 0x1f644a38d490585) (w 0x1c8c0818c7e8943 0x35ec2508e69031e 0x14f448d8109093e 0xe0c3ec89470912)) (q (w 0x5a44a282c30ef2 0x6bc40f81a510c2 0x1de41b080e311c6 0xd8405088e3128a) (w 0x2864a288e30ef2 0x1960508065107d 0x19423682f7068d 0x28441f894511c6))) (q (q (w 0x1c8c1dc8dea80cb 0x77c2f240a18dce 0x8742f241038cde 0x78e1ce81e2843b) (w 0x3312161c6f70e55 0x260c3aa43478ef2 0xe763bb87988707 0x379a1dcc1f10b6d)) (q (w 0x125c3f1446d808e 0x127e28484fe8913 0xea61d484910805 0x522250c4d70a09) (w 0x5262ac802b08ba 0xa464a686950521 0xee222ec5770695 0x141c2bb87730196)))) (q (q (q (w 0x15dc4c18bd68197 0x11c24943b98f02 0x1a6c20640398072 0x11e5218df30d42) (w 0x124e39f8bdb0e81 0xa1c361841915f1 0x2dcc00083c70d0a 0x20e4422836d10a2)) (q (w 0x8a40f681ff0402 0x74415384290442 0x106631e884305e6 0x74441c83d3069d) (w 0x26c17082170b92 0x279c21382970622 0x213210bc32f0576 0xc6c2a180d5116a))) (q (q (w 0x279c1e28333107a 0x85c42687630576 0xd3e41a81e305e6 0xf2606a83c90665) (w 0x20ea1e9c76305e6 0x97441584310832 0x8fc0e8829305ca 0x210c1e983930612)) (q (w 0x135c1a7829b107a 0x279c21388450e1e 0x1d8c19782bb05d6 0x78c1798217109a) (w 0x22cc41d425d906a 0x854415823f0862 0xa4a180c2e50602 0x1d8c42183010792))))) (q (q (q (q (w 0x85455b430183ae 0xc0404d80690c72 0x97441c81d7107a 0xbac1978217109a) (w 0xbcc15d81e313ce 0x263c420425d906a 0x20f437d8041007e 0xc06179806901aa)) (q (w 0xc041b680011079 0x78c213825d107e 0x97641a82f30576 0xa1c47c82171099) (w 0x109c18786f90002 0x205c15d81e30136 0xccc06a883d04ba 0x1b2a180c83505e6))) (q (q (w 0xd3e32d831b0a86 0x41438217109a 0xccc1808843141a 0x212c41a82f303c6) (w 0xc0641e825d102e 0xdb637c802f1419 0x7e4172834f1055 0x302441d8081057e)) (q (w 0x75c1a18293109a 0xafe03488430576 0x10dc07c814d0f09 0x20ec4d983d9026e) (w 0xe4c42683091812 0x20e410b82eb09ae 0x210c00d8845057e 0xa1c4f3830100d2)))) (q (q (q (w 0xaec0f1883d0002 0x9741b688171096 0x20ea034c83505e6 0x1d1a0a6c83d0912) (w 0xc3c19a409b8136 0x85e1b0806883c7 0x1c0a15fc60f0929 0x102c201801d0076)) (q (w 0xee53f8304803b 0x2104141829f0552 0x212c1b080a50712 0x14ec415429f8352) (w 0x6a60b481a90b3e 0x1ce41d981ef18dd 0x1d7438488ef0146 0x3374063886e8147))) (q (q (w 0x7be70c886c818f 0x3032180ce350bc9 0x5240a841838306 0x23942bb84148293) (w 0xc1608488e282a3 0x307219ac2290e8d 0xa5c033835d08c6 0x7660ec87468687)) (q (w 0x916076824504cd 0x2a9a068c48d01a1 0x157c3b0859b02de 0x6bc651859e869f) (w 0x79a1aec76102d2 0x36428241e79036 0x3400982bb0b8a 0x81e103804081b3))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c3f986210001 0xe4e312815a86db 0xece496856710f9 0x20821e4c6250001) (w 0x3724440886302d6 0xf4e30b800082d7 0x1d1a201c6110001 0x1ee42df407180e2)) (q (w 0x11f405544158a1a 0x8cc15484670182 0x1b2a03bc077035e 0x1d1a055c31f0a7a) (w 0x11dc36340c1844a 0x3764347815d19ee 0x1b120aec62b0ef2 0x1b9c23441af88b2))) (q (q (w 0x116c6f585850dea 0x33dc5d380210c66 0x8634787790892 0x1e4c1c5817b015d) (w 0x8467b87550dd6 0x861b0868f0ef2 0x18ac0ae83e10141 0x1d5437386df0042)) (q (w 0x2863bc868f06c2 0x2b7c0a28d851bd5 0xd843aa872319ee 0x56a0aec7790d1e) (w 0x8449d80a10f22 0x1afa010c15d0c66 0x142412d40a188b2 0x55c47c833282bb)))) (q (q (q (w 0x97c195417b81aa 0x21ec2858124844b 0x12400083c310fe 0x9f414d887d1106) (w 0x3cc17382bb044a 0x89620283db02ae 0x5e411282e711f5 0x2102112c169030a)) (q (w 0x9d212dc2251ca2 0x97e415833307b2 0x37cc15281d110d1 0x97c0ff806d05d2) (w 0x5b40ba880b04b6 0x96e15d82e7105a 0x218c0008b5510c1 0x2d5443f425f90be))) (q (q (w 0x5b4440887d0002 0x8a4203860b04be 0x5a411982a503a2 0xb9c112832b0106) (w 0x3d410c422984b6 0x5d443c421982d2 0x42c287425f9032 0x484092808907b2)) (q (w 0x14240b5427d84ea 0x3b409283d904fa 0x5a410c825f04ea 0x203a0b5c1f705ce) (w 0x8a40b5818102da 0x21f20b5c25b05ce 0x34340c0c87f007e 0xcbc1ee820900a6))))) (q (q (q (q (w 0x8940b6888105ce 0x7de0b5825b05ce 0x3cc4318d0d0215 0x82402580530242) (w 0x5ac0fb832f07ba 0x14e0b4822504b6 0x14c0be81710809 0x9c4077887882d7)) (q (w 0xbb419583d903fe 0x5ac72882751366 0x100402981710576 0x14e02981710316) (w 0x14c1b983b11ca1 0x5f40b6882c82d7 0x5f4102882a82fb 0x22040b8884082fb))) (q (q (w 0x5e4427417191f6 0x5b44314179830a 0x21020bcc1790802 0x5f40b587bb03d6) (w 0x14c00d8e5082d7 0x20fc36f844282fb 0x20f40ee8001051e 0xdf414a8df11072)) (q (w 0x63440582230122 0xddc42083330186 0x5c41068169027a 0x11cc1b782fd05ca) (w 0x5ac0be817106e6 0x6c3a3802f0576 0x5d420040c380a6 0x116456488f31042)))) (q (q (q (w 0xdd42928ba30aaa 0x101c0a187ef12fe 0x5a40bc83db01e6 0xf7419782e70036) (w 0x30c195823504ea 0x33942b6413d80a6 0x25fc2a485ad0276 0x101c0a183c5024a)) (q (w 0xcbc173801b01e6 0x60209dc32b046a 0x494284810b02da 0x30c09e813b05ce) (w 0x21e2085c16900a6 0x3d4076801902da 0x2d9409e813b0216 0xaec02980c305ce))) (q (q (w 0x964170405382d2 0x52c6f983211386 0x1d1a061c2970ee6 0x42e17e801b8036) (w 0x6b2092c71d0f6d 0x102209dc57f0b0a 0x133c0f9811707a2 0x1384272851b0c26)) (q (w 0x1c3c37d86230d9a 0x4f63bb8d74822f 0x1d1a0a1c191057d 0xbdc41c416b8c7a) (w 0x1414685801882db 0xe84216800502d2 0x10c3b887f30746 0x10d440184410a56)))))) (q (q (q (q (q (w 0xbcc3fe41718876 0x241c3c9817102eb 0x10ec21a844105ee 0xfc42ab824c82e3) (w 0x1ff43ec8793000a 0x241c0b8875d0ede 0x1104021858f05ee 0x1621d84351006)) (q (w 0x1444a811d02e9 0x12e40f840059006 0x5e65a8804082e3 0x13a0bec10917d5) (w 0x68c05a404f8332 0x3ee07d8040816b 0x11aa02ac50700a9 0xd9415041818a12))) (q (q (w 0x62e1b28346830b 0xe5a0c6c2bb07a9 0x1ddc04b419189ae 0x66614d82c6812f) (w 0xc203bc00d00ed 0x58c02040318212 0x456368811482c7 0x123a056c60d0159)) (q (w 0x1d940a641a38ee2 0x7763898230829b 0x1d1a0f5c2a30e8d 0xa9c3a341f1854a) (w 0x74e0e9874683e7 0x1d1a0e8c1d10e8d 0xabc3a341f78532 0x8361588746840b)))) (q (q (q (w 0x1d1a10cc6390e8d 0x18ec3a342238c5e 0x8c631987468453 0x1d1a12dc6350e8d) (w 0x8443a3425f8566 0x9f614e87468423 0x1d1a041c0830e8d 0x2243a34087810e)) (q (w 0x1f603e87468113 0x1d1a03cc0790e8d 0x75c3a3406d80da 0x86e10d874683af) (w 0x1d1a0fcc1f90e8d 0x7f43a341fb83f6 0x806100874683fb 0x1d1a0eac1d50e8d))) (q (q (w 0x2043a341db83b6 0x7fe0ff87468103 0x1d1a110c2210e8d 0x89c3a3421f843e) (w 0x8261058208844f 0x19020f4c20b03d1 0x504020420b8416 0xe8c1d2842e8283)) (q (w 0x3572002c803000a 0x6fc3fe428f8abe 0x10c10c82f505f2 0xa6c0ec85e6837f) (w 0xa666ec8808852b 0xe9417e82f70529 0xa7641c81bf073e 0x2fc4808ae10f35))))) (q (q (q (q (w 0x122c24c88190106 0x1d842cd859702d2 0x1fcc6f5855f0a72 0x142410685050fe2) (w 0xbcc08287fd0a16 0x10c1cf83a5052a 0x10d41d183a1000a 0xa740df843b0882)) (q (w 0x6fe08487fc817f 0x2fc14ec2f505f2 0x142c0448420817f 0xbec17b81be8543) (w 0xa84151c839037f 0xe843f8804302d6 0x21c62b42a1873e 0x14bc09e42a582d6))) (q (q (w 0x4243fe87630782 0x1ff2153c0050086 0x46c19a42a983fe 0x6944c181608237) (w 0x60c00c81f902ea 0x225440c81d50ec2 0xa9419a82270916 0xa54044841f1b66)) (q (w 0x183430a87e70fe2 0xe941cf80050c16 0x5863f980430742 0x18341508001100d) (w 0x5820bac7e703d2 0x185c17987fd041a 0x5d405f88070002 0x5d602187f307f6)))) (q (q (q (w 0x2fc0ec83d3100d 0x13f414788788307 0x4403850b1202 0x60c3f3860d03d3) (w 0x1fcc0ba81090ffa 0x338440483a3000a 0x5d602183a50742 0xe841d181e90009)) (q (w 0x185c14a87e68307 0x1ff40c1860b0c1a 0x3384404839f0212 0x60e02183a50742) (w 0x19bc35e86b50705 0x179420f87fd0dbe 0x1f9c04482f30bce 0xe7c305860d0c2e))) (q (q (w 0xe941d08ce11012 0x5d60c181750086 0x4403850b0209 0x38a0bac7f302ea) (w 0x2e1417440e386c2 0x7a60ba87f08307 0x1fc2147c2190529 0x1fcc44a81750786)) (q (w 0xe9414787e7000a 0xa8214ac043073e 0x1fcc14a812f0782 0x10d400287fd0ec6) (w 0x1f9c084843b0882 0x10c1cf83a5051e 0xa9c02b8100852b 0x14241d6861f0256))))))) (q (q (q (q (q (q (w 0x4bc07981a70542 0x14e42a188950032 0x10c14787e7052a 0x143f983a5073e) (w 0x6621d8441086a 0x201c080c5090209 0x41600c85cb06da 0xc6c074806b0039)) (q (w 0xb543d081c90192 0xeb411d879d1a2e 0x22540f486610a72 0x1f841ca8621020a) (w 0x43400287630fe6 0x7608487fd0032 0x201c00086170531 0x6400e87e7017e))) (q (q (w 0x663f980430742 0x8ec3d082d71a2d 0x187c00ec3ad0a72 0x1d8415080bf0fce) (w 0x187c0f44005800a 0xa7400288070002 0xa62035c7f30032 0xbcc3fe820d02c2)) (q (w 0x201c000806b0fce 0xe8400c87f3000a 0x4ba002c043053a 0x10ec00288950202) (w 0x5b4002c4350882 0x1ae3b088f48033 0x10fa002c0050545 0xae440040bf81aa)))) (q (q (q (w 0xf3413480ad09a2 0x10240f2828d09a6 0x1202ec05d0756 0x3a603e80c99b6e) (w 0x12080c0890181 0x9f411f410583fe 0xef4019412b83e6 0x5ac211403383b6)) (q (w 0x86c06441618112 0x64a064c07d00e2 0x80459d416d8ee2 0x1e0c10c86c88327) (w 0x726259866d041a 0xbba0f2c1d3043d 0xdc410441e983fe 0x20bc1658db705d6))) (q (q (w 0x1fc0448073000a 0x21444a44073824e 0x1bac5b6888e80ff 0xd843cd8cf103da) (w 0x2e8c23080ba8437 0x5ac12f8227084a 0x2ee0dd84b10866 0x1e6a0ddc25f0669)) (q (w 0x8a403f423b83fe 0xb436c81eb066a 0x33c40f681f9078e 0x1cc11d879b0a02) (w 0x1fe07a8330805b 0xa4a134c47f056d 0x3a2146c0f503ae 0xce4113428f8402))))) (q (q (q (q (w 0x8fa14ac2ef05da 0x37cc16482ef03f2 0x7641db429995ca 0xa8e03880e8853b) (w 0x3cc496817910c5 0x2dfc431417981aa 0x1de0478076854b 0x23e010839312a1)) (q (w 0xa9e4a5861702b5 0x140f5807d03c9 0x1bbc37882cb090e 0x64c11d82010dca) (w 0x180c12d82ac83cb 0x1a7437586ef1b96 0x8ec10082330472 0x23c1b081e50326))) (q (q (w 0x796153808f89ce 0x24b42e984cb0549 0x18444a880b1041a 0x424273816512a6) (w 0x56c0f2808f1296 0xcd40ea8298811f 0x185448e80890163 0x182c100894b0732)) (q (w 0x794151822683cb 0xa620f2c15b0c16 0xbe40f2c1e503e6 0x4fa11cc08f11ca) (w 0x5e414e408f811e 0x25441c98949011e 0x18640ad408f8472 0x23e11c8951011e)))) (q (q (q (w 0x882060c2950181 0x6ea0adc2e9042a 0x15fc734417980f2 0x64a0ddc1650e3a) (w 0xd0c09286e505ea 0x8f40e081bb1bd6 0x25443af895302ca 0x6ee3ae855111ca)) (q (w 0x8e61a183af1bd5 0x36b4151c7d505dd 0x1544472875d06c2 0x6ec4a8875f12a6) (w 0x3e417b82388377 0x86c4a4423982ca 0x225403e83350432 0x8fc12a82f50476))) (q (q (w 0x1bac164818b193e 0x252c0848d1119e2 0x62e01b80218042 0x2bc0c682fd03f1) (w 0x84420818b0516 0x7e40c6402181c6 0x6ea0c5c28b015e 0x8b20c6c75d0042)) (q (w 0x49439e831108b2 0x8b614b871d0ce2 0xd2a152c2f911c9 0x4fc1168deb0afe) (w 0x1d8c4a98165011a 0x1d740dd818d11ca 0x2fe434b844882cb 0x1f64046822d0622)))))) (q (q (q (q (q (w 0x6ee10c8300831b 0xb3c072825505ea 0x19ac2bf8bd711c2 0x55428988570a5e) (w 0x226c0c687d9011a 0x844117812a854f 0x6ec36481d50423 0x238407282f50432)) (q (w 0x19ac1538bf908b2 0x55428988570a5e 0x226c0c687d9011a 0x6ee1fa85ea82ab) (w 0x1a1438782370bd5 0x22421242378892 0x1392153caf907ea 0xa9c28582ad94ea))) (q (q (w 0xc2458e82f0854f 0xb34153800f01a6 0x1b2435f812b0d0a 0x1c3c30685ed09ae) (w 0x215c07288e70b86 0x345c46f400f91c2 0x2384072800f02d6 0x2fe4338822d08b2)) (q (w 0x239c30685c3046e 0x144c42b852f02aa 0x19c405040d3811a 0x1a3c118844917f2) (w 0x2345ee80d311d2 0x13ca050c00502aa 0x11245fc86710346 0x34e046868f0462)))) (q (q (q (w 0x3940028e35001d 0x3e47088570a76 0x14ec00784af0559 0x1a5c52f885701ca) (w 0x19c4474808d0346 0x3482007c8e1045a 0x262442b41a381ca 0x3c0b58a750346)) (q (w 0x19c411688e109e6 0x8dc5fc400f81a6 0x23a430685c3001e 0x239c04680a101a6) (w 0x170c11b400f82aa 0x1c742bf8d3911d2 0x2860aa88e70c42 0x2845fc82f50459))) (q (q (w 0xe2a007c08d001e 0x1b240b58ce708aa 0xd0a050c20d0d8a 0x13cc22c80a105ea) (w 0x1f6400284d70ce2 0x104c2f540a1801e 0xbd40b586c91b4a 0xdfc15586730376)) (q (w 0x15fc5eb84691916 0x1400780a1002e 0x17da007c08d0e3a 0x11bc5e640a187ea) (w 0x34e2e182bf0a22 0x15fc26a89ab0375 0x8de17b88348377 0x1c742bf8e690376))))) (q (q (q (q (w 0x5ac15642a7811a 0xa640e981f3066a 0x14ec17a823700fa 0x5b4470885701ca) (w 0x5b604682a70022 0x5b4153c7d901c5 0x2c030800f02aa 0x5b63ae81650ede)) (q (w 0x44067c2bb019d 0x17240b68297045a 0x1840078155011a 0x1d740b2876f0016) (w 0x2b2c09582fe82db 0x1a3c1b582f50462 0x1124046822d0fbe 0x6bc27942ad8d1e))) (q (q (w 0x19c415687d919ee 0x5b434784490022 0x2c030808d001e 0x3e3ae81650ede) (w 0xbb20b6c75d054d 0x28a400680130552 0x15fc0c741af85ea 0x6bc3398671002a)) (q (w 0x31bc0c741af811a 0x87a157c6730ce2 0x1c40f989df04aa 0xbdc12e829905da) (w 0x6bc28982af0552 0x23417a800d0026 0x270c28982ae801b 0x3414b818d06a6)))) (q (q (q (w 0x184046800f02da 0x5943b7875d0016 0x3e0e88982801b 0x55a009c2f71099) (w 0x4220b6c2f505fa 0x5b411d418d85ea 0x34634876102db 0x74419a41af82ca)) (q (w 0x7ee0fd804b047e 0x1a3c07f84490509 0x340c68c6881ff 0x145423c42af82ca) (w 0x112456f82851af6 0x8343478231028a 0x11e4363414584d6 0xafc4ae42b18d2a))) (q (q (w 0xace49486590cda 0xbdc15cc0af01c5 0xac41428adf0d2e 0x9ac10685151b4a) (w 0x177436c42b1821a 0x1c8c73442c7841a 0xb1a164c26b0afe 0xb241428adf0d2e)) (q (w 0xac6158820d1af6 0xa2c132c1d104c9 0xe0464583570dd6 0x29e05386950b0a) (w 0x12dc36286970571 0xa141598c5b1052 0x24a44b2820d014e 0x145417b826b1b4a)))))))) (q (q (q (q (q (q (w 0x182c10c816b173e 0x29e08681450562 0x51634b81f90305 0x1d843ae80a71271) (w 0x5940068c69055e 0x61619f81848307 0x260c11f83030715 0x61610685d3030a)) (q (w 0x3fc2ee81bb0509 0x3fe106816b1af6 0xcd410c8b9f0345 0x21bc1b0838b04aa) (w 0x3fe10685d301fe 0x3fc03e8d110009 0x24e413580ff830a 0xabc0c18109109a))) (q (q (w 0x1d740068c69035e 0x37e2006c1650ec2 0x3a40028af904d2 0x3a6038807d023e) (w 0x47e11881fd079d 0x1d7438481250145 0x28e477823d0e3a 0x260c17e86f104c9)) (q (w 0x19c14b8669041e 0x6b408580f880cf 0x145417b834300ce 0xcf41fd875d1096) (w 0x1dbc4778dc700b2 0x19e00681650ed6 0x7ba085c57f1c35 0x6840f585d70a5e)))) (q (q (q (w 0x21b2092c1090466 0x260c1c681a50346 0xeb408482f5024a 0x21b429d80c4824b) (w 0x42c0d681250676 0xbba062c10912b6 0xa8c562410b84f6 0x1d7406286550146)) (q (w 0x19c6e38059067a 0x1dac3b7800d11de 0x1b8c48940a382ca 0x12042e985570a0a) (w 0x260c52282f503d6 0x10f433485850052 0x19c08480a30866 0x23bc02c871d0eba))) (q (q (w 0x1dac0068dc70ede 0x1dac006893702ca 0xbcc061400d82ca 0x166006800b00c2) (w 0x4400a80170009 0x28e2a6854700cf 0x1b02062c12d08a1 0x47c13e85c106b6)) (q (w 0x205a08fc2310d26 0x49600682f7023a 0x4920b2c361102d 0x1d742db82db0a12) (w 0x221c13f871d0aee 0x3400580610296 0x67c2408d0c8307 0x340058061110e))))) (q (q (q (q (w 0x270c33c8046830b 0x1d7438481250622 0x52c0cf888704fe 0x11e006800b00c2) (w 0x1964531811d14e9 0x49414b83111386 0x15dc3ae80471c56 0x1640c1852f04fe)) (q (w 0x114443819f08f6 0x2c030814b030a 0x4744704047801a 0x6ac371849e8307) (w 0x4942bb81c10146 0x11c0e080a305b6 0x1c7402c81830eba 0x1840a5888704fe))) (q (q (w 0x3432023c00d0016 0x30a065c0cb07fe 0x11c065816505ee 0x3400580610296) (w 0x8dc12683b8808f 0x6ac03783570a12 0x9fc023808d0146 0x1d740a58577110e)) (q (w 0x3402c800b00c2 0x11e2598bf88017 0x6d409e88370821 0x7cc36440598a12) (w 0x35a037c2190cde 0x34196876300b2 0x20dc02340598016 0x11e28481b5027a)))) (q (q (q (w 0x1d74045806f031d 0x30e005832d001a 0x369a092c00d0aee 0x9c417085c50dc6) (w 0x8cc15d885705c6 0x4f40778292827b 0x344c077c85705c6 0x22c0c7823303a2)) (q (w 0x342bb832d0eba 0x239c41a800b11e2 0x237c41a82f7024a 0x1bbc7218266824b) (w 0xa6c0ef83070206 0x4f453a840a827b 0x1a5c35d830b047e 0x135422480631b06))) (q (q (w 0x12cc25f8bf9102a 0xbdc092848b094e 0x23a430a8047106a 0x1d7402c88e111be) (w 0x2c0068577065a 0x1d8c1798026808f 0x2c3b180d70016 0x343415b8e5e80b3)) (q (w 0x18e00685090aee 0x1792092c4a70405 0x18a09ec21903b2 0xcb43ae8509024a) (w 0x18e005800d0aee 0x239a077c23301dd 0x40a0a5c8df115e 0x8641db84b31c86)))))) (q (q (q (q (q (w 0x744077814b0186 0xcb43ae808b031e 0x2384005800d0aee 0xe41e888508207) (w 0x170c539846f01be 0x1c044758a7511ce 0xe646f86150e1e 0x18c41a82f70205)) (q (w 0x11e023852f00b2 0x16644e89750009 0x36bc1dd81bb0ab5 0x58404483e713d6) (w 0x57c25c850702d6 0x114c0458063834e 0x11c69480550a0e 0x2c2bb832d0eba))) (q (q (w 0x1d8c06b40df801a 0x30a06bc0df0016 0x342bb832d0972 0x38d46d740c38016) (w 0x3746fc80050102 0x106c32383e710ae 0x12e4283816b013a 0xcb43ae8d290a5e)) (q (w 0x2384005800d0aee 0x20d400680c30116 0x11e02380df01ae 0x11c135876307d1) (w 0x172023c00b001a 0x1762e18615079a 0x18ac04a890f0509 0x180453c8a7e812b)))) (q (q (q (w 0x1a3c118811f0256 0x2ef404587250dce 0x1a3c04a8b9f12ba 0x1bec13585771a72) (w 0x3410987631272 0x1d74005832d008e 0x1d4c2bb826a812b 0x18c40288a7b04da)) (q (w 0x1d743b180950972 0x11c196868f001a 0x22c0a840518016 0x1441f48e130b1e) (w 0x11e0058047001a 0x1a3c0668a7b04d9 0x3e40c081ac80a3 0xfc3af8936812b))) (q (q (w 0x2c006806104d6 0x2cec34687588187 0x32f4375804706c2 0x1d7400680c30aee) (w 0x35e045800c819b 0x2bc009875f0231 0x39a453f81eb0716 0xf2c2bb875d06c2)) (q (w 0x3400580cd02ba 0x4e06b80470186 0x1d7473486eb0325 0x340618577008e) (w 0x922009c0d70026 0x2be33d81e1077e 0x6204ac15d0129 0x6d40088017002a))))) (q (q (w 0x882008c18102ba 0x19d4362401583f6 0x1b62061c4b3002f 0x8ac1c8833f0556) (w 0x2c3ae81b301c6 0x4c006804706c2 0x21144478842819b 0x1a1417481ed05ee)) (w 0x15dc57f87590dd6 0x19c0e480cd0eba 0xfbc0098361073a 0x6bc047001a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,548888),(2,9798992004),(3,38690238422648849913421876),(4,4353900032386247565359),(5,2072705),(6,1835137),(7,869299742516346920),(8,1013428126611611701),(9,1966209),(10,70124560519167615516966952),(11,77380144857950869467300013),(12,80273342496821),(13,15502573608),(14,316950432826297991761855324213),(16,1153054010791960672),(17,123708011053128),(18,16979255381),(19,138548733771828),(20,139103590539457),(21,13423386765),(22,304928894278285116349004619886693152718888),(23,15504023604),(24,73752998239015284913995828),(25,5111761501465224981105808101122088),(27,123155503644725),(28,4624884623681346500211905575518233),(29,31572694465052850681950255554365095984),(30,5460799257900634308660),(31,15100207189),(32,8322211925),(33,131951194325124),(34,131956832010345),(35,1572993),(36,1035953269224841246),(38,569512871704852527901645709457),(39,968387732291444889),(40,77380513806356338425209040),(41,4362502177),(42,1153045214095024288),(44,72846230253995293899169938),(45,999917328266674329),(46,309518863544778468921860177945),(47,1139543212245458996),(48,14362353750),(49,343044673515190340420400011622477676617768),(50,117655261069376),(51,14631420108),(52,12886147096),(53,563009333559468052),(54,79723788034088),(55,9445818459157528158248),(56,84121834545192),(57,972895730502148244),(58,4722929479555867713556),(59,7121222422059109458053),(60,79723788017704),(61,131954348261448),(62,84121834528808),(63,1031422181471461428),(64,110510113595432),(65,84122371432488),(67,110510650499112),(68,110511187370024),(69,1843241),(70,139104395911375),(71,123155570753623),(74,77380107928443271549296793),(75,132506252402860),(76,5940428105819401920541),(77,125906698272808),(78,9298244508218461790415),(79,1080987620057096385),(80,569520126108496101597426942086),(81,139103322218702),(82,131956496408733),(83,42540407629092234056322084509155917849),(84,122060220711091),(85,4722929492203204419613),(86,13503521121745284743238),(87,1130529414310109317),(88,1044961019443609640),(89,1581081),(90,86321931624581),(92,515045321926098099812703469702),(93,328069424477174746983608956173059716349992),(94,4722929499901061079109),(95,6973540366583822254165),(96,127554490007592),(97,77380144857960215316136109),(98,8191327264457408847924),(99,138548934877277),(100,128103373414440),(101,9335133488917090214041),(102,10268713013),(103,9335151503865624059956),(104,2353021986631767979210983254163462),(105,11327953591190840475725988886720005280399106801730),(107,1035946120452677672),(108,999917324709453876),(113,140753663172796),(116,69521167628601319081713704),(118,84122639949876),(119,557138004525554347226998145052),(121,86321931657268),(122,84122639835188),(123,1080950232232017972),(124,1153053461439013079),(125,436896998315434009),(126,15436791927),(127,2854838430085130637064220321914574962061385768),(128,8560194564996805632040),(130,91819019894824),(131,33853944789817235360546820),(132,1581108),(133,16040575151),(135,123709421002838),(136,1080982121559097497),(137,152464114477142015958780081212701322723377),(138,8191210120283186585670),(139,153825244208531761212777731878611883073556),(141,70124191530241297738801192),(142,16980385985),(145,7933005263191407755399),(146,633901471333094497890808225945),(150,109411675840564),(151,1013429777288773836),(152,4722929496601117024316),(153,8892393620597372362928),(154,109961363914805),(156,16040476847),(157,131956362371276),(158,8892393618947298459688),(159,123158187999285),(160,174244844943475722500767938027985362812997),(161,2150190464163683096357859592552452),(162,1153054008510111784),(163,126458938441830),(164,5111721877711380641859063843553420),(166,60451899353941948777611288),(167,132506050895924),(170,9445872508951536001088),(171,138546787024920),(172,109414159106183),(173,8560140528398481260584),(175,123709487784083),(177,4722870936061528940616),(179,139102583488540),(181,132506789158952),(182,138551418216572),(184,123709689569481),(186,7416280248647569932385),(188,8892375568811239186472),(189,5111543598929594787002453150040088),(190,689118917004001308),(193,139103321096256),(195,8302030241950000717958),(197,106115556081704),(198,1581097),(199,140753663410348),(200,8486502191234996043923),(203,53332153114644),(204,8560320682279046381620),(205,6973445789340500926532),(206,316950432826297991761855283252),(207,9335133491666540486862),(212,3914903716141953561921705747283992),(213,1153060609204142300),(216,139102583783488),(218,123709756727449),(222,15089819494550180372486),(223,80273342496793),(225,4722803375469108658207),(227,876630),(230,10773132750418941878276),(231,17181687967),(232,95118829191208),(233,95118829854760),(234,125905692565544),(235,90718635196456),(236,125905154768936),(237,125905155432488),(238,88859885128365020432351272),(239,125905692565556),(241,124805576106036),(242,8892339533963617558568),(243,1080973871396167761),(244,12751790120),(245,106114751766568),(248,97318390079528),(249,132503030833192),(250,563017031214735452),(251,106114751782952),(252,11745419304),(255,11208286248),(256,15503515688),(257,633901470742785173434148708505),(258,106114751537192),(259,522470888928092228),(260,1035923583015108649),(261,1080992019110461481),(262,132504104607784),(263,9445872495206701088975),(264,1085464828519424040),(265,132506655138011),(266,12819341489),(267,12819038232),(268,132506789388328),(269,140750441209957),(270,574473396463451722683612102716),(271,792724804889280552),(273,128108608659496),(274,8485939158807866515480),(275,1044931881714384936),(276,128108474212392),(278,1153060609002676276),(279,12550766758),(280,132506789404712),(284,633901773527678432496786866201),(285,12953116712),(289,8892402627247341117606),(290,1098968479300739124),(291,563003286044188704),(293,4722803382616403992605),(301,128108608430120),(302,132504037294104),(303,132503030603816),(305,12483657775),(309,16913186940),(311,1035937875927834652),(312,95118292983860),(313,137999716352052),(314,1556532),(315,689132665597231156),(316,126459139653737),(318,132503030849576),(320,9224453027224081399967),(323,14362001473),(324,117660629925952),(326,846760851511083048),(327,1040415635757121576),(328,633898145938499794024397373641),(329,103365100077108),(330,1044926384089137192),(331,16980549684),(332,1409064),(333,16443547700),(334,125904013918248),(335,326703143682981000623654354243445804630040),(336,7932757550916841308200),(338,123158187999273),(339,140754468872385),(340,7084301905715446415400),(342,633901773564576419296837107776),(346,4722875442960026296337),(349,1466420),(350,279808000370424893023302664236),(351,486445391383535689),(352,12885336089),(353,576529479968325724),(354,9002853371271070253108),(362,454914145604223049),(364,316950432383504056055675256852),(366,1135012671898484789),(367,139100905906228),(368,134153036398644),(370,103915527053364),(371,1302580),(386,117653516058676),(390,1098976177224319028),(392,139100905914420),(393,4722929496600915484731),(395,4722929496600915435549),(396,633900866833313711629301956796),(400,140754468446260),(401,1044962122311327879),(402,1013398437112578076),(403,10884056434532395089986),(404,131956832239721),(405,1409076),(407,1433652),(410,1044931881580167208),(411,7637744768020833730696),(416,896281203341713490),(418,10201235509),(420,134698496589876),(422,139104395567156),(423,67405547106470557507026973),(426,4722803382066983731231),(427,134705074340055),(428,131954281152553),(430,477893520073662964776376631369),(431,633883636688580807523528048656),(433,972883633055670408),(436,684615317376630808),(450,125905692500020),(451,968358592548855860),(455,9002812843821957685300),(460,1035953273654026336),(461,64987511013311360944103456),(462,132506252337342),(465,116008275722372),(468,3837359663229853835334),(471,16980238529),(473,1008893184325640276),(474,72544035679055239770800287),(481,4612140935321771122740),(482,16375775284),(484,62128246136873),(493,139098758258740),(494,1359924),(495,105557411659806),(497,4722803382616874033183),(498,5829855721168379822101),(500,123709420994624),(501,105563317338153),(502,555362092998482662091676499867863442014252),(503,15101288641),(505,4722929479556337475609),(506,1035941177416278150),(507,139103657705574),(508,1035945575865442438),(513,62129319895125),(515,783716505653289012),(518,9445872508401847091374),(519,9445872513899338244253),(522,5192861427202493866125792071852168),(523,7379161551928325472338),(525,70126110248360382553465030),(526,8560320698774203703348),(533,48665057206249088397066304),(536,38690238368596857486475293),(540,576529477887762492),(546,5704802357),(548,140753462059223),(549,576514084926234656),(550,576529477485076557),(551,127006478434329),(555,9445872489157440684189),(558,1139543211977138228),(559,77380550627778094102216860),(562,1153027620096802976),(566,32039153918680209994088487),(568,7121298999746992775313),(570,9445818459157327061168),(577,7896075727001489162325),(578,4868350302091661362178905408585919),(579,1099002567986626732),(580,38690238422646651494244425),(585,633901773896676373164203671724),(589,529898787827998932075587223584),(591,1013431976379170969),(592,122060220711059),(626,50583239688212),(648,4280113056093489889316),(662,117657945423925),(672,73753035317191153793925269),(686,563003285440184340),(705,1085493418036633764),(738,109413353537668),(740,15436906723),(745,1153027619291373721),(749,1044958823038181577),(754,1062977070777794724),(756,1044962119895056550),(757,14698602694),(801,1049465172316979241),(805,12886147156),(810,139103590424767),(831,77380587377115861690359832),(833,4058752127208505663561),(847,109955995041822),(849,1080995317645164718),(869,576529479028670524),(876,12953436332),(890,1044962122311327951),(892,1080990364607520792),(895,4722929499900859949148),(921,30225949719762040749342724),(922,72543814219048257260617760),(965,563003286044024861),(967,4722929499899450531900),(976,4722929486155085283388),(980,15053034108739421585474),(984,16845881510),(986,3350821),(990,1035953271506542656),(993,1842030525603495980),(994,14942340130748496445506),(995,1859774),(996,1080990364875956252),(998,12885590069),(1004,139104395731133),(1013,801697365299486793),(1019,8818548027131586863177),(1021,1035937875659399192),(1022,864771401797632064),(1028,1035908187637710950),(1032,1080990367291875392),(1064,56631627399206),(1069,4612194980717128228937),(1080,1013428127752855750),(1083,132506722296001),(1095,60480052568102),(1105,633898146381248673390720958598),(1117,619040447763005447708058566790),(1134,309519165997544756919897989124),(1148,4722929479556337475604),(1152,118211594469535),(1153,67793224213266465923706883321838698527),(1190,981902929958609095),(1217,12953575596),(1235,4722803382616403992601),(1237,999917328870744217),(1241,1458335),(1242,8597047484457519939624),(1250,999917878962102407),(1274,1153027619291390105),(1296,4722929483406306213948),(1297,1728678),(1311,130856783601854),(1312,7969714102104837128325),(1314,140754468847838),(1327,139100905914525),(1335,4280059003001081602077),(1336,436895898602479645),(1338,8412616123095850721344),(1339,4722875442960026640416),(1367,4722929496600915632188),(1369,4169419070955336572998),(1376,4722803383716251172893),(1377,140753931976897),(1379,137454927200415),(1381,1040437078246555688),(1407,137454054727873),(1409,106115557081245),(1416,13356122247),(1419,1085494519158989001),(1434,127006345150639),(1435,549710364953677121268910669862),(1437,12953469094),(1438,463926292795432998),(1447,126457259827241),(1457,131956697014313),(1465,4353927054535982620710),(1466,132507124637873),(1468,576529477954854972),(1471,562996688168853533),(1479,9298194926832661831741),(1480,9298059818841827450941),(1489,113260906135695),(1509,38690238400132502117908516),(1519,125359158239381),(1520,4722803383715445858321),(1524,12953469087),(1527,522470889196527684),(1529,139102650900639),(1532,981897982156210240),(1540,4612194981816908292169),(1542,4722929486155085381664),(1544,37783101295547713162223652),(1548,4722929490004449828941),(1561,1004420927289032734),(1564,4503165387915837660738304701071398),(1569,1135029716073283614),(1574,141295566585920),(1583,76171551048213166906933438),(1584,508960090515644448),(1587,70126110225834137407889544),(1589,77380144857966262831390865),(1595,4722929486155689402400),(1601,130857119236286),(1620,38689463587328064641073184),(1621,122060220809287),(1631,9445872508401847353550),(1632,1013431976379072665),(1638,562996688168656921),(1646,85770296369245),(1649,454914145603756037),(1651,1076488417469587590),(1657,16980123808),(1659,132506654875825),(1665,140752387981484),(1669,8227824370958781906973),(1670,123709488152729),(1671,9335047902374241239068),(1672,1581203),(1683,4722875442960160514065),(1684,77380144799411771899830473),(1685,563003286044246048),(1692,1153058959735447774),(1705,118761685926095),(1708,4612194978517769330720),(1716,138003609223383),(1746,14698610903),(1747,123709488251078),(1750,16980492481),(1761,4169401057655868620831),(1772,132506655170758),(1785,1564844),(1787,4722803383716251164701),(1788,122060287959187),(1794,1728702),(1800,137454927200428),(1805,16980361409),(1810,132506655170726),(1815,134705074331846),(1830,720662262310830213),(1838,7342313103625336520777),(1839,122060287959206),(1840,1153058959735447742),(1844,140754267390145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080702 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x35c030803f0689 0x369a06bc0cd001a 0x190c057801902b2 0x1bac04b86750266) (w 0x15dc57f81910dd2 0xd841ce80670966 0x1ec473440af87de 0x1a0c2fa855f03da)) (q (w 0x24bc33686c50d0a 0xf3447b883d00ba 0x9ac07e8147007e 0x35c5a780af00c2) (w 0x1a94011800b0eba 0xd841ce80670966 0x4c006804707de 0x1fdc0c7400b819a))) (q (q (w 0x25c030814716ea 0x2c10682ab169e 0x11c35280230eba 0x11c084800d0026) (w 0x30c59a84868017 0x1b9c37486eb19ee 0x2c3478e611586 0xd841f7839d00ce)) (q (w 0x4c023800d0eba 0xe2c00782e08017 0x8a007c20d0316 0x2c1fd80130d4a) (w 0x215a005c00d008e 0x14bc29d874514be 0x4e2c48280801b 0x7c442b804d0a09)))) (q (q (q (w 0x20540b7855f0992 0xad42cf859709c2 0x23bc43a800d092e 0x1c7417988e111be) (w 0x1bf400582990466 0x48433c80d5027e 0x1c7414c80c90026 0x8e3c2863f0e12)) (q (w 0x8c04d832f0621 0x2cda011c7850c7e 0x1f1c176874d03da 0x1c3c37786ed0b82) (w 0x19e40ea85e2808f 0x1f400c405d8e12 0x96419a406180e2 0x6f40a1407184a6))) (q (q (w 0x32a41e887a90396 0x5dc69382b50a22 0x205453a8ab3057e 0x237c477887511ce) (w 0x4c0f382f311c2 0x2c14c805d0e3a 0x2da057c6fd008a 0x89c12b83371746)) (q (w 0x2de04181f1066a 0x4c05b80af027d 0x11c01182990e3a 0x4340018785008a) (w 0x23a2009c4e7038e 0x4e009802385e6 0x237c477800d14ed 0x2a2006c00b11c2))))) (q (q (q (q (w 0x26cc56381e919ce 0x32054c58906e6 0x5a4119871d05e6 0x1e1414c86790e12) (w 0x412057c63f027e 0x32aa05bc29503a6 0x125c559855f0dc6 0x23bc4738735001a)) (q (w 0xbcc006c8e111be 0x11c02e82330e3a 0xa640388785008a 0x3a40b480af027e) (w 0xa22009c0130046 0x11e022802385e6 0x4e02280130045 0xc4402ec1d105c1))) (q (q (w 0x1c614b832f0656 0x412057c0ed0789 0x2bc1e283dd01ea 0x4c064c2970187) (w 0x1b410f40138f0a 0x564050406d83fe 0x2b1c28186f10902 0x2862c4837309fe)) (q (w 0x4c066c2f700d1 0x35e0ff83dc8027 0x17614b82df00b9 0x4e3c2801300e1) (w 0x32fc0d584811c5d 0x167c2af852f148a 0x23bc24b800b0e6a 0xcdc5fc40dd91be)))) (q (q (q (w 0x115c04181f10122 0x5bc0bb8857102a 0x3e443a80dd02d2 0xdcc17982350466) (w 0x4c14c8233081a 0x8e0228023027e 0x1ff2048c589039d 0x2d402684a100da)) (q (w 0x215c40a855f03e2 0x5a40b781770912 0x125c473859f03aa 0x23bc43a853910b6) (w 0xbcc47888e111be 0x4c00582990122 0x24ea011c13f0046 0x8c023404d811e))) (q (q (w 0x17404d84928047 0x8c06440478642 0xa34128833480bb 0x4dc1c3800500fa) (w 0x74414d84070c7e 0xcbc06b80c3046a 0x3e4036c2e70656 0x2512047c0230026)) (q (w 0x2c00085390936 0x24ac6e1887c8123 0x1340488919126e 0x23c14482e700a6) (w 0x114011805d004e 0x11a026c0cd0047 0x1a2023c71d052e 0x125c4d3405d85f6)))))) (q (q (q (q (q (w 0x20d443a80698a72 0x23c447088df11de 0xb9c023800b00ba 0x3dc1f98862811f) (w 0x252404d829d061e 0x254442089531812 0x23c496894b123a 0x134023800b01ae)) (q (w 0x101a009c0130046 0x35a43ab402383a2 0x196409e8954809b 0xff439786cb022a) (w 0xb54695855f0b3e 0x2c5bc84df074e 0xd441bc86fb0a72 0x241bd408f85e6))) (q (q (w 0x21943e183c70636 0xa6c1f6850512aa 0x9040e884070dc6 0x157c195832f0186) (w 0x124424683130b36 0x1a9400583c30b3e 0x71c08680030df6 0x1c4013808f0a72)) (q (w 0x261798001050e 0x7442038b8f0f1d 0x1b44387832b065e 0x9c29c800b0012) (w 0x44a004c2f300e2 0x4c41bd8c190ad2 0x2e4448f83170f16 0x101c1a8829b10ba)))) (q (q (q (w 0x167c17580c303a2 0x1a7c15d832b065e 0x1c401385390012 0x1bec352800b05e6) (w 0x40e3810d0006 0xbcc11240098026 0x30a004c009021a 0x9e4179808f8536)) (q (w 0xe9c0cd40098012 0x8640ec81990526 0x369411680668123 0x52205ac771011a) (w 0x1e84272830f01aa 0x32629c83a70056 0x1c2004c00900b9 0x33741cd40dd85e6))) (q (q (w 0x7b4371840710a2 0xf7449780c303a2 0x23c195832f00a6 0x1f400240538016) (w 0xb1413e8015066a 0x91410c80f3080e 0x14a00ac1d90536 0x24c406e893905e6)) (q (w 0x1fac49740538012 0xbcc03ec08f0576 0x24c402980dd9256 0x2602e80091232) (w 0xea45fc83c70bd5 0x239c5f780d3088e 0x1dc4046815514ea 0x236c00986a50e52))))) (q (q (q (q (w 0x1854144870f0df6 0x2446f88e111d2 0x97c04180b080a7 0x14e42cf8499102a) (w 0x2c00e88e70432 0xb7413040838c2a 0x7542f2802b0192 0xa6410c81f30cde)) (q (w 0x74473808302d2 0x2c47486150026 0x238402988f111be 0x78c47c402b8012) (w 0x24442b80d50a82 0x8640ec829b002a 0x4c01583c311ce 0x23c446f88e10016))) (q (q (w 0x24200ac00900a6 0x14e4005809b017e 0x20d401c80cd0057 0x14c4788539002a) (w 0x4c00488e111d2 0x10c420388628013 0xcac197894903a2 0x1c4013800b011e)) (q (w 0x2474472805d027e 0x29ba004c009125a 0x83c2978d0f0992 0x1dcc0cf83570356) (w 0xfa447885770a12 0x1bec004858f05e6 0x13245bf83248027 0x56284849f0252)))) (q (q (q (w 0xfa42bb815f00c2 0x334004801305e6 0x14e1eb85ee8027 0x174036c1b500d9) (w 0x4c004803f050e 0xa74187817a8107 0x24600580d70136 0x11a058c06d1069)) (q (w 0x3dc14e40478ee6 0xfcc473885701ae 0x2c402388f11812 0x2c600588e911de) (w 0x23c4604809b11cd 0x23bc058830f008e 0x2404183e911d2 0x1b448d40478026))) (q (q (w 0xfc46f801300ba 0x1b2009c0470012 0x2400988e105e6 0x11e00988e100ba) (w 0x24c4470807d00b9 0x11c49588e105e6 0xfd2009c0131232 0x494023c6f11622)) (q (w 0x1b6284849f1982 0xbcc02e8071004d 0x4c3bb806c80fb 0x1f439480090aee) (w 0xfc143407d80ba 0x11a041c00900fa 0x1b424f8cc1011a 0x172023c5770eee))))))) (q (q (q (q (q (q (w 0x2464498807d01ba 0x11c009406d8106 0x11e036800907d2 0x1f61f482f708b9) (w 0x150c187809b0071 0xbdc0e880ef07e6 0x23c447480970016 0xfa4023883500fa)) (q (w 0x24009806d11c2 0x6940f584648013 0x4e3ba85d30676 0x36b41b0810b0d45) (w 0x157c45d4039875e 0x223403b882917c2 0x7ac37583350152 0x18414c82eb03a6))) (q (q (w 0x8ec6888e050032 0x42401c895306c2 0x24a2023c00b0012 0x11e00480470072) (w 0x344400c80611c99 0x1b60d281090476 0x203403ec5390569 0x1d2041c86310da)) (q (w 0x20a03ac00b01ca 0x1b400c829900ee 0x1d40a9823b1a22 0x240203bc00b0212) (w 0x8ec702804f07ea 0x13e1b0806d109e 0x13a041c06d10b9 0x13e084807500ee)))) (q (q (q (w 0xa0c0f581f70075 0x13c023403b8712 0xcec18c40478012 0xd843ba871d075e) (w 0x13c0d481b8809f 0x125c17b884d19e6 0x8e203bc1530016 0x2a64a988410eea)) (q (w 0x1de17b80771095 0x2c64268bf31059 0x22340ca83b517d1 0x2fe1b0804f1886) (w 0x213c70d817f1a15 0x282064c00b111a 0x322050cbe90dd6 0x42403b80b1017e))) (q (q (w 0x157c6fb885c80ef 0x24a443d8e1b009e 0x2c05480a100ee 0x1de02385150012) (w 0x76c03c81f9043d 0x81414f80191606 0xad42af880b1bf2 0x20ac421814d092e)) (q (w 0x14e417b801d1096 0xdc03a823b0016 0x356203cc1350a2a 0x14e424b8489022e) (w 0x220443d888b07ca 0x71c0058079105a 0x1a4442407989ce 0x252c4b18921108a))))) (q (q (q (q (w 0x2c050810900f2 0x11c28a80450012 0x1de4071404780ee 0x1f640b680fe80d3) (w 0x11c3bc810900d2 0xa9c4a940698012 0x11c00480690ef2 0xa6405b833480d3)) (q (w 0x344410c806100ef 0x185403a801d10ca 0x8342e981090016 0x157c45140798ef2) (w 0xd8411d816f18ee 0x27d444288670143 0x2c63bc820d0ba6 0x1e404180a110f5))) (q (q (w 0x8344fa800b0162 0x1a400480470ef2 0x2402387790042 0x1de4153884c80d3) (w 0x1de405a80a680f3 0x132041c07905ee 0x2c0a050c3670b12 0x20ac1b080e3028a)) (q (w 0x1d417b80a78ef2 0x24604888428163 0x31dc2af83610099 0xd7a026c7790016) (w 0x5a40c4817302fe 0x1ca41e18091009a 0x20c3bc80a10162 0x2402380690a2a)))) (q (q (q (w 0x134059883a809b 0x1de4010800900d2 0x2132023c009008e 0x1dec04a82f7023a) (w 0xbdc052882a809b 0x1dec04a804d00ea 0x13600480470212 0x1a603c8075014d)) (q (w 0x11c008804d05ee 0x53c00440798012 0x11c2bb804d00f2 0xc7c1a78c38808f) (w 0x24e442f80c703da 0xe41b0806d05de 0x24c430a800b125a 0xd1402389190012))) (q (q (w 0xd7441e4039808e 0x2c0c49c80c705ee 0x38c0a283910fb2 0xe43bc820d06c2) (w 0x11c49689190012 0xd1201cc0090212 0x11c00480390022 0x2902008c0090212)) (q (w 0x14ec1254039834a 0xd8c43f803910c2 0x344411d8061000a 0x125c00580090a5a) (w 0x114000891b128a 0x114000893b0022 0xcd2023c0110a1e 0xb6468881c500c2)))))) (q (q (q (q (q (w 0x14e413780e5063e 0x83400581e50ba6 0x430580410ef2 0x252c30a891c809b) (w 0x1343fd80e1032e 0x11c35280650002 0x11e008800906ee 0xe4630816f10bd)) (q (w 0xd8c002887d0766 0x15c4968d110476 0xf3449684970812 0xc9a01cc3450c2a) (w 0x105c0ee844b09a2 0x21f41d9816f0386 0x2c2e989f510be 0xf3449688f71266))) (q (q (w 0x1de41a289190c2a 0x24ac01c8937041a 0x143c02389191262 0x1b6201cc0110012) (w 0xe44023c1eb03ee 0xd143bd81b306c2 0x2401c810f007e 0x36b413540398022)) (q (w 0x24f45b980070d0a 0x62c59d809b03da 0x246c00580010576 0x1140008945127e) (w 0x2401c801101fa 0x9e414d800e800f 0x1a943bc80650002 0xe40088377000e)))) (q (q (q (w 0x2cf449740078012 0x62c59d809b03da 0x2464498892b0576 0x2401c8011000e) (w 0x5d42af89c4800f 0x2c07580f10856 0x157c4d540098a16 0x215c5388ac10992)) (q (w 0x2c47288ef0012 0x4a403982f302d2 0x26003850b0112 0x3ac4a689b30175) (w 0x75405b8c670596 0x240b581f30236 0x4a403982991b4a 0x334003850b0112))) (q (q (w 0x3e04680a28013 0x15dc065801511e1 0x27403140118112 0x34a402c85bd001e) (w 0x4425c816b0eee 0x24283857702be 0x2606682f3000e 0x12e42de820300c5)) (q (w 0x1ddc694800f0a0e 0x243e6400f8aee 0x41c12082988013 0x1e840cb86cb003e) (w 0xb4c0cb40118a72 0x9ac1fd800b0022 0x238c47286110c1a 0x23a41f482890362))))) (q (q (q (q (w 0x1f34004800705e6 0x11d410885828013 0x63c1ce8573025e 0x12e43bb806f1be6) (w 0x3d407682a08023 0xfec28580d700e6 0x7e18d83f2802b 0x24003801500b9)) (q (w 0x17240678066802b 0x2343b8805f045a 0x4b46334039852e 0x224285808f00e6) (w 0x3d407682a8808b 0xaec285807305da 0x304467181cc809b 0x7440f88335136a))) (q (q (w 0x157c3da8d030482 0x205404382471206 0x23c43c28539056a 0xfec00586a500e2) (w 0x21d40b982bb11b6 0x6fa02bc8e505ce 0xf1c20f84a10102 0x1f141d387ff015a)) (q (w 0x11342af8569033a 0x303412388e70916 0x5ac01c88f10056 0x5cc1aa805711de) (w 0xb9c43a804d106a 0x236c47488e501ae 0x1c00581c7002a 0x1aa00ac0010012)))) (q (q (q (w 0xa1c144402b81aa 0x56000801500af 0x24402cc0c51a19 0x162030c5070aee) (w 0x28fc43840598aee 0x214444783c70d0a 0xaec10b82e903da 0x15dc0308059108a)) (q (w 0x1a8c64140618a0e 0x15dc114841d0bb6 0x18e15d82e903f2 0x540388061000d) (w 0x85419a40618012 0x204114809b00c6 0x35c6fc800503ae 0xb92002c5070aee))) (q (q (w 0x9cc1498e110272 0x18e15d80f704e2 0x18200fc00b003d 0x1b5c0fa406185f6) (w 0x18c42b8ccd0a86 0x20d415088e703ae 0x13406b8df9000a 0x1a94283857707f6)) (q (w 0x24038806111e2 0x1c2026c007002a 0x16442540618012 0x61c0bc81b680b3) (w 0x5ac04e841b0b8a 0x37e40e8806f0972 0x35c15d82e7012e 0x12e43bb8d2900aa)))))))) (q (q (q (q (q (q (q (w 0x141c2bb8059001e 0x166003800900c2 0x37e415081d700c5 0x25bc00f886d01ae) (w 0x141c2bb83fb11de 0x15241488066803f 0x1ddc69485070a9e 0x5e415040638aee)) (q (w 0x25c6fc81b703a2 0x18c2bb80d705ce 0x5ac02ac77700aa 0x18402c810d003e) (w 0x1c1fd8507009a 0xb9200ac0150012 0x76404d815b03f2 0x15a00fc2bb0452))) (q (q (w 0x1a00ac001002a 0x2400a860b008a 0x972026c0150df2 0x13400a860b008a) (w 0x2042022c009000e 0xbec022404d85f6 0x14e4557855c80af 0xa7418780d500b3)) (q (w 0x239447887bd0136 0x13401c805700c3 0x24003800b008a 0xca201cc0150df6) (w 0x3c02a4005800a 0x182c00483fb000a 0xe40038507002a 0xfdc3088944800b)))) (q (q (q (w 0x7c194400f804a 0x28841d3821c803f 0x1f242a1831b0016 0x764007826b003e) (w 0x182c00480070652 0x24f2007c005002a 0x8c195401f8c1a 0x8e004805d065e)) (q (w 0x941fb805f003d 0xe6047805c803f 0xb9c02483e3050d 0xe41cc80c70016) (w 0x1c0078023003e 0x3e00280150012 0x2c00781b100c1 0x1400a86fb0012))) (q (q (w 0x2514008893c801f 0xfc0a386110c1a 0x1c00a8005001e 0x35c13b8072800b) (w 0x24003864b0a16 0x8c470400f800a 0x1e2c1a44011800a 0x24b417383b30186)) (q (w 0x3c49588e10012 0x3e002801110be 0xf7409381ff04ed 0x1c044800f0a1a) (w 0x238402e80050012 0x9ec1134005800a 0x1954206875503ee 0x202a004c7750e3a))))) (q (q (q (q (w 0x3e426882d00fa 0xa407c840f00cd 0x24ea008c7750e3a 0x46a00ac94b0806) (w 0x1cc14c80b703d6 0x224688850b0222 0x7541178262803f 0x17bc2f281ed08da)) (q (w 0xb0c15e86590be2 0x1b5c36d84cd017a 0x157418a831d074e 0x1c3c29c805909ca) (w 0x14a011c6fb0016 0x237436a87330d0e 0x10e4365872f0cba 0x11c2014c5390f42))) (q (q (w 0x65401d4039840a 0xe4405800f093a 0x36c0738029061e 0x213438785390046) (w 0x1ec0058003108a 0xbdc2e583610df6 0xdc00884e7038e 0xe114801f07f6)) (q (w 0x33cc00480870371 0x3e114801f17e6 0x4641580751099 0x7c001800f05ee) (w 0xe00380050452 0x7c00182f70df1 0xe00380050452 0x3e00580c70b35)))) (q (q (q (w 0x36b4007802d1295 0x7e40b4855f0d46 0xbbc088805b1aa6 0x224036850b1c0a) (w 0x3e0028361000e 0x196c5e582d10d95 0x2c421884d0a72 0xdc027832905ee)) (q (w 0x386c33f8d0a803f 0x2c41580110eea 0x1d4054401185ee 0x3c00f801110c6) (w 0x1c1fd807b0006 0x14003809f000a 0xcc06a80228007 0x8ec004801904d6))) (q (q (w 0x5422280891a22 0x25041fd800500f6 0x8a40018001127e 0xc000852d000e) (w 0x33cc2af80988013 0x2c0098e1b02ce 0x1b5c16b84e0801f 0x1bfc32d8c110d96)) (q (w 0x437d800b0906 0x13c00780108027 0x2449e801304d6 0x1ec00180150002) (w 0x2600383fb000a 0x3e0ed80470669 0x224688823b1012 0x4407d86f88023)))))) (q (q (q (q (q (w 0x182c3088329127e 0x1403d80150012 0x26001800707f6 0xc004803f021d) (w 0xe0028109000a 0x344411d800f0031 0xc1a282290112 0x12004c007000a)) (q (w 0x1dd410d400f80da 0x24e432d80aa8023 0x3c42f800b0022 0x1c1fd800500f6) (w 0x24b4004892f1262 0x3e00183450006 0x8ec20a845f07f1 0x22404a850d0366))) (q (q (w 0xfbc0b880a50ef6 0x240078183068a 0x1c002800306ee 0x1da001c0050212) (w 0x5ac03480891a22 0x95414c4009841a 0x8340b58089066a 0xc0048006801f)) (q (w 0x20f2004c2f7000a 0x2407182f7001e 0x140018779000e 0xa22001c0050212) (w 0x1646f88ef0c46 0xc8c100828f0181 0x1212003c2230b8e 0x288c37788e71cba)))) (q (q (q (w 0x125c176800705de 0x237c47788e5106a 0xbdc001820105e6 0x1c1798004800f) (w 0x1e17983e8800b 0x20d2004c5091cbd 0x15dc00482f3089e 0x1c0018201000a)) (q (w 0x37cc2f44005800a 0x2240808227049e 0x20d4004c20104b6 0xc00282f30582) (w 0x3e5658e24800b 0x2fe2008c003000a 0x313404682ad0892 0x7434786a511e2))) (q (q (w 0x239400888e70c3e 0x1400582f311be 0xbcc56540118006 0x1434780110486) (w 0x3c47340118006 0x20d2007c8df0c3e 0x3c471800901f6 0x44179828911ca)) (q (w 0x19a004c003000a 0x1b9c02886f50966 0x84c3bb85771a72 0x141188009000e) (w 0x80417740058006 0x14001800786c2 0x2600d8002800b 0xf0c4734005800a))))) (q (q (q (q (w 0x196c015803c801f 0x143e640118a72 0xe0048003000e 0x116420f400585ea) (w 0x1d142ab8bdf001a 0x96402585eb0416 0xc402185c503be 0xb7c1c7830d05c2)) (q (w 0xcac197816f05da 0x5f41ef82bb07b6 0xc17c80af11ca 0x9c14b871d0212) (w 0xbe40014007800a 0x2417e83688013 0x1e0038003000a 0xe8a006c1230171))) (q (q (w 0x37e44e288e700fe 0x42400882bb09fe 0x3d41d140138a16 0x13fc0398df9138a) (w 0x4c46f40158a16 0x215a009c109092e 0xf7c473816f070a 0x4608480110656)) (q (w 0x82442b80f301b1 0xf7c19783dd02de 0x442cf40198212 0x14e4002800b0026) (w 0xfaa008c009000e 0x1400480110212 0x21400640118006 0x12242cb88df0916)))) (q (q (q (w 0x215c40a80f30126 0x424619816f02ee 0x5a42af85390016 0x30cc0b98834801b) (w 0x4ec695800d0212 0x442af85850b12 0x1c29c80050012 0x1408482a4800f)) (q (w 0xc04580070006 0x14084800306b2 0xbe41e48304800f 0x360018007000a) (w 0x185c5b1802f12c5 0x1c00689450002 0xa003c003000a 0xbe4470400d8116))) (q (q (w 0x1400380030212 0x55c1a6832a800f 0xbd4003800305fa 0x2c5c46f40118006) (w 0x9d2009c87711ce 0x1de4010401b800a 0x354068401d91ca 0x82401a80d90b3e)) (q (w 0x71c37d800b0032 0x3a00cc3dd0002 0x5446f8019005e 0xbf410b814f06e2) (w 0x1429c80070006 0x19d46358814800b 0x1d346198df302ee 0x15fc2c280670ea2))))))) (q (q (q (w 0x260c5ba8016801f 0x165c2cd848b001e 0x1d342af80070016 0x15fc2c280670ea2) (w 0x2400e8539000a 0x1600d80070022 0xc00282f900c9 0x22c00080070d4a)) (q (w 0x63447440018006 0x182c0038013000b 0xc31086290c2e 0xc30b8004801f) (w 0x317c38a8140800b 0xf1c275855f0aca 0x239c29c82071bb2 0x104305887711ca))) (q (q (w 0xd02008c0250996 0x239c43a8dd90ace 0x4443b837311ca 0x182c37d800b02c6) (w 0x1c4400186210c52 0x1a9400780650996 0x40048005000e 0x6344704001801a)) (w 0x180010012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h75 h81 h91 h106 h127 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z971 91),Z1822,(R Z2641 u123 123)⟩,⟨⟨Z183,Z3972,Z183,Z183⟩,(R u85 Z1171 85),(R u101 Z1996 101),Z2803⟩,⟨⟨Z516,Z4086,Z516,Z516⟩,(R u85 Z1475 85),(R (R Z2220 u75 75) u123 123),(R u57 Z2952 57)⟩,⟨Z791,Z1642,Z2421,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u92 92),Z1868,(R u60 Z2662 60)⟩,⟨⟨Z331,Z4009,Z331,Z331⟩,Z1217,Z2042,(R u127 Z2852 127)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4107,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1520,(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),Z2462,Z3415⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u101 Z1898 101),(R Z2695 u124 124)⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,(R Z1256 u27 27),Z2058,Z2907⟩,⟨⟨Z683,Z4127,Z683,Z683⟩,Z1545,Z2347,Z3207⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u106 106),Z2488,Z3524⟩⟩,⟨⟨⟨Z156,Z3951,Z156,Z156⟩,Z1128,(R u101 Z1938 101),Z2770⟩,⟨⟨Z475,(R Z4068 u106 106),Z475,Z475⟩,(R Z1337 u92 92),(R (R Z2140 u44 44) u170 170),(R u121 Z2932 121)⟩,⟨⟨(R Z772 u75 75),Z4149,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u127 (R u91 Z1586 91) 127),Z2383,(R u60 Z3276 60)⟩,⟨Z928,Z1797,Z2588,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3871,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z985 u81 81),(R (R Z1843 u44 44) u164 164),(R Z2646 u123 123)⟩,⟨⟨Z187,Z3976,Z187,Z187⟩,Z1190,(R u101 Z2000 101),Z2813⟩,⟨⟨Z530,Z4090,Z530,Z530⟩,(R u85 Z1487 85),Z2256,(R u121 Z2977 121)⟩,⟨Z795,(R Z1653 u92 92),(R u127 Z2427 127),Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u92 92),(R u37 Z1875 37),(R u60 Z2667 60)⟩,⟨⟨(R Z350 u69 69),Z4020,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1222,Z2046,Z2875⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4112,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,Z1530,(R u101 Z2317 101),Z3158⟩,⟨Z817,Z1723,Z2470,Z3425⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3935,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u1 Z415 1),(R Z4039 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2064,Z2911⟩,⟨⟨Z718,Z4133,Z718,Z718⟩,Z1549,Z2359,(R u127 Z3245 127)⟩,⟨Z899,Z1770,(R Z2537 u81 81),Z3599⟩⟩,⟨⟨⟨Z162,Z3955,Z162,Z162⟩,(R u21 Z1142 21),Z1958,Z2778⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2188,(R u121 Z2940 121)⟩,⟨⟨Z777,Z4155,Z777,Z777⟩,(R u91 Z1591 91),Z2391,Z3280⟩,⟨(R Z933 u81 81),Z1801,Z2592,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,Z1848,(R u60 Z2652 60)⟩,⟨⟨Z287,Z3983,Z287,Z287⟩,Z1198,Z2022,Z2838⟩,⟨⟨Z576,Z4095,Z576,Z576⟩,Z1503,(R (R Z2272 u106 106) u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z804,(R Z1657 u92 92),Z2437,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3922,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨(R Z376 u136 136),Z4024,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1226,Z2050,(R Z2885 u184 184)⟩,⟨⟨Z648,(R Z4117 u106 106),Z648,Z648⟩,Z1537,Z2330,(R Z3182 u190 190)⟩,⟨Z821,Z1728,Z2475,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 Z1299 28),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨⟨Z723,Z4137,Z723,Z723⟩,Z1553,Z2371,(R u127 Z3257 127)⟩,⟨Z920,Z1775,Z2560,Z3613⟩⟩,⟨⟨⟨Z175,Z3963,Z175,Z175⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2793⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z2194 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨Z783,(R u127 (R u91 Z1597 91) 127),Z2409,(R u127 Z3292 127)⟩,⟨Z943,Z1812,(R Z2616 u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3905,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1022,Z1862,(R u60 Z2658 60)⟩,⟨⟨(R Z298 u69 69),(R Z3995 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2029,Z2842⟩,⟨⟨(R (R Z587 u44 44) u140 140),(R Z4103 u106 106),(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,Z1513,(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨Z809,(R u37 (R u1 Z1672 1) 37),(R (R Z2457 u44 44) u176 176),Z3355⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3927,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u101 Z1892 101),Z2686⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,Z1230,Z2054,Z2890⟩,⟨⟨(R Z669 u69 69),(R Z4122 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1541,Z2341,Z3199⟩,⟨Z825,Z1750,Z2484,Z3505⟩⟩,⟨⟨⟨Z147,Z3947,Z147,Z147⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z2753⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R Z1313 u154 154),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨(R Z745 u143 143),Z4143,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1582,(R Z2378 u106 106),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z924,Z1785,(R Z2567 u178 178),Z3644⟩⟩,⟨⟨⟨Z179,Z3968,Z179,Z179⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z2797⟩,⟨⟨(R Z508 u106 106),(R Z4082 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u60 (R u28 Z1412 28) 60),Z2201,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z787,(R u28 Z1607 28),Z2415,(R u127 Z3299 127)⟩,⟨(R u91 Z967 91),Z1817,Z2626,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,Z972,(R (R Z1839 u44 44) u164 164),(R Z2642 u123 123)⟩,⟨⟨Z184,Z3973,Z184,Z184⟩,Z1182,(R u101 Z1997 101),Z2804⟩,⟨⟨Z519,Z4087,Z519,Z519⟩,(R u85 Z1478 85),(R (R Z2221 u75 75) u123 123),(R u57 Z2953 57)⟩,⟨Z792,Z1646,(R u127 Z2424 127),Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3911,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,Z1869,(R u60 Z2664 60)⟩,⟨⟨Z334,Z4013,Z334,Z334⟩,Z1219,Z2043,Z2855⟩,⟨⟨(R Z613 u75 75),Z4108,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1521,(R u101 Z2310 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z814,(R u101 (R u65 Z1703 65) 101),Z2465,Z3418⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1901 101),(R Z2697 u124 124)⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,(R u121 (R u91 Z1265 91) 121),Z2059,Z2908⟩,⟨⟨Z688,Z4128,Z688,Z688⟩,Z1546,Z2348,Z3208⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1762 u106 106),(R u57 Z2490 57),Z3525⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,Z1129,(R u101 Z1939 101),Z2771⟩,⟨⟨Z477,Z4069,Z477,Z477⟩,(R Z1338 u92 92),(R (R Z2141 u44 44) u170 170),(R u121 Z2933 121)⟩,⟨⟨(R Z773 u75 75),Z4150,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1587,Z2386,(R u60 Z3277 60)⟩,⟨Z929,Z1798,Z2589,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R (R Z1844 u44 44) u164 164),Z2647⟩,⟨⟨Z190,Z3977,Z190,Z190⟩,Z1191,Z2011,(R Z2827 u63 63)⟩,⟨⟨(R Z533 u27 27),Z4092,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u85 Z1493 85),Z2258,(R u121 Z2979 121)⟩,⟨Z796,(R Z1654 u92 92),(R u127 Z2428 127),Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1878 37),Z2674⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1223,Z2047,(R Z2880 u184 184)⟩,⟨⟨(R Z617 u92 92),(R Z4114 u106 106),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1532,(R u101 Z2320 101),(R Z3179 u190 190)⟩,⟨Z818,Z1724,Z2472,Z3427⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3936,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1084 21),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2067 57),(R u57 Z2915 57)⟩,⟨⟨Z719,Z4134,Z719,Z719⟩,Z1550,Z2365,(R u127 Z3246 127)⟩,⟨Z903,Z1771,Z2541,Z3603⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2790⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R Z2191 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z779,Z4158,Z779,Z779⟩,(R u127 (R u91 Z1592 91) 127),Z2395,(R u60 Z3281 60)⟩,⟨(R Z934 u81 81),Z1808,Z2593,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,Z1849,Z2653⟩,⟨⟨Z288,Z3987,Z288,Z288⟩,Z1200,Z2023,Z2839⟩,⟨⟨(R u28 Z577 28),Z4096,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1504,(R (R Z2273 u106 106) u124 124),(R u57 Z3013 57)⟩,⟨Z805,(R Z1658 u92 92),Z2438,Z3325⟩⟩,⟨⟨⟨Z87,Z3923,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1889 101),Z2680⟩,⟨⟨Z389,Z4025,Z389,Z389⟩,Z1227,Z2051,Z2887⟩,⟨⟨Z654,(R Z4118 u106 106),Z654,Z654⟩,Z1538,Z2335,(R Z3183 u190 190)⟩,⟨Z822,Z1729,Z2476,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z455 u75 75),Z4044,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u28 Z1300 28),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,(R (R Z1576 u27 27) u63 63),Z2375,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z921,Z1782,(R Z2562 u178 178),Z3632⟩⟩,⟨⟨⟨Z176,Z3964,Z176,Z176⟩,(R u85 Z1158 85),(R u37 Z1970 37),Z2794⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,(R u60 (R u28 Z1407 28) 60),(R (R Z2195 u44 44) u171 171),(R (R u121 Z2945 121) u123 123)⟩,⟨Z784,(R u127 (R u91 Z1598 91) 127),(R u127 Z2411 127),(R u127 Z3293 127)⟩,⟨Z946,Z1813,(R Z2618 u179 179),Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z1025,Z1865,Z2659⟩,⟨⟨Z305,Z4001,Z305,Z305⟩,Z1214,Z2030,(R u127 Z2849 127)⟩,⟨⟨Z602,Z4104,Z602,Z602⟩,Z1516,(R u37 Z2287 37),(R Z3129 u63 63)⟩,⟨Z810,(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u44 44) u176 176),Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3928,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u101 Z1894 101),Z2689⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,Z1231,Z2055,Z2891⟩,⟨⟨(R Z670 u69 69),Z4124,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1542,Z2342,Z3204⟩,⟨Z827,Z1751,Z2485,Z3506⟩⟩,⟨⟨⟨Z148,Z3948,Z148,Z148⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z2764⟩,⟨⟨Z469,Z4065,Z469,Z469⟩,Z1334,(R Z2112 u106 106),(R u57 Z2926 57)⟩,⟨⟨Z760,Z4144,Z760,Z760⟩,(R u127 Z1583 127),(R Z2380 u106 106),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z925,Z1787,Z2574,Z3645⟩⟩,⟨⟨⟨Z180,Z3969,Z180,Z180⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2798⟩,⟨⟨(R Z509 u106 106),Z4083,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u60 (R u28 Z1413 28) 60),Z2207,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z788,(R Z1630 u160 160),(R u127 Z2416 127),(R u127 Z3300 127)⟩,⟨Z968,Z1818,Z2627,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z980 91),(R (R Z1840 u44 44) u164 164),(R Z2644 u123 123)⟩,⟨⟨Z185,Z3974,Z185,Z185⟩,Z1188,(R u101 Z1998 101),Z2806⟩,⟨⟨Z521,Z4088,Z521,Z521⟩,(R u85 Z1481 85),(R (R Z2222 u75 75) u123 123),(R u57 Z2954 57)⟩,⟨Z793,Z1647,(R u127 Z2425 127),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),Z1870,(R u60 Z2665 60)⟩,⟨⟨Z335,Z4017,Z335,Z335⟩,Z1220,Z2044,Z2859⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4109,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,Z1527,(R u101 Z2311 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z815,(R u101 (R u65 Z1704 65) 101),Z2466,Z3420⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R Z2699 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),Z2060,Z2909⟩,⟨⟨Z698,Z4129,Z698,Z698⟩,Z1547,Z2353,Z3209⟩,⟨Z883,(R Z1763 u106 106),Z2511,Z3560⟩⟩,⟨⟨⟨Z160,Z3953,Z160,Z160⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2776⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,Z1339,(R (R Z2143 u44 44) u170 170),(R u121 Z2934 121)⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,(R u127 Z1588 127),Z2387,Z3278⟩,⟨(R Z930 u81 81),Z1799,Z2590,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3896,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z1845,(R u60 Z2649 60)⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,Z1192,Z2016,(R Z2830 u63 63)⟩,⟨⟨Z565,Z4093,Z565,Z565⟩,Z1496,Z2267,(R u121 Z2981 121)⟩,⟨Z797,(R Z1655 u92 92),Z2430,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),(R u37 Z1879 37),Z2676⟩,⟨⟨Z372,Z4022,Z372,Z372⟩,Z1224,Z2048,(R Z2881 u184 184)⟩,⟨⟨Z645,(R Z4115 u106 106),Z645,Z645⟩,Z1533,Z2325,(R Z3180 u190 190)⟩,⟨Z819,Z1726,Z2473,Z3471⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R u57 Z2916 57)⟩,⟨⟨Z720,Z4135,Z720,Z720⟩,Z1551,Z2369,(R u127 Z3247 127)⟩,⟨Z904,Z1773,Z2547,Z3604⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R Z1154 u151 151),(R u37 Z1960 37),Z2791⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2192 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨⟨Z780,Z4159,Z780,Z780⟩,(R u127 Z1595 127),Z2400,(R u60 Z3282 60)⟩,⟨Z936,Z1809,Z2594,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1857,(R u60 Z2655 60)⟩,⟨⟨Z293,Z3990,Z293,Z293⟩,Z1201,Z2025,(R u127 Z2840 127)⟩,⟨⟨(R u28 Z579 28),Z4099,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1507,(R (R Z2275 u106 106) u124 124),Z3105⟩,⟨Z806,Z1659,Z2444,Z3327⟩⟩,⟨⟨⟨Z88,Z3925,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1890 101),Z2683⟩,⟨⟨Z398,Z4026,Z398,Z398⟩,Z1228,Z2052,Z2888⟩,⟨⟨(R Z665 u69 69),(R Z4119 u106 106),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1539,Z2336,(R Z3184 u190 190)⟩,⟨Z823,Z1732,Z2480,Z3496⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3944,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,(R u28 Z1302 28),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z731,Z4141,Z731,Z731⟩,(R (R Z1578 u27 27) u63 63),(R Z2376 u106 106),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z922,Z1783,(R Z2563 u178 178),Z3635⟩⟩,⟨⟨⟨Z177,Z3966,Z177,Z177⟩,(R u85 Z1159 85),(R u37 Z1972 37),Z2795⟩,⟨⟨Z499,Z4080,Z499,Z499⟩,(R u60 (R u28 Z1409 28) 60),Z2197,Z2946⟩,⟨Z785,(R u127 Z1599 127),Z2413,(R u127 Z3294 127)⟩,⟨(R Z957 u27 27),Z1814,(R Z2619 u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3907 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1034,Z1866,Z2660⟩,⟨⟨Z318,Z4003,Z318,Z318⟩,Z1215,Z2031,(R u127 Z2850 127)⟩,⟨⟨Z604,Z4105,Z604,Z604⟩,Z1518,(R u37 Z2290 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u176 176),Z3390⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3929 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1073 85),(R u101 Z1895 101),Z2692⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,Z1232,Z2056,Z2899⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1543,Z2345,Z3205⟩,⟨(R u21 (R u1 Z836 1) 21),Z1754,Z2486,Z3517⟩⟩,⟨⟨⟨Z150,Z3949,Z150,Z150⟩,(R u85 Z1111 85),(R u101 Z1936 101),Z2767⟩,⟨⟨Z472,Z4066,Z472,Z472⟩,(R Z1335 u92 92),Z2135,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,(R u91 Z1584 91),(R Z2381 u106 106),Z3264⟩,⟨Z926,Z1788,Z2586,Z3651⟩⟩,⟨⟨⟨Z181,(R Z3970 u106 106),Z181,Z181⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z2799⟩,⟨⟨(R Z510 u106 106),Z4084,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u60 (R u28 Z1414 28) 60),(R Z2217 u123 123),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z789,Z1634,(R u127 Z2418 127),Z3304⟩,⟨Z969,Z1819,Z2630,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z982 91),(R (R Z1842 u44 44) u164 164),(R Z2645 u123 123)⟩,⟨⟨Z186,Z3975,Z186,Z186⟩,Z1189,(R u101 Z1999 101),Z2812⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,(R u85 Z1482 85),Z2254,(R u57 Z2956 57)⟩,⟨Z794,Z1648,Z2426,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),(R u37 Z1874 37),Z2666⟩,⟨⟨(R Z349 u69 69),Z4019,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,Z2045,Z2862⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4110,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1529,(R u101 Z2313 101),(R u121 Z3150 121)⟩,⟨Z816,Z1712,Z2468,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),Z1905,Z2700⟩,⟨⟨(R u1 Z414 1),Z4038,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1271 121),Z2061,Z2910⟩,⟨⟨Z700,Z4131,Z700,Z700⟩,Z1548,Z2358,Z3210⟩,⟨Z898,Z1765,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,(R u21 Z1133 21),Z1957,Z2777⟩,⟨⟨Z479,Z4071,Z479,Z479⟩,(R Z1340 u92 92),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R Z775 u75 75),Z4154,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u127 Z1589 127),Z2389,Z3279⟩,⟨(R Z932 u81 81),Z1800,Z2591,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3897,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1012 u148 148),Z1846,Z2650⟩,⟨⟨Z285,Z3981,Z285,Z285⟩,Z1196,Z2019,(R u127 Z2837 127)⟩,⟨⟨Z566,Z4094,Z566,Z566⟩,Z1500,(R (R Z2270 u106 106) u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z798,Z1656,Z2435,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1052 21),(R u37 Z1882 37),Z2677⟩,⟨⟨(R Z374 u136 136),(R Z4023 u106 106),(R Z374 u136 136),(R Z374 u136 136)⟩,Z1225,Z2049,(R Z2884 u184 184)⟩,⟨⟨Z647,(R Z4116 u106 106),Z647,Z647⟩,Z1536,Z2329,(R Z3181 u190 190)⟩,⟨Z820,Z1727,Z2474,Z3475⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,(R u57 Z2074 57),(R u57 Z2917 57)⟩,⟨⟨Z721,Z4136,Z721,Z721⟩,Z1552,Z2370,(R u127 Z3252 127)⟩,⟨Z908,Z1774,Z2553,Z3612⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2792⟩,⟨⟨Z491,Z4075,Z491,Z491⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R Z2193 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨⟨Z781,Z4163,Z781,Z781⟩,(R u91 Z1596 91),(R Z2406 u63 63),(R u60 Z3283 60)⟩,⟨Z942,Z1811,(R Z2615 u179 179),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,Z1859,(R u60 Z2656 60)⟩,⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2028,(R u127 Z2841 127)⟩,⟨⟨(R u28 Z582 28),Z4100,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1510,Z2276,(R u57 Z3111 57)⟩,⟨Z808,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u44 44) u176 176),Z3328⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3926,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u101 Z1891 101),Z2685⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,Z1229,Z2053,Z2889⟩,⟨⟨(R Z668 u69 69),(R Z4120 u106 106),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1540,Z2340,Z3193⟩,⟨Z824,Z1735,Z2482,Z3501⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,Z1305,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z743,Z4142,Z743,Z743⟩,(R u91 Z1580 91),(R Z2377 u106 106),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z923,Z1784,(R Z2565 u178 178),Z3639⟩⟩,⟨⟨⟨Z178,Z3967,Z178,Z178⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2796⟩,⟨⟨Z502,(R Z4081 u106 106),Z502,Z502⟩,(R u60 (R u28 Z1410 28) 60),Z2198,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z786,Z1606,(R u127 Z2414 127),(R u127 Z3298 127)⟩,⟨(R Z962 u27 27),Z1815,(R Z2620 u179 179),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1036 u92 92),Z1867,(R u60 Z2661 60)⟩,⟨⟨(R Z326 u5 5),Z4006,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1216,Z2034,Z2851⟩,⟨⟨Z609,Z4106,Z609,Z609⟩,Z1519,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨Z812,(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u176 176),Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1896 101),(R Z2694 u124 124)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,Z1235,Z2057,Z2906⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,Z1544,Z2346,Z3206⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,Z2487,Z3521⟩⟩,⟨⟨⟨Z151,(R Z3950 u106 106),Z151,Z151⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2768⟩,⟨⟨Z474,Z4067,Z474,Z474⟩,(R Z1336 u92 92),(R (R Z2138 u44 44) u170 170),(R u121 Z2931 121)⟩,⟨⟨(R Z771 u75 75),Z4148,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u91 Z1585 91),Z2382,(R u60 Z3275 60)⟩,⟨Z927,Z1796,Z2587,Z3661⟩⟩,⟨⟨⟨Z182,Z3971,Z182,Z182⟩,(R u85 Z1170 85),(R u101 Z1995 101),Z2802⟩,⟨⟨(R Z511 u106 106),Z4085,(R Z511 u106 106),(R Z511 u106 106)⟩,(R u21 Z1456 21),(R (R Z2219 u75 75) u123 123),(R u57 Z2951 57)⟩,⟨Z790,Z1635,(R u127 Z2420 127),Z3305⟩,⟨(R u91 Z970 91),Z1821,Z2639,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
