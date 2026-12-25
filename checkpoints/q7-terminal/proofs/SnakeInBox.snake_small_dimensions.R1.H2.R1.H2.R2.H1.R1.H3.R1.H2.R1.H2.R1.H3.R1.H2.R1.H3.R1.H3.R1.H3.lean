import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit112446
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 3, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 3, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit112446
namespace Q7.Orbit112446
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
    (ports : Ports p a b c d e len = [0, 3, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit112446
namespace Cert112446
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
end Cert112446
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Cert112446
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 8)) (.fork (leaf 136) (leaf 1677860873)))) (.fork (.fork (.fork (leaf 2751602697) (leaf 4899086345)) (.fork (leaf 2751668233) (leaf 4899151881))) (.fork (.fork (leaf 653654102883281469556400373764) (leaf 10268844169)) (.fork (leaf 11342585993) (leaf 13490069641))))) (.fork (.fork (.fork (.fork (leaf 11342651529) (leaf 13490135177)) (.fork (leaf 13490266249) (leaf 60452489771366542537179268))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 112711552966797)) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))))))
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 113811198828687)) (.fork (leaf 6420178585566483398790) (leaf 7600770206283894702214))))) (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (.fork (leaf 18143082831881) (leaf 26939175854089)) (.fork (leaf 44531361898505) (leaf 18143082815497)))) (.fork (.fork (.fork (leaf 26939175837705) (leaf 44531361882121)) (.fork (leaf 26940249612297) (leaf 44532435656713))) (.fork (.fork (leaf 44533509398537) (leaf 82209907429036952849072140)) (.fork (leaf 79724190736521) (leaf 88520417992841))))))
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 88520417976457) (leaf 97316510998665))) (.fork (.fork (leaf 114908697043081) (leaf 97317584773257)) (.fork (leaf 114909770817673) (leaf 114910844559497)))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 45631141994499) (leaf 14844950634499)) (.fork (leaf 28039090167811) (leaf 45631276212227))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416425328771) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29139004465171) (leaf 46731190509587))))))
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (.fork (leaf 46732801187861) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (.fork (leaf 86321931657363) (leaf 99516071190675)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 117110136283283) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230218758660702340))) (.fork (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 30238650327059) (leaf 47830836371475))) (.fork (.fork (leaf 47832446984211) (leaf 47832447049751)) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))))
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 6715326495144419672198))) (.fork (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551489900678) (leaf 1253401))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 18143619768329)) (.fork (leaf 31337759301641) (leaf 48929945346057))) (.fork (.fork (leaf 18143619751945) (leaf 31337759285257)) (.fork (leaf 48929945329673) (leaf 31338296188937)))) (.fork (.fork (.fork (leaf 48930482233353) (leaf 48932092846089)) (.fork (leaf 84122774184073) (leaf 88520954929289))) (.fork (.fork (leaf 101715094462601) (leaf 119307280507017)) (.fork (leaf 88520954912905) (leaf 101715094446217))))))
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 101715631349897)) (.fork (leaf 119307817394313) (leaf 119309428007049))) (.fork (.fork (leaf 7969822190145161576596) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771)))) (.fork (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 85232590831888008332066826))))) (.fork (.fork (.fork (.fork (leaf 85232590957988797898440714) (leaf 85232590957989897410068490)) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120407060603027) (leaf 120409073885339)))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 120409073868947))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))))))
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043618172539877081226) (leaf 1286173)) (.fork (leaf 18143888236565) (leaf 18143888236557))) (.fork (.fork (leaf 33537319477275) (leaf 51129505521691)) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 18143888187405) (leaf 33537319477269))) (.fork (.fork (leaf 51129505521685) (leaf 51129505521677)) (.fork (leaf 51131384602653) (leaf 51129237020685))))) (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (.fork (leaf 103914654638235) (leaf 121506840682651)) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))))))
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521223348365) (leaf 103914654638229)) (.fork (leaf 121506840682645) (leaf 121506840682637))) (.fork (.fork (leaf 121508719763613) (leaf 103914386137229)) (.fork (leaf 121506572181645) (leaf 121508719730837)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 18144022454295)))))
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 18144022421519) (leaf 34636831121431))) (.fork (.fork (leaf 52229017165847) (leaf 52229017165839)) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52228882882575)) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 88521357615255))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 105014166282395)) (.fork (leaf 122606352326811) (leaf 88521357582479))) (.fork (.fork (leaf 105014166282391) (leaf 122606352326807)) (.fork (leaf 122606352326799) (leaf 87421577519247)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 122608365592719) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673)))) (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342732825))))))
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768)))) (.fork (.fork (.fork (leaf 87046201075363972919787536) (leaf 88521357631633)) (.fork (leaf 106113677910173) (leaf 123705863954589))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (.fork (leaf 7084274890716363292816) (leaf 8264866511433774596240)) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624741008))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))))))
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 28040164040707) (leaf 54428443107331))) (.fork (.fork (leaf 28040432476163) (leaf 54428711542787)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 55528894308389)))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))))))
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (.fork (leaf 125906229469349) (leaf 125906229502117)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188)))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 8412526040113757855876)) (.fork (leaf 1368103) (leaf 30239321546787))) (.fork (.fork (leaf 56627600613411) (leaf 30239724216359)) (.fork (leaf 56628003282983) (leaf 56628540153895)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 30239724199971) (leaf 56628003266595)) (.fork (leaf 56628540137507) (leaf 56628540203047))) (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)))) (.fork (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005338427555) (.fork (leaf 127005875298467) (leaf 127005875364007))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6715398561535624495238) (leaf 8486285992611741450374)) (.fork (leaf 8486322021408760414342) (leaf 8486322024707362447494))) (.fork (.fork (leaf 8486322024707295297670) (leaf 1384489)) (.fork (leaf 22542605918217) (leaf 26940786663433)))) (.fork (.fork (.fork (leaf 31338833174537) (leaf 57727112241161)) (.fork (leaf 26940786647049) (leaf 31338833158153))) (.fork (.fork (leaf 57727112224777) (leaf 31339370061833)) (.fork (leaf 57727649128457) (leaf 57728185999369))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 92919941079177)) (.fork (leaf 97318121824393) (leaf 101716168335497))) (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 101716168319113) (leaf 128104447385737)))) (.fork (.fork (.fork (leaf 101716705222793) (leaf 128104984289417)) (.fork (leaf 128105521160329) (leaf 8560118009301034123428))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 32438747504683) (leaf 32438613270563))))))
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129204227498147) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129204361715875))))) (.fork (.fork (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 33538393350187)) (.fork (leaf 26941055131661) (leaf 59926672416811))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 59927477723179) (leaf 59926403964941))))))
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 33538393350181) (leaf 26941055082509)) (.fork (leaf 59926672416805) (leaf 59927477755949))) (.fork (.fork (leaf 59926672416781) (leaf 33538124849165)) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 103915728511147) (leaf 97318390292621))))) (.fork (.fork (.fork (.fork (leaf 130304007577771) (leaf 103915460059301)) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 103915728511141) (leaf 97318390243469)))) (.fork (.fork (.fork (leaf 130304007577765) (leaf 130304812916909)) (.fork (leaf 130304007577741) (leaf 130304812884133))) (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))))))
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 26941189349415) (leaf 26941189349391)) (.fork (leaf 61026184060971) (leaf 34637904994343)))) (.fork (.fork (.fork (leaf 26941189316623) (leaf 61026184060967)) (.fork (leaf 61027123601455) (leaf 61026184060943))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61027123585067) (leaf 61026049810447)))))
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 105015240155307) (leaf 97318524510351)) (.fork (leaf 131403519221931) (leaf 105015240155303))) (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 105015240155279) (.fork (leaf 131404458762415) (leaf 131403519221903))))))
def RootsLLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRR
def trieLLRRRR : Replay.Store := .fork trieLLRRRRL trieLLRRRRR
def RootsLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRR
def trieLLRRR : Replay.Store := .fork trieLLRRRL trieLLRRRR
def RootsLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRR
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def RootsLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def RootsLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def RootsLL (f : Nat → Bool) : Prop := Replay.Claims f trieLL
def trieLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (.fork (leaf 131404458746027) (leaf 131403384971407)) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 62125695688749) (leaf 35737416622121)) (.fork (leaf 62125695688745) (leaf 35737416622097)))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (leaf 62125695672361))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (leaf 62126769446953))))))
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 91880723694654925561987088)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491159056))) (.fork (.fork (leaf 91882494649641645356941328) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 106114751783081)) (.fork (leaf 132503030849705) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 132503030849681)) (.fork (leaf 106114751766697) (leaf 132503030833321))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 132504104607913))) (.fork (.fork (leaf 132504104607889) (leaf 7084346957107568115856)) (.fork (leaf 8855301943827497320616) (leaf 8855234388183685070992)))) (.fork (.fork (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096)) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707))))))
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 1482805) (leaf 33538930286643))) (.fork (.fork (leaf 31339638579221) (leaf 29140480991253)) (.fork (leaf 33538930286629) (leaf 33538930286613))))) (.fork (.fork (.fork (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 134702859493557)) (.fork (leaf 101716973625493) (leaf 134702591025317))) (.fork (.fork (leaf 134702591025301) (leaf 103915996881045)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))))))
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 1499191) (leaf 34638441930803)) (.fork (leaf 31339772796967) (leaf 31339772796951)))) (.fork (.fork (.fork (leaf 34638441930791) (leaf 34638441930775)) (.fork (leaf 65425170178103) (leaf 31339772698647))) (.fork (.fork (leaf 34638307680279) (leaf 30239992635415)) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015777091751)) (.fork (leaf 105015777091735) (leaf 135802505339063)))) (.fork (.fork (.fork (leaf 101717107859607) (leaf 135802102669479)) (.fork (leaf 135802102669463) (leaf 105015642742935))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 31339772813353))) (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119913) (leaf 66524279119897))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 94298575369917379513745432) (leaf 94300641405253634983526424))) (.fork (.fork (leaf 94300641436780481776779288) (leaf 94300641436780481642561560)) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145))))))
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136901614280873) (leaf 136901614280857))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594024)))) (.fork (.fork (.fork (leaf 9150449853405433594008) (leaf 9150418326558640242840)) (.fork (leaf 9150449853405433495704) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 67624193466427)) (.fork (leaf 34638576115755) (leaf 34638576050203))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 105016045559979)))) (.fork (.fork (.fork (leaf 138001528627387) (leaf 103916399583387)) (.fork (leaf 138001394393259) (leaf 138001394393243))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610987)) (.fork (leaf 138001528610971) (leaf 138001260044443))))))
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (leaf 35738222026797)))) (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899516968988))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891))))))
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 103915996946589) (leaf 139100905971885)) (.fork (leaf 139100905971869) (leaf 139100905906333)))))
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7084401006900703232156) (leaf 9298023808194401697964)) (.fork (leaf 9298023808194401697948) (leaf 9298023808194401632412))) (.fork (.fork (leaf 9298010295745849426076) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244535)))) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356244511)) (.fork (leaf 69823350956091) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 34638576148511)) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 69823216672799) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (leaf 96114251527134608856891438))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309487)))) (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))))))
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 7084410014100092207262)) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (.fork (leaf 9371810785588751483038) (leaf 9371810785588483047582)) (.fork (leaf 9371806279240076607646) (leaf 1581121)))) (.fork (.fork (.fork (leaf 35738356260921) (leaf 35738356260913)) (.fork (leaf 35738356228129) (leaf 35737953509409))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 106115691421881) (leaf 106115691421873))) (.fork (.fork (leaf 106115691421857) (leaf 141300197744829)) (.fork (leaf 106115691389105) (leaf 106115691389089)))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 106115691323553)) (.fork (leaf 141300197744817) (leaf 141300197744801))) (.fork (.fork (leaf 106115557171377) (leaf 106115557171361)) (.fork (leaf 141300197728441) (leaf 106115557105825))))))
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141300197728433) (leaf 141300197728417)) (.fork (leaf 106115288670369) (leaf 141300197695665))) (.fork (.fork (leaf 141300197695649) (leaf 141300197630113)) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)))) (.fork (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))) (.fork (.fork (leaf 8412670172895966150788) (leaf 1630279)) (.fork (leaf 47834058006599) (leaf 56630151028807))))))
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 56630687899719) (leaf 56630687948871)) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 127008023060679) (leaf 127008023109831)))) (.fork (.fork (.fork (leaf 7896134315035445444742) (leaf 8486430125394151096454)) (.fork (leaf 8486466154191170060422) (leaf 8486466157489704943750))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 44535120453641) (leaf 48933166964745)))))
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 48933166948361) (leaf 57729259970569))) (.fork (.fork (leaf 48933703852041) (leaf 57729796874249)) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 114912455614601)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 119311039013001))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 128107668906121)) (.fork (leaf 8560262142083443769540) (leaf 74))) (.fork (.fork (leaf 202) (leaf 5302231115)) (.fork (leaf 6107537483) (leaf 7181279307)))) (.fork (.fork (.fork (leaf 6107553867) (leaf 7181295691)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 14698537163))))) (.fork (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))))))
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (.fork (leaf 61028331806795) (leaf 44535523139599)) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858300615)) (.fork (leaf 122609573945547) (leaf 131405666967755)))) (.fork (.fork (.fork (leaf 114912858300559) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 131405532717199) (leaf 8781650092566125265038))))))
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 62127843434569) (leaf 62128917192783))) (.fork (.fork (leaf 53331750412305) (leaf 62127843434513)) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712))))) (.fork (.fork (.fork (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461298454544)) (.fork (leaf 101553901350691461164236816) (leaf 123709085573321))) (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))))
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906966672) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 63228026216531)))) (.fork (.fork (.fork (leaf 63227757748243) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))))
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076883) (leaf 48933972369477))) (.fork (.fork (leaf 48933972369429) (leaf 51132995625029)) (.fork (leaf 51132995624981) (leaf 46734814781461)))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 48933972254741) (leaf 51132995510293))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def RootsLRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRR
def trieLRRRRR : Replay.Store := .fork trieLRRRRRL trieLRRRRRR
def RootsLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRR
def trieLRRRR : Replay.Store := .fork trieLRRRRL trieLRRRRR
def RootsLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRR
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def RootsLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def RootsLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def RootsLR (f : Nat → Bool) : Prop := Replay.Claims f trieLR
def trieL : Replay.Store := .fork trieLL trieLR
def RootsL (f : Nat → Bool) : Prop := Replay.Claims f trieL
def trieRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510599237843)) (.fork (leaf 119311307530437) (leaf 119311307530389))) (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 117112149942421) (leaf 121510599237829)))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 121510330671253) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721043) (leaf 48934106587207))) (.fork (.fork (leaf 48934106587159) (leaf 52232775721031)) (.fork (leaf 65427317923927) (leaf 52232775720983)))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 52232641470535)) (.fork (leaf 52232641470487) (leaf 47834326425623))) (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003))) (.fork (.fork (leaf 119311441748167) (leaf 119311441748119)) (.fork (leaf 122610110881991) (leaf 135804653084887)))) (.fork (.fork (.fork (leaf 122610110881943) (leaf 119311441649815)) (.fork (leaf 135804250415255) (leaf 122609976631495))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 9076798002144061571270))))) (.fork (.fork (.fork (.fork (leaf 8191327264458147414166) (leaf 9076798002144061571222)) (.fork (leaf 9076770979996205891734) (leaf 9076798002144061472918))) (.fork (.fork (leaf 9076798001593970114710) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 48934106603593)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 66526426882073) (leaf 53332287332425))))))
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912)))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (leaf 52233044189259))))))
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398278219) (leaf 51133398212635)) (.fork (leaf 52232909905995) (leaf 67626341195851))) (.fork (.fork (leaf 52232909840411) (leaf 50033349713947)) (.fork (leaf 67626072629275) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 138003542139083) (leaf 121510733373595))) (.fork (.fork (leaf 122610245066955) (leaf 138003676356811)) (.fork (leaf 122610245001371) (leaf 120410684874907)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 53332555817045))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 51133398294557)))) (.fork (.fork (.fork (leaf 68725718605853) (leaf 53332555767885)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)))) (.fork (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 53332690034775))) (.fork (.fork (leaf 69825498701915) (leaf 53332690034719)) (.fork (leaf 53332690001999) (leaf 69825498701911))))))
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451415) (leaf 69825364451359)) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664121374))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679)))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579599)) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (.fork (leaf 140202699514015) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161194654))))))
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332690018385) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555800609) (leaf 53332555735073))) (.fork (.fork (leaf 53332287299617) (leaf 70925010214945)) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 141302345490653) (leaf 123710025212065)))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123710025179297) (leaf 141302345490641))) (.fork (.fork (leaf 123710025113761) (leaf 141302345490593)) (.fork (leaf 123709890961617) (leaf 141302345474265))))))
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 141302345474257)) (.fork (leaf 123709890896033) (leaf 141302345474209))) (.fork (.fork (leaf 123709622460577) (leaf 141302345441441)) (.fork (leaf 141302345375905) (leaf 9445746397716005191888)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (leaf 63229100073059)))))
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 63228831621155) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930430971973) (leaf 59930430971941)) (.fork (leaf 57731139018789) (leaf 59930162274341))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (.fork (leaf 130307766132933) (leaf 130307766132901)) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029942616135) (leaf 61029942616103))))))
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 61029808365607) (leaf 56631493189671))) (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798918)) (.fork (leaf 108203214782563847118798886) (leaf 108202919607636519910162470)))) (.fork (.fork (.fork (leaf 108203214755541699262988326) (leaf 108203214782563847118569510)) (.fork (leaf 108203214782563297027211302) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407277777095) (leaf 131407277777063))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 135805726941351)) (.fork (leaf 131407143297191) (leaf 9076870068535266394310)))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 8781695141208057757862)) (.fork (leaf 9076843046387410583718) (leaf 9076870068535266164902))) (.fork (.fork (leaf 9076870067985174806694) (leaf 1908841)) (.fork (leaf 62129454243941) (leaf 66527500755045))))))
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731273498697) (leaf 57731273498665)) (.fork (leaf 66528037642343) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 66527500755017)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205353373736) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 128108608659657))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 136905372803273))))))
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084363)))) (.fork (.fork (.fork (leaf 59930565173323) (leaf 59930564976683)) (.fork (leaf 61030076801099) (leaf 61030076604459))) (.fork (.fork (leaf 58830516477995) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283)))))
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 62129722712109))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348)) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))))))
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129856929895) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (.fork (leaf 69826438324327) (leaf 61030076833839)) (.fork (leaf 69826438324271) (leaf 69826438291535))) (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))))) (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 140203773485287))) (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452495) (leaf 140203773452463))))))
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 9372026984762366017742) (leaf 9372026984762366017710))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129856716849) (leaf 62129722695761))))) (.fork (.fork (.fork (.fork (leaf 62129722695729) (leaf 70926084186193)) (.fork (leaf 62129722499121) (leaf 62129454063665))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 141303419363561) (leaf 132507192074449))))))
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192074417) (leaf 141303419363537)) (.fork (leaf 141303419363505) (leaf 132507191877809))) (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 132507057856689) (leaf 141303419347121)))) (.fork (.fork (.fork (leaf 132507057660081) (leaf 141303419314385)) (.fork (leaf 141303419314353) (leaf 132506789224625))) (.fork (.fork (leaf 141303419117745) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))))
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))))
def RootsRLRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRR
def trieRLRRRR : Replay.Store := .fork trieRLRRRRL trieRLRRRRR
def RootsRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRR
def trieRLRRR : Replay.Store := .fork trieRLRRRL trieRLRRRR
def RootsRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRR
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def RootsRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def RootsRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def RootsRL (f : Nat → Bool) : Prop := Replay.Claims f trieRL
def trieRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083))))))
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215895) (leaf 65428660215863))) (.fork (.fork (leaf 65428660084791) (leaf 113039213253971785714155574)) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376855)) (.fork (leaf 135805995376823) (leaf 135805995245751))))))
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 66528440295513) (leaf 66528440295481))) (.fork (.fork (leaf 70926621122617) (leaf 66528306077753)) (.fork (leaf 66528305946681) (leaf 70926621024345)))) (.fork (.fork (.fork (leaf 70926621024313) (leaf 70926620893241)) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956300009)) (.fork (leaf 141303956299993) (leaf 141303956299961))) (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 141303956283625)))) (.fork (.fork (.fork (leaf 141303956283609) (leaf 141303956283577)) (.fork (leaf 136905641238745) (leaf 136905641238713))) (.fork (.fork (leaf 136905641107641) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))))))
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315)))) (.fork (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 9372081034554964132026) (leaf 2072701))) (.fork (.fork (leaf 70926889607277) (leaf 70926889607261)) (.fork (leaf 70926889492573) (.fork (leaf 70926889492541) (leaf 68727329366109))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329235005) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 141304224768221)) (.fork (leaf 141304224768189) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 141304224719085) (leaf 141304224719037))))) (.fork (.fork (.fork (.fork (leaf 141304224653533) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104664527069))) (.fork (.fork (leaf 139104664395965) (leaf 139104127525053)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 70927023726687) (leaf 69827243663455))))))
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 69826438225983) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 141304358985919))) (.fork (.fork (leaf 141304358953199) (leaf 141304358953183)) (.fork (leaf 141304358953151) (leaf 141304358887647))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 141304358756543)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 140204310388959)) (.fork (leaf 140204310257855) (leaf 140203773386943)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))))))
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 116061638510497148659695680))) (.fork (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144)) (.fork (leaf 116061638501487749844697152) (leaf 141304359002361)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969585))) (.fork (.fork (leaf 141304358969569) (leaf 141304358969537)) (.fork (leaf 141304358904033) (leaf 141304358904001))))))
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751857)) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)))))
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3227913) (leaf 3260681)) (.fork (leaf 3293449) (leaf 3326217)))) (.fork (.fork (.fork (leaf 3178765) (leaf 3195149)) (.fork (leaf 3244301) (leaf 3260685))) (.fork (.fork (leaf 3293453) (leaf 3326221)) (.fork (leaf 3162383) (leaf 3211535))))) (.fork (.fork (.fork (.fork (leaf 3375377) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3391763))) (.fork (.fork (leaf 3424531) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3227925)))) (.fork (.fork (.fork (leaf 3277077) (leaf 3162391)) (.fork (leaf 3211543) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3162395)) (.fork (leaf 3195163) (leaf 3244315))))))
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3178785))) (.fork (.fork (leaf 3244321) (leaf 3277089)) (.fork (leaf 3359011) (leaf 3391779))))) (.fork (.fork (.fork (.fork (leaf 3424547) (leaf 3178789)) (.fork (leaf 3195173) (leaf 3227941))) (.fork (.fork (leaf 3309861) (leaf 3326245)) (.fork (leaf 3162407) (leaf 3211559)))) (.fork (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3375401) (leaf 3424553))) (.fork (.fork (leaf 3162411) (leaf 3244331)) (.fork (leaf 3260715) (leaf 3309867))))))
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3408175) (leaf 3440943)))) (.fork (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3178801) (leaf 3211569))) (.fork (.fork (leaf 3244337) (leaf 3309873)) (.fork (leaf 3375413) (leaf 3391797))))) (.fork (.fork (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3473719)))) (.fork (.fork (.fork (leaf 3506487) (leaf 3522871)) (.fork (leaf 3178809) (leaf 3211577))) (.fork (.fork (leaf 3227961) (leaf 3277113)) (.fork (leaf 3309881) (leaf 3359035))))))
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3178813)) (.fork (leaf 3162431) (leaf 3211583)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))))
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3195205)) (.fork (leaf 3227973) (leaf 3260741))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3457353)))) (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3457357) (.fork (leaf 3408207) (leaf 3440975))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457359) (leaf 3178833)) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3342673) (leaf 3195219)) (.fork (leaf 3227987) (leaf 3277139)))) (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))))) (.fork (.fork (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287))) (.fork (.fork (leaf 3178841) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3178845)))) (.fork (.fork (.fork (leaf 3277149) (leaf 3162463)) (.fork (leaf 3211615) (leaf 3244383))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3375457) (leaf 3408225))))))
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3195235)) (.fork (leaf 3309923) (leaf 3342691)))) (.fork (.fork (.fork (leaf 3375461) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381))) (.fork (.fork (leaf 3539301) (leaf 3359079)) (.fork (leaf 3408231) (leaf 3424615))))) (.fork (.fork (.fork (.fork (leaf 3457383) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3342697))) (.fork (.fork (leaf 3359083) (leaf 3391851)) (.fork (leaf 3178861) (leaf 3195245)))) (.fork (.fork (.fork (leaf 3244397) (leaf 3260781)) (.fork (leaf 3309933) (leaf 3162479))) (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3375473))))))
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3473779)))) (.fork (.fork (.fork (leaf 3506547) (leaf 3539315)) (.fork (leaf 3211639) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 3178881))) (.fork (.fork (leaf 3211649) (leaf 3244417)) (.fork (leaf 3277185) (leaf 3342721)))) (.fork (.fork (.fork (leaf 5) (leaf 133)) (.fork (leaf 7) (leaf 135))) (.fork (.fork (leaf 11) (leaf 139)) (.fork (leaf 1277980) (leaf 1294366)))))
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1409068) (leaf 1425454)) (.fork (leaf 1474612) (leaf 1490998))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1736788) (leaf 1753174)) (.fork (leaf 1835104) (leaf 1867876))) (.fork (.fork (leaf 1884262) (leaf 1966192)) (.fork (leaf 2031736) (.fork (leaf 2064508) (leaf 2080894))))))
def RootsRRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRR
def trieRRRRRR : Replay.Store := .fork trieRRRRRRL trieRRRRRRR
def RootsRRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRR
def trieRRRRR : Replay.Store := .fork trieRRRRRL trieRRRRRR
def RootsRRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRR
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def RootsRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def RootsRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def RootsRR (f : Nat → Bool) : Prop := Replay.Claims f trieRR
def trieR : Replay.Store := .fork trieRL trieRR
def RootsR (f : Nat → Bool) : Prop := Replay.Claims f trieR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert112446
namespace Cert112446
open Q7.Orbit112446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 3, 36, 56]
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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
end Cert112446
namespace Q7.Orbit112446
open Cert112446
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
end Q7.Orbit112446
namespace Q7.Orbit112446
open Cert112446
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
end Q7.Orbit112446
namespace Q7.Orbit112446
open Cert112446
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 36 56 = [1, 1, 2, 4, 4, 6] := by decide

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
end Q7.Orbit112446
namespace Cert112446
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.pinC 3 0 (by decide))⟩, ⟨(m.pinC 3 1 (by decide)), (m.upC 3 0 [7, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [7, 19] (by decide)), (m.upC 3 0 [7, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19] (by decide)), (m.upC 3 0 [11, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [7, 11] (by decide))⟩, ⟨(m.upC 3 1 [7, 19] (by decide)), (m.upC 3 1 [7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [11, 19] (by decide)), (m.upC 3 1 [11, 35] (by decide))⟩, ⟨(m.upC 3 1 [19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 13, 21] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩, ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [7, 14, 22] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [7, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 3, 15] (by decide)), (m.upC 7 0 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 39] (by decide)), (m.upC 7 0 [5, 3, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [5, 3, 23] (by decide)), (m.upC 7 0 [5, 3, 39] (by decide))⟩, ⟨(m.upC 7 0 [3, 15, 23] (by decide)), (m.upC 7 0 [3, 15, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [3, 23, 39] (by decide)), (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 3, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [5, 3, 15] (by decide)), (m.upC 7 1 [5, 3, 23] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 15, 23] (by decide))⟩, ⟨(m.upC 7 1 [3, 15, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 0, 24] (by decide)), (m.upC 8 0 [10, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩, ⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)), (m.upC 8 1 [9, 10, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [9, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 40] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [10, 0, 24] (by decide)), (m.upC 8 1 [10, 0, 40] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)), (m.upC 9 1 [8, 11, 25] (by decide))⟩, ⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [8, 14, 26] (by decide)), (m.upC 10 0 [8, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [8, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : RootsLLLLR f :=
  ⟨linkRootsLLLLRL m, linkRootsLLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : RootsLLLL f :=
  ⟨linkRootsLLLLL m, linkRootsLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLL {f : Assignment} (m : Model f) : RootsLLLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩, ⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 27] (by decide)), (m.upC 11 0 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.upC 11 0 [3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 15, 3] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 3] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [15, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [15, 3, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 8] (by decide)), (m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 8, 44] (by decide)), (m.upC 12 0 [13, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)), (m.upC 12 0 [14, 28, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 8] (by decide)), (m.upC 12 1 [13, 14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)), (m.upC 12 1 [13, 8, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 8, 44] (by decide)), (m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)), (m.upC 12 1 [14, 8, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 28, 44] (by decide)), (m.upC 12 1 [8, 28, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)), (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 9] (by decide)), (m.upC 13 0 [12, 15, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 15, 29] (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 5] (by decide)), (m.upC 13 0 [15, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [15, 9, 45] (by decide)), (m.upC 13 0 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)), (m.upC 13 1 [12, 15, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)), (m.upC 13 1 [15, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [15, 9, 45] (by decide)), (m.upC 13 1 [15, 5, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [15, 29, 45] (by decide)), (m.upC 13 1 [9, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [9, 5, 45] (by decide)), (m.upC 13 1 [9, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩, ⟨(m.upC 14 0 [15, 10, 6] (by decide)), (m.upC 14 0 [15, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [15, 10, 46] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [10, 6, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)), (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : RootsLLLRR f :=
  ⟨linkRootsLLLRRL m, linkRootsLLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : RootsLLLR f :=
  ⟨linkRootsLLLRL m, linkRootsLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : RootsLLL f :=
  ⟨linkRootsLLLL m, linkRootsLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLL {f : Assignment} (m : Model f) : RootsLLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 12, 6] (by decide)), (m.upC 14 1 [15, 12, 30] (by decide))⟩, ⟨(m.upC 14 1 [15, 12, 46] (by decide)), (m.upC 14 1 [15, 10, 6] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 10, 30] (by decide)), (m.upC 14 1 [15, 10, 46] (by decide))⟩, ⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)), (m.upC 14 1 [10, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 11] (by decide)), (m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)), (m.upC 15 0 [14, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 31, 47] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)), (m.upC 15 0 [13, 7, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide)), (m.upC 15 1 [14, 13, 7] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 31] (by decide)), (m.upC 15 1 [14, 13, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)), (m.upC 15 1 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)), (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 24, 0] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [20, 24, 0] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)), (m.upC 16 1 [17, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 20, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 24, 0] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [16, 21, 25] (by decide)), (m.upC 17 0 [16, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)), (m.upC 17 1 [16, 19, 25] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 49] (by decide)), (m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)), (m.upC 17 1 [16, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 16, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 16, 50] (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [16, 22, 26] (by decide)), (m.upC 18 0 [16, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [16, 26, 50] (by decide)), (m.upC 18 0 [22, 26, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)), (m.upC 18 1 [19, 16, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [16, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [16, 22, 50] (by decide)), ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : RootsLLRLR f :=
  ⟨linkRootsLLRLRL m, linkRootsLLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : RootsLLRL f :=
  ⟨linkRootsLLRLL m, linkRootsLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLL {f : Assignment} (m : Model f) : RootsLLRRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 27, 3] (by decide)), (m.upC 19 0 [18, 3, 51] (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 3] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)), (m.upC 19 0 [23, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [23, 3, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 3] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 3] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [23, 27, 3] (by decide)), (m.upC 19 1 [23, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 22, 16] (by decide))⟩, ⟨(m.upC 20 0 [21, 22, 28] (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩, ⟨(m.upC 20 0 [22, 16, 28] (by decide)), (m.upC 20 0 [22, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)), (m.upC 20 1 [21, 22, 28] (by decide))⟩, ⟨(m.upC 20 1 [21, 22, 52] (by decide)), (m.upC 20 1 [21, 16, 28] (by decide))⟩⟩, ⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)), (m.upC 20 1 [21, 28, 52] (by decide))⟩, ⟨(m.upC 20 1 [22, 16, 28] (by decide)), (m.upC 20 1 [22, 16, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)), (m.upC 20 1 [16, 28, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)), (m.upC 21 0 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 5] (by decide)), (m.upC 21 0 [20, 23, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [20, 29, 53] (by decide)), (m.upC 21 0 [20, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 0 [17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 29] (by decide)), (m.upC 21 1 [20, 23, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)), (m.upC 21 1 [20, 17, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 17, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 29] (by decide)), (m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)), (m.upC 21 1 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [23, 20, 18] (by decide)), (m.upC 22 0 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 0 [23, 20, 54] (by decide)), (m.upC 22 0 [23, 18, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [23, 18, 6] (by decide)), (m.upC 22 0 [23, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [23, 30, 54] (by decide)), (m.upC 22 0 [23, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)), (m.upC 22 0 [20, 18, 54] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)), (m.upC 22 1 [23, 20, 6] (by decide))⟩, ⟨(m.upC 22 1 [23, 20, 54] (by decide)), (m.upC 22 1 [23, 18, 30] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)), (m.upC 22 1 [23, 18, 54] (by decide))⟩, ⟨(m.upC 22 1 [23, 30, 6] (by decide)), ⟨(m.upC 22 1 [23, 30, 54] (by decide)), (m.upC 22 1 [23, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : RootsLLRRR f :=
  ⟨linkRootsLLRRRL m, linkRootsLLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : RootsLLRR f :=
  ⟨linkRootsLLRRL m, linkRootsLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : RootsLLR f :=
  ⟨linkRootsLLRL m, linkRootsLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLL {f : Assignment} (m : Model f) : RootsLL f :=
  ⟨linkRootsLLL m, linkRootsLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLL {f : Assignment} (m : Model f) : RootsLRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 21, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 55] (by decide)), (m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)), (m.upC 23 0 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 7, 55] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [21, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [22, 21, 19] (by decide))⟩, ⟨(m.upC 23 1 [22, 21, 31] (by decide)), (m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)), (m.upC 23 1 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [22, 19, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [22, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 31] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩, ⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩, ⟨(m.sepC 24 (by decide)), (m.upC 24 0 [25, 26, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)), (m.upC 24 0 [25, 16, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 16, 56] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 16, 56] (by decide)), (m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)), (m.upC 24 1 [28, 8, 56] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 29, 57] (by decide))⟩, ⟨(m.upC 25 1 [27, 17, 9] (by decide)), (m.upC 25 1 [27, 17, 57] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 30] (by decide))⟩, ⟨(m.upC 26 0 [27, 24, 18] (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 0 [27, 30, 18] (by decide)), (m.upC 26 0 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 58] (by decide)), (m.upC 26 0 [27, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 30, 10] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 10] (by decide)), (m.upC 26 1 [27, 30, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [27, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : RootsLRLLR f :=
  ⟨linkRootsLRLLRL m, linkRootsLRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : RootsLRLL f :=
  ⟨linkRootsLRLLL m, linkRootsLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLL {f : Assignment} (m : Model f) : RootsLRLRLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 25, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 11] (by decide)), (m.upC 27 0 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 59] (by decide)), (m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)), (m.upC 27 1 [26, 25, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 59] (by decide)), (m.upC 27 1 [25, 11, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)), (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 20] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [29, 20, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)), (m.upC 28 1 [30, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 25] (by decide)), (m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)), (m.upC 29 0 [28, 31, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 21] (by decide)), (m.upC 29 0 [28, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)), (m.upC 29 0 [28, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [28, 21, 61] (by decide)), (m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 13] (by decide)), (m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 13] (by decide)), (m.upC 29 1 [25, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [25, 13, 61] (by decide)), (m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 28, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : RootsLRLRR f :=
  ⟨linkRootsLRLRRL m, linkRootsLRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : RootsLRLR f :=
  ⟨linkRootsLRLRL m, linkRootsLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : RootsLRL f :=
  ⟨linkRootsLRLL m, linkRootsLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLL {f : Assignment} (m : Model f) : RootsLRRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 26, 22] (by decide)), (m.upC 30 0 [28, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 22, 14] (by decide)), (m.upC 30 0 [26, 22, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.upC 30 0 [22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)), (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 28, 26] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 22] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)), (m.upC 30 1 [28, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [28, 22, 14] (by decide)), (m.upC 30 1 [28, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)), (m.upC 30 1 [26, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [26, 22, 62] (by decide)), (m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩, ⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)), (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.sepC 31 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29, 27] (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [27, 23, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29, 27] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)), (m.upC 31 1 [30, 29, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 23] (by decide)), (m.upC 31 1 [30, 27, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 27, 63] (by decide)), (m.upC 31 1 [30, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [30, 23, 63] (by decide)), (m.upC 31 1 [30, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27, 23] (by decide)), (m.upC 31 1 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [27, 23, 15] (by decide)), (m.upC 31 1 [27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 15, 63] (by decide)), (m.upC 31 1 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)), (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 49] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [39, 43, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 39, 3] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 3] (by decide)), ⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : RootsLRRLR f :=
  ⟨linkRootsLRRLRL m, linkRootsLRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : RootsLRRL f :=
  ⟨linkRootsLRRLL m, linkRootsLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLL {f : Assignment} (m : Model f) : RootsLRRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.pinC 36 0 (by decide))⟩⟩, ⟨⟨(m.pinC 36 1 (by decide)), (m.upC 36 0 [37, 38] (by decide))⟩, ⟨(m.upC 36 0 [37, 44] (by decide)), (m.upC 36 0 [37, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [38, 44] (by decide)), (m.upC 36 0 [38, 52] (by decide))⟩, ⟨(m.upC 36 0 [44, 52] (by decide)), (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.upC 36 1 [37, 38] (by decide)), (m.upC 36 1 [37, 44] (by decide))⟩, ⟨(m.upC 36 1 [37, 52] (by decide)), (m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)), (m.upC 36 1 [44, 52] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 45] (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 53] (by decide)), (m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [36, 45, 53] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [36, 39, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 45] (by decide)), (m.upC 37 1 [36, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)), (m.upC 37 1 [36, 45, 53] (by decide))⟩, ⟨(m.upC 37 1 [36, 45, 5] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [39, 36, 54] (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩, ⟨(m.upC 38 0 [36, 46, 6] (by decide)), (m.upC 38 0 [36, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [39, 36, 34] (by decide))⟩, ⟨(m.upC 38 1 [39, 36, 46] (by decide)), (m.upC 38 1 [39, 36, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 38 1 [39, 36, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 34, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [36, 46, 54] (by decide)), (m.upC 38 1 [36, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 35, 47] (by decide))⟩, ⟨(m.upC 39 0 [38, 35, 55] (by decide)), (m.upC 39 0 [38, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [38, 47, 7] (by decide)), (m.upC 39 0 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)), (m.upC 39 0 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 0 [37, 55, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [37, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 35, 47] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 35, 55] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)), (m.upC 39 1 [37, 35, 55] (by decide))⟩, ⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)), (m.sepC 40 (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 56, 8] (by decide)), (m.upC 40 0 [42, 44, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 0 [42, 56, 8] (by decide)), (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)), (m.upC 40 1 [42, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)), (m.sepC 41 (by decide))⟩, ⟨(m.upC 41 0 [40, 43, 45] (by decide)), (m.upC 41 0 [40, 43, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)), (m.upC 41 0 [43, 45, 9] (by decide))⟩, ⟨(m.upC 41 0 [43, 33, 9] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : RootsLRRRR f :=
  ⟨linkRootsLRRRRL m, linkRootsLRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : RootsLRRR f :=
  ⟨linkRootsLRRRL m, linkRootsLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : RootsLRR f :=
  ⟨linkRootsLRRL m, linkRootsLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLR {f : Assignment} (m : Model f) : RootsLR f :=
  ⟨linkRootsLRL m, linkRootsLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsL {f : Assignment} (m : Model f) : RootsL f :=
  ⟨linkRootsLL m, linkRootsLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLL {f : Assignment} (m : Model f) : RootsRLLLLL f :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 43, 45] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [43, 40, 46] (by decide)), (m.upC 42 0 [43, 40, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [43, 40, 10] (by decide)), (m.upC 42 0 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 58] (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [40, 46, 34] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 40, 46] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)), (m.upC 42 1 [43, 40, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 58, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 47] (by decide)), (m.upC 43 0 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 35] (by decide)), (m.upC 43 0 [42, 47, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [45, 40, 36] (by decide)), (m.upC 44 0 [45, 36, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 1 [45, 36, 60] (by decide)), (m.upC 44 1 [45, 36, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 36, 60] (by decide))⟩, ⟨(m.upC 44 1 [46, 36, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [44, 47, 41] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 61] (by decide)), (m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)), (m.upC 45 0 [47, 41, 37] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 61] (by decide)), (m.upC 45 0 [47, 41, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)), (m.upC 45 0 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [47, 61, 13] (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : RootsRLLLR f :=
  ⟨linkRootsRLLLRL m, linkRootsRLLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : RootsRLLL f :=
  ⟨linkRootsRLLLL m, linkRootsRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLL {f : Assignment} (m : Model f) : RootsRLLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩, ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [47, 44, 42] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)), (m.upC 46 0 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 0 [47, 42, 38] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 38, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩, ⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 62] (by decide)), (m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 43] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)), (m.upC 47 0 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 39] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)), (m.upC 47 0 [45, 43, 39] (by decide))⟩, ⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [43, 39, 15] (by decide)), (m.upC 47 0 [39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 63] (by decide)), (m.upC 47 1 [46, 45, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 43, 63] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 15] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)), (m.upC 47 1 [46, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)), (m.upC 47 1 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 15] (by decide)), (m.upC 47 1 [45, 63, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.upC 47 1 [43, 63, 15] (by decide))⟩, ⟨(m.upC 47 1 [39, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.sepC 48 (by decide))⟩, ⟨(m.upC 48 0 [49, 50, 56] (by decide)), (m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)), (m.upC 48 0 [50, 52, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)), (m.upC 48 1 [49, 52, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 56, 16] (by decide)), (m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)), (m.upC 48 1 [52, 56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : RootsRLLRR f :=
  ⟨linkRootsRLLRRL m, linkRootsRLLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : RootsRLLR f :=
  ⟨linkRootsRLLRL m, linkRootsRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : RootsRLL f :=
  ⟨linkRootsRLLL m, linkRootsRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLL {f : Assignment} (m : Model f) : RootsRLRLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 49 0 [51, 53, 33] (by decide)), (m.upC 49 0 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [51, 33, 17] (by decide)), (m.upC 49 0 [53, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 33, 17] (by decide)), (m.upC 49 1 [53, 33, 17] (by decide))⟩⟩, ⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), (m.upC 50 0 [51, 54, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))⟩, ⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [48, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 54, 34] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)), (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))⟩, ⟨(m.lowC 50 1 [51, 48, 58, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [48, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 49, 55] (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 55, 59] (by decide)), (m.upC 51 0 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)), (m.upC 51 0 [55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 49, 55] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 36] (by decide)), (m.upC 52 0 [53, 36, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 36, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 36, 20] (by decide)), (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)), (m.upC 52 1 [53, 36, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)), (m.upC 52 1 [48, 36, 20] (by decide))⟩, ⟨(m.upC 52 1 [60, 36, 20] (by decide)), (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [52, 55, 49] (by decide))⟩, ⟨(m.upC 53 0 [52, 55, 61] (by decide)), (m.upC 53 0 [52, 55, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)), (m.upC 53 0 [52, 49, 21] (by decide))⟩, ⟨(m.upC 53 0 [52, 61, 21] (by decide)), ⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : RootsRLRLR f :=
  ⟨linkRootsRLRLRL m, linkRootsRLRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : RootsRLRL f :=
  ⟨linkRootsRLRLL m, linkRootsRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLL {f : Assignment} (m : Model f) : RootsRLRRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 55, 49] (by decide)), (m.upC 53 1 [52, 55, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)), (m.upC 53 1 [52, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [52, 49, 21] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.upC 53 1 [55, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 50] (by decide)), (m.upC 54 0 [55, 52, 62] (by decide))⟩, ⟨(m.upC 54 0 [55, 50, 62] (by decide)), (m.upC 54 0 [55, 50, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)), (m.upC 54 0 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [55, 62, 22] (by decide)), (m.upC 54 0 [55, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)), (m.upC 54 0 [52, 50, 22] (by decide))⟩, ⟨(m.upC 54 0 [52, 62, 22] (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 52, 50] (by decide)), (m.upC 54 1 [55, 52, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.upC 54 1 [52, 50, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)), (m.upC 54 1 [52, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [50, 38, 22] (by decide)), (m.upC 54 1 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 55 (by decide)), (m.upC 55 0 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)), (m.upC 55 0 [54, 51, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 39, 23] (by decide)), (m.upC 55 0 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)), (m.upC 55 0 [53, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [53, 39, 23] (by decide)), (m.upC 55 0 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)), (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [53, 51, 23] (by decide)), (m.upC 55 1 [53, 63, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.upC 55 1 [51, 63, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [57, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩, ⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩, ⟨(m.upC 56 0 [60, 48] (by decide)), ⟨(m.upC 56 0 [60, 40] (by decide)), (m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : RootsRLRRR f :=
  ⟨linkRootsRLRRRL m, linkRootsRLRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : RootsRLRR f :=
  ⟨linkRootsRLRRL m, linkRootsRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : RootsRLR f :=
  ⟨linkRootsRLRL m, linkRootsRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRL {f : Assignment} (m : Model f) : RootsRL f :=
  ⟨linkRootsRLL m, linkRootsRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLL {f : Assignment} (m : Model f) : RootsRRLLLL f :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 40] (by decide)), (m.upC 56 0 [48, 24] (by decide))⟩, ⟨(m.upC 56 0 [40, 24] (by decide)), (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [57, 58] (by decide)), (m.upC 56 1 [57, 60] (by decide))⟩, ⟨(m.upC 56 1 [57, 48] (by decide)), (m.upC 56 1 [57, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩, ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)), (m.upC 56 1 [48, 24] (by decide))⟩, ⟨(m.upC 56 1 [40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 49] (by decide)), (m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 41] (by decide)), (m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)), (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)), (m.upC 58 0 [56, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [56, 50, 42] (by decide)), (m.upC 58 0 [56, 50, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)), (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 62, 50] (by decide)), (m.upC 58 1 [56, 62, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)), (m.upC 58 1 [56, 50, 42] (by decide))⟩, ⟨(m.upC 58 1 [56, 50, 26] (by decide)), (m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [58, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 0 [57, 63, 27] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 0 [57, 43, 27] (by decide)), (m.upC 59 0 [63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 51, 27] (by decide)), (m.upC 59 0 [63, 43, 27] (by decide))⟩, ⟨(m.upC 59 0 [51, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [63, 51, 43] (by decide))⟩, ⟨(m.upC 59 1 [63, 51, 27] (by decide)), (m.upC 59 1 [63, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.sepC 60 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)), (m.upC 60 0 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 44] (by decide)), (m.upC 60 0 [61, 56, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)), (m.upC 60 1 [61, 62, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 52] (by decide)), (m.upC 60 1 [61, 56, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [62, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)), (m.upC 60 1 [56, 44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 53] (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 45] (by decide)), ⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : RootsRRLLR f :=
  ⟨linkRootsRRLLRL m, linkRootsRRLLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : RootsRRLL f :=
  ⟨linkRootsRRLLL m, linkRootsRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLL {f : Assignment} (m : Model f) : RootsRRLRLL f :=
  ⟨⟨⟨⟨⟨(m.upC 61 0 [57, 45, 29] (by decide)), (m.upC 61 0 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 63, 53] (by decide)), (m.upC 61 1 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 63, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 53] (by decide)), (m.upC 61 1 [63, 57, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [63, 53, 45] (by decide)), (m.upC 61 1 [63, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [63, 45, 29] (by decide)), (m.upC 61 1 [57, 53, 45] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [57, 45, 29] (by decide)), (m.upC 61 1 [53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [60, 46, 30] (by decide))⟩, ⟨(m.upC 62 0 [54, 46, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩, ⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)), (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩, ⟨(m.upC 62 1 [63, 60, 46] (by decide)), (m.upC 62 1 [63, 60, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 58, 30] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [63, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 46, 30] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)), (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩, ⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)), (m.upC 63 0 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 31] (by decide)), (m.upC 63 0 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 55, 47] (by decide)), (m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩, ⟨(m.lowC 63 0 [61, 59, 55, 47, 31] (by decide)), (m.upC 63 1 [62, 61, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 47] (by decide)), (m.upC 63 1 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 47] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 59, 55] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 47] (by decide)), (m.upC 63 1 [61, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), (m.bitC 0 5 (by decide))⟩⟩, ⟨⟨(m.conC 5 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.conC 9 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : RootsRRLRR f :=
  ⟨linkRootsRRLRRL m, linkRootsRRLRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : RootsRRLR f :=
  ⟨linkRootsRRLRL m, linkRootsRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : RootsRRL f :=
  ⟨linkRootsRRLL m, linkRootsRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLL {f : Assignment} (m : Model f) : RootsRRRLLL f :=
  ⟨⟨⟨⟨⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), (m.bitC 3 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩, ⟨(m.bitC 5 2 (by decide)), (m.bitC 5 3 (by decide))⟩⟩, ⟨⟨(m.bitC 5 4 (by decide)), (m.bitC 5 5 (by decide))⟩, ⟨(m.bitC 6 0 (by decide)), (m.bitC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 0 (by decide)), (m.bitC 7 1 (by decide))⟩, ⟨(m.bitC 7 3 (by decide)), (m.bitC 8 1 (by decide))⟩⟩, ⟨⟨(m.bitC 8 2 (by decide)), (m.bitC 9 0 (by decide))⟩, ⟨(m.bitC 9 1 (by decide)), (m.bitC 9 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 9 3 (by decide)), (m.bitC 10 0 (by decide))⟩, ⟨(m.bitC 10 1 (by decide)), (m.bitC 10 3 (by decide))⟩⟩, ⟨⟨(m.bitC 10 5 (by decide)), (m.bitC 12 0 (by decide))⟩, ⟨(m.bitC 12 1 (by decide)), (m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 12 3 (by decide)), (m.bitC 13 0 (by decide))⟩, ⟨(m.bitC 13 1 (by decide)), (m.bitC 13 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩, ⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 14 4 (by decide))⟩, ⟨(m.bitC 14 5 (by decide)), (m.bitC 15 0 (by decide))⟩⟩, ⟨⟨(m.bitC 15 2 (by decide)), (m.bitC 15 3 (by decide))⟩, ⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 16 2 (by decide)), (m.bitC 17 0 (by decide))⟩, ⟨(m.bitC 17 1 (by decide)), (m.bitC 17 2 (by decide))⟩⟩, ⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 17 5 (by decide))⟩, ⟨(m.bitC 18 0 (by decide)), (m.bitC 18 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 18 2 (by decide)), (m.bitC 18 4 (by decide))⟩, ⟨(m.bitC 19 0 (by decide)), (m.bitC 19 2 (by decide))⟩⟩, ⟨⟨(m.bitC 20 0 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), (m.bitC 20 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 20 5 (by decide)), (m.bitC 21 0 (by decide))⟩, ⟨(m.bitC 21 1 (by decide)), (m.bitC 21 2 (by decide))⟩⟩, ⟨⟨(m.bitC 21 3 (by decide)), (m.bitC 22 0 (by decide))⟩, ⟨(m.bitC 22 1 (by decide)), (m.bitC 22 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 3 (by decide)), (m.bitC 22 5 (by decide))⟩, ⟨(m.bitC 23 0 (by decide)), (m.bitC 23 1 (by decide))⟩⟩, ⟨⟨(m.bitC 23 2 (by decide)), (m.bitC 23 4 (by decide))⟩, ⟨(m.bitC 25 0 (by decide)), (m.bitC 25 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 2 (by decide)), (m.bitC 25 3 (by decide))⟩, ⟨(m.bitC 25 4 (by decide)), (m.bitC 25 5 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 (by decide)), (m.bitC 26 1 (by decide))⟩, ⟨(m.bitC 26 2 (by decide)), (m.bitC 26 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 4 (by decide)), (m.bitC 26 5 (by decide))⟩, ⟨(m.bitC 27 0 (by decide)), (m.bitC 27 1 (by decide))⟩⟩, ⟨⟨(m.bitC 27 2 (by decide)), (m.bitC 27 3 (by decide))⟩, ⟨(m.bitC 27 4 (by decide)), (m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 28 1 (by decide)), (m.bitC 28 2 (by decide))⟩, ⟨(m.bitC 28 3 (by decide)), (m.bitC 28 4 (by decide))⟩⟩, ⟨⟨(m.bitC 28 5 (by decide)), (m.bitC 29 0 (by decide))⟩, ⟨(m.bitC 30 0 (by decide)), (m.bitC 30 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 5 (by decide)), (m.bitC 31 0 (by decide))⟩, ⟨(m.bitC 31 1 (by decide)), (m.bitC 31 2 (by decide))⟩⟩, ⟨⟨(m.bitC 31 3 (by decide)), (m.bitC 31 4 (by decide))⟩, ⟨(m.bitC 31 5 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 0 (by decide)), (m.bitC 33 1 (by decide))⟩, ⟨(m.bitC 33 2 (by decide)), (m.bitC 33 3 (by decide))⟩⟩, ⟨⟨(m.bitC 33 5 (by decide)), (m.bitC 34 0 (by decide))⟩, ⟨(m.bitC 34 1 (by decide)), (m.bitC 35 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 36 0 (by decide)), (m.bitC 36 1 (by decide))⟩, ⟨(m.bitC 36 2 (by decide)), (m.bitC 36 3 (by decide))⟩⟩, ⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 3 (by decide)), ⟨(m.bitC 38 1 (by decide)), (m.bitC 38 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : RootsRRRLR f :=
  ⟨linkRootsRRRLRL m, linkRootsRRRLRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : RootsRRRL f :=
  ⟨linkRootsRRRLL m, linkRootsRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLL {f : Assignment} (m : Model f) : RootsRRRRLL f :=
  ⟨⟨⟨⟨⟨(m.bitC 38 3 (by decide)), (m.bitC 39 0 (by decide))⟩, ⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩⟩, ⟨⟨(m.bitC 39 5 (by decide)), (m.bitC 40 1 (by decide))⟩, ⟨(m.bitC 40 2 (by decide)), (m.bitC 40 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩, ⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩, ⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 43 3 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), (m.bitC 45 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 45 3 (by decide)), (m.bitC 46 0 (by decide))⟩, ⟨(m.bitC 46 1 (by decide)), (m.bitC 46 2 (by decide))⟩⟩, ⟨⟨(m.bitC 46 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 47 0 (by decide)), (m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 47 2 (by decide)), (m.bitC 47 3 (by decide))⟩, ⟨(m.bitC 47 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨⟨(m.bitC 47 5 (by decide)), (m.bitC 48 1 (by decide))⟩, ⟨(m.bitC 48 4 (by decide)), (m.bitC 48 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩, ⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩⟩, ⟨⟨(m.bitC 49 5 (by decide)), (m.bitC 50 0 (by decide))⟩, ⟨(m.bitC 50 1 (by decide)), (m.bitC 50 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 50 3 (by decide)), (m.bitC 51 0 (by decide))⟩, ⟨(m.bitC 51 4 (by decide)), (m.bitC 51 5 (by decide))⟩⟩, ⟨⟨(m.bitC 52 0 (by decide)), (m.bitC 52 1 (by decide))⟩, ⟨(m.bitC 53 0 (by decide)), (m.bitC 53 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 53 2 (by decide)), (m.bitC 53 3 (by decide))⟩, ⟨(m.bitC 53 4 (by decide)), (m.bitC 54 0 (by decide))⟩⟩, ⟨⟨(m.bitC 54 1 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 54 4 (by decide)), (m.bitC 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 55 1 (by decide)), (m.bitC 55 2 (by decide))⟩, ⟨(m.bitC 55 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨⟨(m.bitC 56 0 (by decide)), (m.bitC 56 1 (by decide))⟩, ⟨(m.bitC 56 2 (by decide)), (m.bitC 56 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 56 4 (by decide)), (m.bitC 56 5 (by decide))⟩, ⟨(m.bitC 58 1 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩, ⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩, ⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩⟩, ⟨⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩, ⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 61 2 (by decide)), (m.bitC 61 3 (by decide))⟩, ⟨(m.bitC 61 4 (by decide)), (m.bitC 61 5 (by decide))⟩⟩, ⟨⟨(m.bitC 62 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 62 1 (by decide)), (m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 62 3 (by decide)), (m.bitC 62 4 (by decide))⟩, ⟨(m.bitC 62 5 (by decide)), (m.bitC 63 0 (by decide))⟩⟩, ⟨⟨(m.bitC 63 1 (by decide)), (m.bitC 63 2 (by decide))⟩, ⟨(m.bitC 63 3 (by decide)), (m.bitC 63 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 1 0 (by decide)), (m.unitC 1 1 (by decide))⟩, ⟨(m.unitC 2 0 (by decide)), (m.unitC 2 1 (by decide))⟩⟩, ⟨⟨(m.unitC 4 0 (by decide)), (m.unitC 4 1 (by decide))⟩, ⟨(m.unitC 13 0 (by decide)), (m.unitC 14 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 21 0 (by decide)), (m.unitC 22 0 (by decide))⟩, ⟨(m.unitC 25 0 (by decide)), (m.unitC 26 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 32 0 (by decide)), (m.unitC 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 41 0 (by decide)), (m.unitC 42 0 (by decide))⟩, ⟨(m.unitC 47 0 (by decide)), (m.unitC 49 0 (by decide))⟩⟩, ⟨⟨(m.unitC 50 0 (by decide)), (m.unitC 55 0 (by decide))⟩, ⟨(m.unitC 59 0 (by decide)), ⟨(m.unitC 61 0 (by decide)), (m.unitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : RootsRRRRR f :=
  ⟨linkRootsRRRRRL m, linkRootsRRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : RootsRRRR f :=
  ⟨linkRootsRRRRL m, linkRootsRRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : RootsRRR f :=
  ⟨linkRootsRRRL m, linkRootsRRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRR {f : Assignment} (m : Model f) : RootsRR f :=
  ⟨linkRootsRRL m, linkRootsRRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsR {f : Assignment} (m : Model f) : RootsR f :=
  ⟨linkRootsRL m, linkRootsRR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRoots {f : Assignment} (m : Model f) : Roots f :=
  ⟨linkRootsL m, linkRootsR m⟩
end Cert112446
namespace Q7.Orbit112446
open Cert112446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 3, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit112446
namespace Packed112446
open Replay
def s0 := Cert112446.trie
theorem start {f : Nat → Bool} (c : Cert112446.Roots f) : Good f s0 := init c
end Packed112446
namespace Packed112446
open Replay
def a0 : List Nat := [43759800321,6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53961068554,178125447532556,107760998453261,354081671974926,389266044063759,459634788241424,459634788175889,389270339096594,459639083274259,459643378241556,50583172648981,59379265671190,182524567982103,59379802542104,182526178594841,332092513292314,340888606314523,340889143185436,54981756096541,72574479077406,195719781388319,125351037145120,195719781322785,195728371388450,354083819655203,406860377788452,406862525403173,477231269580838,477237712031783,85771840229416,94567933251625,217713235562538,94568470122539,217713772433452,217714846175277,367281180872750,376077273894959,376077810765872,90170423676977,125355332702258,230908448968755,230912744001588,406864673345589,512417789612086,406864673280055,406866820894776,512419937161273,512422084644922,178140481818683,195732667863100,230917039886398,230921334984767,442057099481152,512426380595265,459649822396482,477242008440899,512426380529732,477244156055621,512428528144454,512430675628103,24430153800,24430219337,28725579850,58794086475,204530908565580,239715280654413,239718501879886,459650896138319,486040249208912,486039175204945,521223547293778,521227842523219,521223545458772,208928418009173,244112790098006,244117085327447,490438295785560,525622667874393,459651431239770,490437758652507,525622130741340,525626425970781,490437756817502,525622128906335,208932176760928,204533591281761,208931637792866,200133397287011,490441517404260,552014168559717,486042931925094,552014705430631,490440978436200,244120844341353,239722258862186,525630184984683,521231599505516,525629646016621,33021399150,31410196591,31409672304,31408623729,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26576785529,22281818234,3664450022650534889795930886267,67385397372,66311000189,66309427326,67384742015,67383169152,60940718209,302267762492004626020765826,274910391472259,266113224183940,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312834621579,257308539654284,279308438048909,266113761120398,266113760596111,266113759547536,279307900653713,279307900129426,279307899080851,261711419117716,261711418069141,261707123101846,560817778692247,547623101763736,547623101239449,547623100190874,560817241297051,560817240772764,560817239724189,543220759761054,543220758712479,543216463745184,279309511921825,274910928015522,274910927491235,274910926442660,279308974526629,279308974002342,279308972953767,560818852565160,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,552013630640304,3723878398533908750322635641010,402469310533811,3278886625842204852,26418385896230088249525,27008753821368175268025,4089534573802983614,3050464403865959064571037159615,411265403556032,2525657627678480807669109723331,3723878398533872721526152499397,2287973139692965937119448633543,939895361003846468067685514317195322670919913877410004,2535607095586705459667439325397,2535602259293131206188419682518,2476109802076023349818413682905,113022570714,35568925878272918294750,421299991999875730985894114056278372704679270280566720515528003818,34388334222364423721198,245927382807899233248558364260268839157,75975725303,1851213178413910845215441182785897046577409,103893209346,71143887107,124232813446966944188149453422171183266167672803597,301051014280030654671982864,567357127332116,38960820608334628917526,3603249178610241816,39551188449896945848602,3675315566593610012,3675315569814835486,39846372388271364215072,3711313577287061794,3711348761659150628,333675922930111125498958117,336094069753274360757031206,340930363327552033328271655,340930363831955191593767208,353021097515452191936155945,26566410312165589324074,33650104151658133000491,355432160788891122726408492,355439244338615427194229037,355439244482730615270084910,26861594246142497984815,33945143970446965805360,33945288085635041661233,360275537912893099765469490,360275538129065881879253299,34535439789602838221108,34535655962384952004917,34535655966782998516022,120960507810103,129756600832312,116561923903801,116561923379514,129757137703227,120959970414908,120959969890621,129756063437118,129756062912831,47815474015675051315521,47815762246051203027267,3819501138447864133,4107731514599575879,48110657954049469681993,48110946184425621393739,3855534333513404749,4143764709665116495,48701314078768254816594,191337842970963,200134472864084,191337304002901,408630210234900743977505110,226526510551383,226525971583320,427975384820241810414702937,508035851194714,503637265715547,516832481087836,508035312226653,4305826106662457695,35273327472379380404577,3070233959382329738058779529571,298633162640810190536872295,113023684968,101212262761,3644649027093734715112788857196,114095001965,88860627310,128159419940173982030434672,927921278401404815230977597487212844559156470648508808,16950243427896386884961355425422411064659317143,11107116066966717957765119823618766382237094388,106041807349,113271640446199185986434165831369732838181170942462,4558067285122486783]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11406575927638253244489518085385612901326311989028215273013971396520117224598284784226134653438874713687394843282927272647117343262243060712704843957680713438421143216530916871241809987520279618210587648377214391335765136018305300280107419873261216548284884682412471053942098221454434644675682689297905507384094792202697306294287579661884189621329557998228232815066196910137991626449230124610110687019464076596681944550448837923538931658241066965310400899318774005039631708594207408551178066838536370330423858420323750536890241126081568005936902618076504978586419720806144020097017223441750555315691392561394338580977008083764683897168349679992079187696120237141587876489684809050184554963030496234902622867868520124645734820792503928473339524556719724904854393711625183074760670101286633329952036621315681219304052176897915736257487240002168780193962063377110718449428259622867163971002334520508305283966892351273781642854225711346575673710725612472777009368996713814768858248201116549188154310532647899944260064017680272790565384155053045339954485457449195024384547529239482244323596116808354623371954928838237478120147930506096091097852055559519001704862125870518171793771598440138665937953470516107162506692257707075142555313781453913618625026747702720430325862479295104505829626529124277462063822578345950762357429805118439858588501267206999329664821666502872154572238678542111212589779671869575352415095525506411751584524976352697382254093030850786122626105261735622735336213287989632288358545950159349111965606957321999581174015919374504432466456592667653078771991299845869863635952251841636437894971275947541527528104786974265501335226066983901982917683468095423243345432920518834273897567433540174776252669305261250617037171447130633237932758747526674318898238807004492321381782814981996548107272978940170510212702489476458370476898947103547606538409173955082943924816599398849795482401538714677114900239453314752574965006066686127866628077478836217319663785987601315093834652442584564134020671948979612609495840385557865632462260080809400108088647382488231455368182419181243244718111452657572018385313669081282665357100270796066118202842087868062955509134698198846131265931087473947793938610729588313265479852331809973667675723656062461281107519555522603346893320921647700541748589870490324485355835744477582398309128565998975673052735806072691546770003688883421444764207291047560526199252434651126450964283280887614104290661754379652362159162694760040499681638294998803573692925043033618100119967848820186872255637460462331362122312523002805283084867841402792239665785368384282793689052328661111450741166888553021545613896063482884407029190326125193655567423715671204308143520724137547120917094931149126723601176874118861260319745802109161233006469048909732469318880963483108642438437192837338968063865367956577937867169158876312801954423299030457385932611470607928467518934264823580785602433732319158306544803520572729152211674155452872090785249341023917707804337940484465660412354585668284851549629298394243513746536377417954471795559888613545704422187642564852116548459644661533616332034397109669087173044337077538385069999365416327389281898438309806890557415882091007886393793658579351320094962400907807341003524328770128523614076125645869259725618913518795836916594335344973512030686762660404010142989799874949099041064995804521743512967590267479521573203999679218056336989914908388475692973670226327139074129283865489619760487278175472477597969854525133244720446952894487430923248521821682209519779130729731908690097188859296331872125605618345295452210272565889328290947881173987182860855698839524669564837644306076378489639818167492077725250924256910882260986729460275552474404275640295512304779995967817620836317129017139121373994528396093199605145622712277835162776541245614616451206680201817617150999321648974073430018)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20203726429766389551700286065250896,104429883985,398962198239209832510427765,309513495017344022600520311,111413269112,102821106297,3119762450584397507533415060090,664306290536714091588688754921885205435028,110876398229,206039913664162661956565979142877581997,1687928825927061061317168802061840272659121,11419337390776947090125353261803477838547456723,113021522644,5263591170488516853157416240474555842886439641,2476109802223759500190706930470,298632719882923624488342312,36749967911727208600362,11107116066966717957808648679756774071329493813,102822351670,170161711705452658319556149254280450885,110339461978,102823269211,691536856232048342935885582100866900300639,35569376273417611514815,87048562582899218348250049,2535607095586705494856106382276,139584825691600975809045932569519502118186385347533,3070233959825051595829419381710,4341894499788002255,6106201633343769683889950043952927484544993762425684497395,20771693323419513955017337266344950,1393962083591657970435929230085472134370296,50022003780352161518176972603020443282013797379657942210319359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 396625269498913842249959775020180379846759087579184443044719582436960494718997806351781594106148038144084298521895918606829027925480577195017281576823289657070749118499901318046644439454050408952670546320788281550304932708527832761387485848965541277711332429822592696383091288671735342791861839490644918448908913825682353516050991037563790565314685522906338639041555432917316408218542630813735487455892268857726506674873476474176554179204812459093243297973794342688300325945999130815981073974593696850392483121454149780227882588625704440388354824038886730126449642846294473313346842326069663878408032672776038804220860157231019618747027906805415187747551914685718294629716652211084043838309093346272297066529052255440655032232298670737475052757596029002531006891033561735495575358418759472347257989215903313462091153208953812559438445322446887154422048145985611287575171158896317535679962367595788107589500422903954551219054108331196003562272551377593428541417882798518232630875202846742914031678527053361468756264613861632201209738831809049241614320081050380010086625050029281287137315798849908870278336048245992858230601775691203117980341038452444391409692913027604707288647498746983485643994963474597330660567980603620522183547676859048769070119890075185386570602843477720674205343622941007278057792830585987473256561409169996074583186845963867275790921149434949883517671549256074039615228720587599403974256077907798972178793277443533496216010560214861139836385301894955575801784946271794996886182203194829560478634842227377281060828065311145977690374761054240022262135486830663038976224535679043779852249892819199760162184315175315972919933563993452385430414686465441895667791734049960088719196826318440664733865773299155092218702872156693151377971790410669188249218387572194021233795799863507658849521548411193104912582041951609224939615300455783658591180410316232960521321868616327965441861877149524378519485246578815143041053921350555385434387978454181267928032320039852074337603977828607212342004089384248844216858971567555016918784813521755137672740551775910054269045571658116060149234125712852101998601119427881956261877754652625661252094992982738518903544920200892022541449600182856188420902403271334397268085074296279699680664729827031114240632185497450455145894212829189450730842584645737189626499376283154934900819783285786574279701591252842304854157106271549537726139678563324597708413388384351685470717545340145882379292511230640742869253592035492720122341719958112541020775370914129169326516302585454432440485102474744629359341676376784530379688924849553352232595290857274599583040747404144433444661716221217831571846813255328234980681517083256943185257250984296735755388908051251001536247032908086742378012315059579749371728071766364037949233537494957951682238828687707224995671547290400289646958907274156372084839561036589)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4159632083584116938448679408649,30992779772593399954107639445525550,4341991270772511799,745385941570284385240472367955912096093348113029141605,115170055270,3793190947490656690368984847464,90989494820591355620174855647294072081164916364531,27747505066844585657975383476114676,58441194949686898070813,927969149003464236064775601444516428493166471927436586,90989494820591355620174806081039419256263926486443,46408119009614821452725243974273801693513428997564,123848482649976047188272895107884635163671801376426307066287847846257877143880694837941759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1344242861413210757762180837181059246831334946596686661844388108464829464792886809128576217930804450614122542504314375128181782681843347912575329535603469200168637610798943892810405486382841633120747437862918265101169990203653970999249688861543864171470769006246555893868790182525956093646452049438796715556526141644154734004488713589280777223947581271149702263067912206433536828713423927427888972054866317357653271077876085366632670197040734807512010192556060381724565774424155610215814498675888199408481120546236385626322018498383836215765937129062449862897594199447896449275810993452722007058210592592387350532823971648121027796975340181683636048435463656645715354094527291379134159924579961989572486194422165336384078216621866539585676843725751886148856591484583040854342248643392929017402076573012237161656965661895109370558249480844954426414453354163915896878898199392279501848242049199248734637924783156738575894454238696379348821448784486000426529043001034600493929917901298129582916253166901209346144896614514310496341801726458126894828871664829250732712481255701553513295881808021839378487198201994572876066086204244994652272428156480223512620722388252431990644835488368783166031134368540034489905251798402471313747397764051740079556895761374491709974677419906068019530965125138292697528422276380495720320523440651226083022769692659875539732920008117954798278393468544635768665648916846192220721027248399268942321935726068646495950500295777439149630314675746603820286798946763341067352445036025925905123756154327318322165800313097826231912726021301610612042261858220989753328222571988466771886127202972301240704504840851014031046054341307735447254255085393979475903597872852413514592010764312099169901162886172113842421082387626120712288002793390838864835424196878318537615474762301841771392168429427280937819684040918171599685991173900964335662270674199003238488160861931215543774997345518829033950182245631272750741111102096118546683938770316153115213923846033931316578473013332769000891454227919870961541769408204684328757197830843040029095242618936748438628998067782827075569701938938803864383099124167363771120657468078528690997450722426923468760759747468132778668807752365835694724125739712359669434677319557601274117342705894044205141230899378034889800380045623438886756472039278129913324350205369476854758642969908152009188740123590955937027065180038399612986540162824396378533063449462636718884820388115269056591683590528204956489446628295868248099079704493203602543442869139281120260202512112368667802876761210029975392803093149389283945702288701426988803687576327899101871809111662503948431047223598473349881455103123658475739094863105292875691491008630753755279564112903797933510045846457481822608)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11107116066966718215353369882939309662709618232,309518217906306064357267002,83493557820,3080135061992547499192058254909,3793228427437187229510511695441,110874170962,2535607095586705494845100037717,1146423081359709051173494930149916368470526892401301167,111947912947,107115026164,15879524546096338133801538844875281154643728129,2535607095586705459660727424770,20771633898668043649855447486043911,29045579300823467150449069700650760,2535607095143983601891693958923,4269913877743048460,29045668442177702254745893687465745,3050464403865959057973161629458,30830530399284500837764649860339475,150546087677538899263795344071179902791598500124451,309521907705524744099862308,745385941570229938069302307239444897602824063217965016,309521907705489559727773657,149815024779071211435846041416216009612302814353378,76737569409596068064127629106214257545444975829471364288288753,3134883588488927219,3053538725402599390732230548222860209020521601214122183319900964294125032101713919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9335451314825083283134974976131865879583152849008275496005249441778124453312519582148980456490872222691228723047087257208452311638274169865803829704446958547697702393156611076510567126117693414969828474469168539466371002164918316719583550943710358274638117416318737304018707069033230878951172372332650679698549150967629071661494028685877842362811103355740064815468528142942635802614076209221262345660064342338916583635056431787864570443162588459489058728696333535307376964490798789417436602637858953668112041211129233279642737578537485055096144390601585058149748051099911296947262790456652528497816048458273111819274423523107095679762404238646753527996422876422221906259428063310104700306878859019514963403201297102485688651271858085770543969278193946790420094320494226659378511107850041920506454153869371952640828522263620261858097602550283009668936434968583719937580120650467648540202871140344220943093204457732455617453286376728488902441428945947468040449834253198372207408526031287855167501620189152271941393481874912541361663487464837016972885063628992611250471838841864922959688095464240489767057844383813458010456475171195801136084442587688215316058763013126127340119949942138905462006754154337061506176581548606819215358971122078990696657787703920997926844030060158091211045650334498819249582764736516277810062197660298076519952446318323002847413967724593130484706405085663775117765943991224075633245476611442056876586371486490624747774038064408010611256806243810061440842276727893626268705371442056668084262144537208547804547120682789636895945738868506535042156907014493413029614424461283929344722508370765917429277821678183091399344643686329707987267286045911171360536237975059903182000091777987611431654074657770472281217518210245559023449036990298365796704543544094839681386042458341461212844069667161076238215441795671243528239756878556653771994611534073157184015573446189526629668801508734454804064377612708616015396151269002011832595684648666502037899844602412521490920244796561782253003530410524109675611447050377659151668973595965298838383866156575764348030298193342118487011592292501724993148133335329256473167627514926304882765490783186792855167503809778263504827972323943609995835851817470682172073155233154758166984439924892036477067478488956645210545024672485554410048245216249468575201451427163205959468226895311422169865383313771065222126400235317492813159384361772334026353581551350811448336205367367694361111857392508306201012581487841654996574420333582771664324039138659011772243192131359629665776685149234133281727710048652818656767123583390401298287230160429646375911849129402921921125874589672513707405505545506078740617206596119252919654692129906250245986224758741570695169042657077421552899113209546116942675353579380348455546759437587693863698568817669594756588180942572417814787409228)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2535607095143983637077412976667,2535607095143983575504761296926,90989494820584708750029180500766139325245769521299,36454243479822439192724,2446396823280976503628763994326,90989494820584709318105017710836460215559309367556,112487012613,745385941570229934080239096179877784767624340638144854,745385941570229934080239086276357470484599739536775513,642530209001119204771914347996292357757280,1344894950968886925901611828208961235655014,6106201633343323619985317215572067349896108116087785003432,51628990873453405925405517531728289514161332866228248625682881,811310266726303859023491653872567461222854,409780254968614970121582204346923909506349259360120434336176413183]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7380588705689996504807409725161472604731143985632229845249308914765998231777667031089786345381462485215798629378913843279305152229776378243374745364789140830815283269808187473831788869168847813082059737330115544489083782908562628664217091202691141712350524425279762540199760716296321664463855991657882122737811833339394892844458092493611129264472142624317200471180152897742750304664264430346728085091838079300833853248839988348455270688234474573912077862641118644809638638840704813963625890336125389122633292627301547279743009746110000302619300145861699748089241567394424944376587273788220876309799999846050391370697254750891464281484125558788424526182234454823551941569532208244750388067111703065739598005453843011216423378501177444609294146126826595280777599161002660945336152829726885129299415561736684544353409088961691981291151780352487929807228616225749295439849055525000581000606804416402356930189089980023505743688634320913123334150254869337426918442660090313438278182501967889043984965219428782942777367198727864174807653127158917255125448802103095185013613508373948821142730408516417191090130258035099530627269572764979469882447237924795517464943437034707603676547197635507030441215126106193180802125371173900703033607925651979816254589444451160136233380120811914341036882041737682431469802370928337142171914293019057727235977022334039000927288638205649658269798423210631162240844425506155650296122043196140592503469437058413359775337067954493748350873729156478047816365813588086998825196267466670375875847420420232953681634876006000736662490189283825231065583775049017201509969965093669449041462015634208660780750050228018535596643579783430968301543158441245849771652835299592715273730319203752896998462796301475527412810632726369320821648260168842716977457041199941890814939369820514036398213859291242447459939427287926119473771659634012951022464808733751282447643631492770196956437724013227928652631818795310527618533602307156210568403542486082957483317746287870260009952073469872352398288549699438308555638570411519149371912517155121860213899889821083465316483613693185623608764733354329685488257539277812509908507605763706574403346589700436600802013720599602116218402787964175095856717716382173664035768336537511364074544364246760705536140897062513036107734815738175910195295833267148043366587790230067549780556429627879254932959393983399463646015069868436438802980872772193918122756436923639364808371723611748907644162215550019503914760350060316015776347964113665801469916944766214853864808340614503402947175403386577143503230490693829814762083115414607411937534129714413247140235709063730501712572901078469401421962283325085877977937417579834612734435444415162296087834465239843149150196290176476278340532104175952398653058597212380987608)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11107116066965906829837540987574971979921234507,4630248025539222092,2476109802223759500190706932301,298633162586736208682523217,102823139923,84415795587345972134682132478004566618,85080409585238431989793608843868183139,4449804951267809898,111950076523,295012731618618159744031341,3654553756333927461526158711406,30506011840789780536677430304971378,2535573241236033231813224667763,111413074548,102286269045,2535609513438236562946138282614,5709682307680071622100935627690770145496963705,82218076222093279770184800738198660456826944264833,4449958882895698591,298632719882923624488344226,696982703330828670541330989334585740630692,696982703330828670541331043375582245821094,164169962141981975157975204101801614000,287752387290192760381086398,4139814153767620153341457406655,543186127362786,3724022260706406862396331924199,3783443383625320935505759410924,4558164021478562578,1377627200182420534848886272984723813571353,81092076481532481588218929402447567651,101210364712,102822878030,3783443383625320942102829177689,1010230405321830141081739139934,6204281347958740506920252804899791997873649624013863787396,543192568765323,4449694986146388877,3070233965875637697401241181070,406488642688247601877272033892737318888293003775731417734636772280,139590177222473227047883006925876923121614013045690,164169799882636229055569761697606835153,85080734143412216745472401551610256341,3329954960500169113269414630363828396416332382557426321667167982853104,28272882960150263303735911718853513826499319648760050552390301167247596542,30994037523300091359304218014620671]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 28318833378813408440509930302616705295463213660972578738023029718072653384877441595562610497138730108413804720967025557977173141109355127213499640577009151755907147425368518810155574384820674687457832018781062020340959179485587264218342724706411489916925673107740949145420397259591684652133429818232261822048756701954688782644532238710716184125671225721950367974406827909304576320728698286802160824056374935243328560333986586289597862674775847640964276735701714503918506808621527942806957983551206540521953092690540550438247723056386164850292615070064715759380417362662995066545469458141120669365680770183385335771753296458105465661159265893598641977612629655378604103022710017812943797733228037748508152789999351851460751026855971219117498047543837779419892038478654697086319717505809574542785980280637224892220964182083777310137031524634346693612068411325506661749831883096837394489133994576367873030716148674497447998712166055639266245557883287650233757957004883120868384374194824269087837920113468030479500221651089234114616433071036151458987466766365997161247137108365636629640409853499031233108389385949637321588512787454884336657245029204663050643855814682608400374417480494292120096674475422327404316940111721586056933385909067398428729093909799740529308265806705788515454497147211949516619945099710122977376570594719458577860995320385302995193590826978645762963604681024829048036084796187378253851374039769020723898488544737416691108816123204238734118127861434101197512413107365031569790777216992943000216597644023048409461210148033659168638349569586459131765209061766494216551557596997904639595900814684881462407426086188907922635219094864810523801198494121904560088834388292848152519086974275733099567632741087015041637931021130548111557700526470703902969196474255863476867551901587544180826004632680671126560433638545281364730252011090355100976345959955797566577161481449359553827655310980091270399990322762461117477824298481349120799002091293615946955659292854008906847351045493077575392828772820300195678914680452034813143603275666203671794758177761308298442643451810379534344311496561754946652743717188350859470723966137825650247724557669147731276723751002761412762065009709207255788077557751023172522001117500398763581336799726766433110509461960782753405136190376970567529568669745061248745809877091631151654139328269782081025314314153168102452240796826343856238671525634155499697535426890547009163300942617200550055182464375478855825242514684022570063237579283033803784806850967849879998398851308377006746730081784826317278256334005175115170662602813691200563331225340588964278850955023308155128911619558663694849647337824089936384902087618934251978476238093340500581096649354327822763354720571240183671896855377707200403421227937542592188819580272238965611703841962860604526218518522079836689504872389824692901908531700392111047118003447765817674910337250095050759917984364602851837)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [90258610061329136433519234860997780671237744106579,10053910126881663160460827010351974620823389091240582126716,36452946262794277952773,30993968198658628869399034602167563,739398533622408285663876448849414702582771321244884258,298612794858968338530016548,206050378981439962524507080602678172967,110873255208,114096839977,96378527018,3080137487223749159026731195691,691532202473600847616202951691865775643951,110874041648,3733769820882015423174544137521,113021459762,2535592580064145896618587561268,6057152789627422638128533022740718520468956806208662936891,20771574470294229302011635870473532,3783443383625320961880615787842,1393961419220890522387756268072867463961943,406488642786327316492688937159231298837284081811559368150171393395,3464759635371643540931204127406827629620681091535869060939968485924225,82763587054603863516938471999044843153484189780953392929971599,30506011840789780536655439535545744,766340221429402348776740237949963161507745919120448921,85080896392781895029846871741784104362,696982703249669319146011483929693956578732,1344880994967941568950251691668456487230898,3733781919733635501460937448883,24989404407358533174847019681226165,2535573241088459279223543963063,268413411801764574463237560,7817188558387562253556454641840341173185236489226041198942914589256548189591710321045220747554038435179011583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 346204264577281901748816861723972647135641378737654166817504439222590099015798799404060689073598814539601021509605032149941070324738955178629672015565207697009981321449201335548776850327193335942586724579664169858691891850455827599055274438553355940340043532793638278143007019245903881279526871790041776353829006773113886134723312441095500370383892958096557660723402491813430217901907843988611598355574855218483332546720648588693457922315120888240143754171535297156010166876825793750836388179575221710710357237376523021742097918602659600064708067717011865571314166296561339805937131634893508117939223058743697878431940474493311042586959281476148019923217260356134665775645595916638243054940555374265849217570608939517037586640754123362000221568485955500054946209062444920360741479668818222981089469100752544388169024611764567291344050925257396675922740247137717481308889765409929383435975688451645724653365753878107395511663359906593636358152357187970967796379960869087013714433013962073017912148955123541557028904199464314677221086536052243882164377349820293036981951791741306003293102428240397412293944000176559096504996409711644023843706223534058460132192540104654533992336039513903692200984205763141778693255411855565994246789193250484599846029809868596046337020295811912689431662987668639443408600861669444636229328693769929440583479021199692498944740794247885171851532017421646641510144861472277742169312366765745549204124059601448846006544408875808304584322070153936362762509714585108120771956545992709572407491740101709946099207672091901629452202499707246387246105633294187783106388019506029339236193610359633215599608913130901375448456721486438804667823350011495133262037587766112920140681570717991315130345553895340186194721019787792478617723863077996152177532510854121678316478273790815874164386597822179937397009572154248484316180660813744029114250371677930960310182185228692926857110653236179235699546151949612973241067278905043781340242101094427898406853195142596696803962493911672116507095183018945142229395000486964437382594335164165226416197690187139999010560404051619282318514412422272305498817089970561075133029216529925441209300442146384920477395418364600671850073726090258823336313210717646062696687207357493497746704913946834582181052053034098807588694619278868197030626229065231909002831361785702284778606869321272222216142649256631838881497791800093094707674204990808678547712871007798692085013809757365723298889317065537677227367462410317742032700852720796881636799848910331954751346566594836403126470960303947810139869951370676396403238367942598878906787345722591684400483987530189549939555680493457481391581670042974940402263252382523438626186582216971088343656965354865048858144676758098229436317377578646449318835798908765463941755814474757115058381002588443830010842800311747679297670185295022884)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [49620195652627846251548942524320226908848154518003819941338750,9367540714189182543750874475916069208311100947103120072388,3763624267462954343046103834336,3477198972749946593,28883389355890008686047255474609891,2387020432536786422964406853351,2535573237251032055952574422766,2476109802223759500190170062575,164175317361724532192454917425088831221,414716768640596550469393078487898778274786585380967202967541129164,2535592586410600569467410292686,170160738040834823332775934248253661137,3477185776999669714,3783443398825456104031044739027,625342356387605243839990499306234961256137598507738475778592874491,1125519959678431438642480800171459220674510396730253311]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3218702638722573223046301532058029604893468351182109547803398060848524350950318547071411907000062772141917783091314061447135479277942354593230020708907266938298701534013457298381465624059001167615315797290136635730405009979185039675417939847691678595489236562934833571878138883094431726395672796516915332088574095443660432820471318981174218174812902472621036280035531389502388727661747596858054909755286629053953247253544273299986506773774678311807605350377977465677072378539119084681113904709312780349794400678285855165923566722842121930437630719542824218159323695303884949372167875219984537054281643653040203776944089974044666833918688395154065570896418006919708718378812703065597370171523535231540341560791552046611137611318661948639407944351248660894200225219725738892609095635192679640940927614115267435225969898925804690956181176003100211058174684958697341668383481407747120490513438875182306057913776008523820257997622806552876527908855285457764970596122118761741509766408548608177742201214647131058519811669653534867892703433373810275272044048669515728377518909201085006364555038248462992616315450346507573793186348738215694040400987041240548688751047305723330713000066360602577169105712852233298833677942193213000502320056064670305149130531718184514106220525261614396246795604405049537248852528771432432785005070689544148306009942742401047840863180531923482758997878837618006559001207592860988346536220413491240963379512346545144170079198366816953004210273812040612414042090530624270442946246047326510562712086536963059988103529992676420978353752829129150643821259969463835624321542888557557103208192983325831640654185063874417356253972573237469751907277651932114239401099178278050268508937675061403029399524284631908041489547194642284042088436228130372623867364369553016605976482009749908662713792435328932219043554730332178322701050821092047625679188433056538201238204277840360571223866625822971168222312867828358490450511071718677416828121828242014314611243415048033340230899291708950391734414564665045391499645169655518103419033478217278677734834378571501352693925886213125654885014686686226597335934693317295337145179029183236445022015722678781820567788676651138244288411280770182807334159396744161396795071688387741077790348904152110508674336634716097611660981970881657779392366599912539215495414884591791136385077102342489053291048964729789818294521524259682085361784615891412216876210689394899609474940205451406086221684686607763278284683985319939207798246826757439733011443300254455822727441002056129178505858743297506058472640935980448594753775521370025291898409760223258009713148277287108204980022926490362734664830166092127605523017323622913237120811486761725004010205259809960184754019990752026117203489094686920423742830922868632551276494346335149535066412811792103298917990716)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [302259497341747723753037898,302259497341747719458070603,112486948940,33945288092232380031093,20040258774735867804634979870613715,84567367893,739398533622408285663876349811786181841537997468475675,1388516236492451751544264062714155583283515,30830530399284500837764638853996861,6253321205266448950387719747469698891724114444810166608318,696982703330828670541331331641151360606658,372733066223647921404995020033620432279074439910104483121402277614957403972056,3369033409338679769,4630230433353572826,3464759635371496394414671218017695705936731049165050047183382620545528,139584423967812657614865182288939158986034024161791]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 206967230720815914664588879722967774055195645841191284980201585472492749901623943020675564226835252246310702548503169923015250561707796466542720437247532423030163776308382105604702472758100529907161631497739792721870161881164527852374857691128244788667948797136339417698675121158499537011047650369171708074972698094040124303073505375446741774667225924156296937133476473760786027986950387865345389269687264036618076134120370722315949836670561199465224345124506553899682446178331073690016760343636994008519113664126411510405868135302831460478688448530201768225050868271287248889751177858434914876132288442510032288870692988761404371458714272881647276715517850348184843815821977590262475845474432182921147087688334726614002950702951302487150225082564028336634074971404773360947632401580006283266995341247931899768169485003951829003530135055592542835248839753525467175793519964416535652923439277433850702859369957885150692166939458471488208221133222461948508621784304777314061681504950295548224985521952722152943776080921408541947025835747835941208598408078161364554793281194495074311763102645350545274571760812915858935056980882284869170575355935124361436048346138828497893240656895600256336239611400315106891388917327805705518912111845758886993204777254198087557098455097723187582174701587192752703335057772850738113138407404777885812641312621525999686396342182102660092274042021305463034545520176875010479963285200090433260779716585215448276848899529831222590297462396616090473069193864828533857759003432553948697290439091966064459078274572519489158524623395912809124768007523536312726445658849963513201392762139653440665262337364431907356667896993484799126825549894738800507023098254076254362951484957085131481571905348804377111456875366883600302318521048815191306897165576871342110298324288385824406569194935976272085155792075769096686732991120136644429970724536125815910015411280745204450505105246834207265995070186555968538621940131506236650440034202725307205855743073195345022650679550009064639488115207578924902558088220245934255970836298475205500357095236163045861305943507834757738160249797900123057696199961623125893766323425053371323336979019282749293484939622650613347607255149453106221619448651037249446140635399642249607482121809861930415337678333962962057738618026002450306571304270937199254383372219027785755728545474972187258981607587302954457635996332358200021512598890995533676790432458379310200529348369920244331907803597151903062740730853519461954649516625988515357842148137909167272595596230598232046918593341618380097241990837236199286201435776888250919563589326067566422882294981972628810386618682300216868670985230671434737070550649534978355790719235195905041890610001973501987027655957260763643369229750907503634812295145600181026485567048116377545112477)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [25475914766627096899847914417201758,3477198975970779858,30993433484724132335349618262876888,2446464531097345688535568327389,85080409585238428742427960376222753504,6057152787434768676158477897215365608725105058363160077122,3070237594866759871129879520067,49620195634665624995090250933988275066677388983883281216709486,60064508428173338616688,38223563444901229503345,15968030544851175838658721770475794797763437429,67539510515395417287522519448187009641658051283634384242368770813563974030806135829060799190709019647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 146178235627302820116970511629890002164573184004987059689582253160309413053550470952020777606123061787886173900438207266737859478816666914170570008541294093080404432783392521007342720847403116535227009442957515866472248260677101508310534157969039097176486269789375960230526107212400575427228227605718576054905976202714427281351160111970415397299075200768237430970916585748283721980662190039978117902082860591642664505264870939030053387004868800451195972905898284035297015510310187584497025115536090073921996295094255337601398570391113582024595871289843865177509369444380202080435902262663045942335397489921438461748128094391831419968934532557930795448559948721845886427825166315350582646405542632625804695123648651162649200808826805703968852492845110476786002203993541560234560380995975430304450776802130594470782842821655984940265718291225875584786510405653015240917200634570567565592237634365998452815926257737570995342763870137850128795501932270549448350349411009505208784574237698877863247634707321175989953778289897442671487192946460179943458733932699377177886736758256584405160663590270983337049749443578027827205863198699695483352288036503498654239592448456111491698079380538287695930103785136640204706863814509123501237297702860098717364506305071291141308144465491168243544289922255430008484950624342181182077140465725259295988206580328083847466509327731434358343258081236748225581644478728299733021043630753539473180439332862624102461710026642044185874914279328990539836299324000208121481443359248886977839309612868188055695746534976500059007123362736189046706592455086065215432185255698334794780298209473243319822415369777114493929363632750277437884228158349759197750474899988738530739026979322510141866956823726422821232681058454542574564007664107650805076649259655335722437328482430754385353830109947652659399055676473940152263322695166821380250696019640816319475125087651238534538325280311882068482155221017038901707022529871495836231215786241633607807045696303683127486926278569483923636766983799908270916372810035161127608241088539132996278847603886921310728378815388853787789422739656391582444597891733790479950668467825432866048586990756462876451829339614719305642316475295900866610152948237984521115706409041224421685953744494260036223970509673093152514741870579174792818604180248139186435782970959244997830510721154932413850953409932477595302901251057224111839562736115178645777862484753752417998287593390749851367645150500668838263360945001260152311353097243869907580313021046697119402722570564092623740628140687637067943510409884701696008484700372976143523605546543322384956674102795967586147578197348741177224743766217484654027404264016323543694218677023959562291919661175162892246341126264175375141750592506508)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [17039114253883381155560270328447401755478565920,25151406184192814905302504451318826,20041308556360812868133967560156344,2505889280203440895351949501753,3070233965875691740596769236283,90258610061329136433578655982883478915634661565864,36601673306234560226730,19311131982071885530319834742990253,93547479530516701859788999249923973735639375422896,4558067285122491841,51227207313542749801576198174590222391736102557149753015936454,137392573279162758239227948180654843438708637312472,137392573279162754101477738540174685459206352152043,1344880330191684417801121313325089421239795,3329954960500169113269414630363827731315467527929021124105124073842169,18554916987880809282425836801972385876824106494,3733781919733707576651456390655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9389150241088993456678840618464503816512004169167434883975094898241863830143156503348145644359577870894241572992642207812454515412120333979314323069173552322326040374927667739433469724746037319146480978050045664784364802120643907655321026840770914428102353044509706728505346069678716775146814999409231414533437577110317618822788089888340744227421650961167253922879765685550212615784849501131683066246635091943504381008081624243400688774169777945771670566040022632945612585084372716786301215635961659693791172272504655162535109482901693056796407271582441725317840925737829636221931296396834033682085437438396298961273144809588097931707982504875018645884241134054419962074962903889709767016826005269601209315538651681944045760769619258515236404665818382653077483522895067300744151278441093283077954347159482778909240521498808077645842483573828808745405303991414216442459954524734986408712967222013774960489241055314091045040607099709353248966255665126550257136672216901720751902742302891631144330977215382170223797244743148613488258183335661923261245677946558064653931282927684346850912904027767728958769741223064555084179723125562980392183095563729936663787734463394769353797424845792277089744390880406371312639392270065641841119894303079884491577825195637572722429106450292038623937645880858899578141718002096767262149805362374719887783792108562663370449733346068510541127197186946200581450668812775334203692047858844895609402267556985839383426621539403576145539083154689305992918632938648501884274072338307526178417385442934594089285737588479609427750444001746489171604845376805142055067456728814503649247371234935051518897650654923443219783168702867103105013115505161733141943923596080416047071143042196429005056372366697479455991503089914799371414917506928961767026093428804202928238796220375951487399488270728075713048092401896471072334030671012958518256043291889103882445479257676813426070078723747544431077035298926118318206367560724042806203303570074963230493714354621592132644088888526971366649532328367492182722042472908470094042061995279442186720074378678918844713666157820358469943893632839818547053049791001759874448088180947723516383264663702916068874546483742199637972758284331848866720166349420309992984463133750386758780392726751797100342136529648521990453546166109293290396738456988934227269801557652681216047017127772060027907886693937884464792795188763028911067099613287859514274428749397056909188565292630409011476966785508740688055736507492061658938644460264818667740816976668514450533321631849042143657327506139289435020095479084392233966920108101681646613979449023552196568519592952629420874115914457818064633419940993437528711371266948617775185310610964636085957981141687757675991389092480151602206296073908906233644283862671512359099056764)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696982703330828670541331331641142769624577,49620195634665624995073894118723686506084170313612962607015436,18555559510109817453162122857941545811464332825,2436553755751270367225032517147,226092004878982929274611396,3369033409338681039,168831915732862107413519435670656067281,229719520261562581226333910,1383071053683586575675502640647921906951899,11330118071775941227933719255681405331889825502,57850538824968112940839,50825399167859867701730365687979558457975822558950057233491781,30506011840789780536587258002908998,454574852247070194982987594,268409573888082166668011339,4035695889584269132,253892933046530587658666920029402670925,41634785253376148231048228237266018352610061450614277465094320435856549746,137757814835016980372136194797914899116792204502924,939964052963605136430976316860694142766222832213174162,30992789678531565876414271964293012,49016980842907547367952528918865127105764397731267417291499458,1372180688714140568184555177949721728788421,3289473901077287975868415751638138649924413406690422614714901666342893,754365042254696018383667387512194136657517742276585456,927959281324822378919467654477123963538630870933514231,10973224405721326509803093583754330665767053310,3050464403865959064571037165567]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 111788367613198419322048838197406694373081414814493541235184919182767717702266351254941049772645440866523731839354288786224705391345007785650986831858295879051040647749075916086223917004029291799283567989468051374069098735629608797208368839676628832906108798802423868515566909187336294379304015644131577237253922947268685442787070080396770920422409336639794675059915123780905944255995829238247565790638687783976591257882106826920730708221895577818846222911466260669505663656373402809434571605584970607513132588807411966925189568051150098915295422707763614337906031318919644247772197010054035556207697353908456932277827775642595406815503391210641698892174567627966983077860216875719730810351549295670906370424181734238089125940339059842435422080408831305068331543655841948748095430752679443718800971897590079613998138495801148194448967308974194419251132122258680163028536190622216043520877169512892674653549303710506208534895098557576525842729705962698291925437117072874227908992159591549469699612061023066220359818567612011518160039140746752411352961376995634701753052782861933017726062500574565418674210962362025566606791788923375019309105806444753927959471725856608435488015239075995511257056009841942385064801334723017453860451672443890662973737727833248195784859097093186502570740615585885390891650527296231160954647488924651399792072862508159164629669607495042667395597660060595311263330611480606057557288816174807455566996701247314076980013151626676665123978480447475877118936057182291678231424040914749838302823508246079857976848036631934591089236777909227963293644937038995076846545714805438078911183015884529531183799463953680269163584989296021625987369517098263130914571987565866379396707915615910536419710820309535197052987807405290347171024972182835081923386169569696085267706735561180321199181559104172395702309200075194878608947836062689964655525237564171143921657031345956227447976601738840623318861892136190835496916907774639047932542510814472915401211425114470290287403212657491002390533266665077983138203523728523260690403965970338489734372685201432289651749017638291210305710739197305930652655245388070404689018698607264184606286987201649738121701589888462641141026407337649931872971460744551533783774040420695027048103435127089620849317559108059460368130403598051645095879142905121952092308009034278106387584654565103720521275593833837652271939357568767544503414688768261414767901517605841750258229769738894294012269224920080309901625603003490330222651423543178966746749387532888879197245429642479908214940065788779975888823979865975469971425217735289337827058230793782007097197757372726871502486073380125322578639437076082714395559728993321489880590168615528502345128589112758326365301389136268358158642384698050760226827571425547145502349507669571132464169645978143783043253902046944593335823827514225114759957)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [760351352782753878340561071966731363163117743478777874,304684728561435145441519635,1372185341336703790170422766253609283889174,305886274782535427839076475,302259497341767512012466300,104432248957,164844069486232948137899918196735092865,13471011355672093955103893530781914388577626244,36601799413621734385798,25151356629110853625134670737811591,2232416505401050035355406680532455640770700,730409932775864344224532104884320028836258492286118029,297423793991242605182691471,297422907880871151198382228,305886274800611399536584853,305886717558497965584787606,138851264668665101208209990627986331091453886245019,2436545287220325404174139762844,848832104048800,2505888062421490547547294378162,2228525421439308221874967554228,1881896164924643589893055719606,757358562983244690786163642715408318132476947016329555,866424290093396,27278991036417385375918024314221261392188166173266474446794549259106396589,5983518169298275043330744290061161227286937857405444041146,10304672454430535894237585413515708,2436545287220325404173333539261,63079919992796474721823203810170675734704615344048158765656530,24892320309715953218156592365339367600315907818852902835339593639173012793986407868918,5149797442693121682752680471039630807301460510897400265528003778718207]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2824152427183694451230224023727640979618473484975891667398562152856201791167224842982936888396923348679759104100674101332167735667308308211573122530699756152975547919119003568945834835248295029602003726533203937944449595326485180809086392813298033735749387331456460832758159254282240915810264214021016865321513799797181086578069590916085265770941144589279364877545223039007421441713302979340171076280857656039847703239919204438113143376247289224049254787271349557750683532659797581985935486525056775470662579044481940848745805893511538335918972621984651901473702868619610866742611774381549800899122690127089144849179456979668714861167127546703845731293924123782720876939277667553484970726673942530661074281510843373017573589003201744773145158983580614019782569370130713919596673281675835136116723388875522571702040312184113842544706900877378805457754265389512928660207073496792633229777003061646663833079350845262379725182016432410395393161138109767635459086203535996991621771045660739151459089377580673170872389257216778321665737390302364598184361939800859506002649328905018496720077719166115882685291570183415598326876744943983195470272216766388325920305884678142436954312432837547418204730506925321322658403464292469609096197943524167189998150873361274842548372033549811997443068312310345680601659166632100763062613719730317424576452435669317788267541334589471726182541496204439950509080536256838053189767751451267967026993246218613482764128779618252762787290047353993155787790998921296556567137016710866236283333783112867207380300272255102549092925812378294607634049461829210947875990781599610774991648365957367173518335989623214595117181313983794073393245288790196822931592408344083096451586193674032386703691065555188749561199887840521528515742563763777640503941602129522950984195363256725548905940461805080356636761561602937932358059573516123948054437010997878650232587631995629011625108960069884358284590274449794660289746018081977178304521494877012647266695395357003431849638124445137864605331112233142504062684891089109657170084095096163707506050145087873367620758223951021073262669737056548405862351589087510801453043717782485065830141568010121093664749397772102347707657389912597920165629420014794778647447987763718385331879156810332933395880530247042164355882023191249953649690892413031937136551167066014064929326211193795866674229605965013626880965373494530595271043506137861310822517719835635877053412090423677123342770134806795525426090170127615261706887770011465403358050971772242770425946146047462445934430578004983757274803555484655094780372237661238660500435124404553835157090762439177230160308318967846566214446040989200319373270069385153109774588638239572373083878996834082293999500393445857700141899176259249346360350906445122392406850223893158332106362816434027638826834679277802194246845601411051242133279736156)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2232337407897719323949993558984027379051061,111949294216,3109852876785516261938224769677,4558137662456605465,245917078204851665446804386282645039994,3763642387625762865457791904667,730409932775668340250334996345356595001692642637392834,19959772941321579582663303643507656,2816396539455457354379393006533273891435658242385375869746984909981177811047427046,620404637438473811141671340489204921219450004828566583573937531897,404843138376125682372856259197784838787384601805830047310564699135]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 473939542055187459709959547488601195103599260034533104827633904669048580823909337268453628929716327442643340715387900896465553177641401868755856828008885250611920698312856584601020497691849569230453788329934715949175789467647089521879265849993140062789436504282105397168581791027981353622298600932666548378699660423239085632230089644769968015724086347266513397876262769080963554399051769935113860194089287600176978761679143969975375389372837574171124458243828687549852743063958215703184322537023665671427227401609575029215026582745740463179852411721234893069929342526984910995800386163442591668111009441952517355802572745635751111090309792281992925407849556758190360021360251314471623138462342105895355498754635388341000732139437321207592253419139225924903835079336162244108326603105147181056962108914613086341914647674147869357610855674544262484105987466091317777881100350315720622468590780535896432649568946682042883148711730261428262620562606452989383702304659692108349038602291987267909321892907652615778294094356702031633219821371968109831412850768424027072804482848241794215848765660583605898783166619140573666966221906963007619988875414241352426556034819956092649902781692490940350405971743508134887537873101424704329061761405244695247874346288858045301070815620659666324946215755365076113799516187818242703647514240467816978850718639941312155375731351575317716128488043938637899495698647649418517001235330958880636112343898188077449203494454167356511638239498336695907834544604738986394187446044849712529683192299028882405991239530088602158765318023146192314617239669999225016733503528306085126639727886049205936323389966310993951571077160298970305553393498661393769901243454010418752566805495644019023121905706255751549136172788498044761876471726632678169952383268564850739939422582934248699892293960194904563441542747643732612397566341376134595762697860343859015488897445500427419958787609423380794033158943814298586094555786968196518062043779000654977810263795456778330963733733791047284398683438702098426012166008333099323418919505500443551018416199390948668878988792588403554449039805685895331223727286188701576588721447391783340242160019255865406285039819262702686555221370111060622525329941145486391012944330864044579988632187590755119784989834720899595385501871069926040778244144405742384661638184295955208936867401102751838209168228915271189500677150894982474390880100880085236088871950147634714039510544264777599954153839757555598014051904797877649586830767356469903068286188858425026228056436840489179965576138451775078482776025741290084146234742802819852096807620536228741041671644251152987739178045872452400259389263965687780102874561122530997266035022911225000014742318635118524609468246434208221393426170061334008714452437698212451685101690036092)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2505862676308218966950254980277,4053725705950604470,2535573237251032055952305597627,3793203039553154298817187163328,696982703330798953934873850656067734219969,309517775130387494726544578,3441152579250171094,30830530399284500837764638585564375,166173459246060642724182800826098101512,1361292977981459601214739045700492402011405,13827670832345931437733634192648360555548192024,89161368747029826690714721233564037469193341119796,137392305621217718678003742506512669858378324651318,25475914766627096899854511486971191,4558058455475039545,208709485287821148207919912448893037885,419653282312542206374512215463524040175877483289129479222305107277,319173093982479522598759759,37635375470912281029969,163513786309909755584467315408288722262,30507269711186178832010646824693220,3316474987166593784394077947353685926454654839561892454893377423289832,374784861645812063100153321,4594091650541497835,3477194543295507949,284086705724422812917158227139388492894538340630519457395965396979148108770815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 121459989037642822732417752837541396857335496394714747650377423448444082423243900879130735498952383486718353422153686763877104599804229864340978406268027039347171644223155618978576382550012928262585829010715261516311705724025808262084348238375772563702995293258239072672622941480598382566485618776522085387072602988208326849604837060831756822677798591812915582497254942141794973133029084107406235694908953773377916171214277341757871125984834564345615981870729496918617867417931655597476670300442535176840430058753057240483517868577557653364079752108598274354764555825776511436925335013870557712513423964441717634589702229305205424569818740967458596788227662259534975889978103373759647112325380318687262197068138214673631481604550890448323467188244840544116441056475809550992845369242680716861706616686482805392868717244062708036746356501158076240345532442946630522268743013208484402857263591032306131190859201538171819201646843030617577293958763887070270427194829771151090709258280116139353299737602985636198809726640275219230540018149997056929737821337812886385731964060959742407367041508543620910890917959354463780385368265036323430784576488656655835238460556328008884084255186580722382726162296465486843854512724432388800606817451816424302206217483350685684746784969039022676469947941200788045310416602628724337305599156917811754977355780326572035051870378440453623388734323518977683537616541664914434550925994814494492547785509665050697233692566501669114231701274977461508492186171810387330340856818415011863007630302903169580121694280240454328901118773971007844635451889644263568313485624192003254193674773627074746828977619099464037127835633965358471164279112129116048053522230319255941362249575245884199023404575366364772503086610672788155216951975856617407987476222889679619370391802405643660622285837923200397378712518094522638252723807205284999601033054661714273349389863257866146166580319617097175314868874012933684522848925827470216445621482689589986053630162824300122795844136318975807611362292006084609980151710205316025916365919091241638149050992418246484108634689628948085786008004445079691555016257105806173381946488811465629478800887832362064198651307747466922586416324059738071324640675951899897606125061992583098438837164738657520635496307049271510590734884535227426746246064961011079362307131625394672904225094353333321355138867964333193272429114619047201208197309307498541696984155082063173296752517354978820458702288532868590078524846212491799596759320742710048055771272171909887419361927679303375860084948661015587414364353821454839509628822428962522444941356964384627735563038785432498047257757849593304333712332045340357393436382741019468950585138306748665451415447303308695062266016733461486667597447460631169456989585011769012254338449977489662331810198223215325478477355183059577954553549317479310826665764699543852625331397111585)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [101210304071,3350816675993726536,3855347388884233808,88860831313,1119225955967157794397414501971,4100197654363700845708936621652,89161368747056411413087766786521137845960818175573,113558531670,96378269272,24502240312974299003035039470792281,275159607235239617200023450577058016862,2535607095586705455271003434591,102284242574,5709671416650001301268791019521783254786420368,29938104376723827339110959797415720,4594091650541367082,25152713539559085437913798896758603,3763646032554925964267913391952,2535607095586705459660723204061,4053664119340806124,108189167603,25477232093217512236695176133128185,736405378269154596484231127537743382512276143990517759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 46278465828249815895239904776072934764307642350466770055966836642632947886143762996851280659034874704936260299936287181017313878312356369279888595188755778681668734813569096315990850108609948790270020066324740646120698003404771560708628095594425834242424629039709567756123666898787269361065928877702181864080792825857393288788724697204526113522023722856789631849224094686617281734544802867382255934599769026377913289568458920247207157892491128296296942113966443629018318764817174950632546094649972097564210294534640156377503937961856283061030100515817171884349964750398248076808979897205899565083332668343337650641922333236057757358587818866645124664292353000945600682877111611101629284597940063327117302835753501444941087016080207067652670579694214399900548483338545224474652469108268656181759365603196967893587645564490840777266448660229461133677050655951826004015888530362986334096062008636154757172712452993665057588959885081184302605457905386461801893218956974927147750259594035928788805199091413076892640852333618513962829595458775403770420129230816395636864812337102817782628278873022658130357086832063554925623334221121246311150748250032762259175303000128142689921978348823169045398709832899593679293400507686136412952600994566609444334080754903950311659959215971834908614256340343289504012990686575301364694368423361388942708929756009225920749146995062368603415976710761914278110163193269663190765815697037992692076766618794163714703833640191261425697120794725576769493282633185643609822703357462574078902678791317687486702492044533774797351787310901095982349071922540705285547230420839738525024092389817212870999400625996933364090330439740759333031050177623607498343274702864374083874954637769933574196475806596560990495669506775011174435315011524258231893098418009762816700322423691251199789558857296275313922561452157665983724490718713562699157515319175469661835931533916468767085441073886587831020802135525251888622797604284055201329138452614291178444483818642573677009734601010064240141214569226118000071321043130564518747320951393571368576094209088451038481259220602408896880602911095051736452912198992172114317091139337167668839361221438685431590030905011758129331671894873544826283969325145532916247814732325360035237257923956277630385339752661286399703893314377506054468825555530654432112923950626263445806613337275801490441515987742773326077765151361230159243015864282564404221894322139821305011940681872343736421567699316437386737346663864014790316602957125650161440369053241415230973181040167789954243072642283834367532966655357563678320739048717935883091536163583174542336445768101230228720754386856394663244816569439912696707376995597072097273823794909361553652590755949053659529750708307588325959279391899031855135314202500625609757522279743369941297056174594576498191429192380961874069163274334589891155239952555690791996514310810541582128807684224960709529487149053)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3350953017046642689,114097172482,10883956145877664390949132132939509331798142981,3783433726238289540885537304594,3783299521305122776650426036245,2535602259293131190792034725920,19959772941322316965993508047925284,466224338874405,3783299521305122741461758980135,18287661981695822283105577121369513093571719216,128285998612079783929757094664918708288,4486009690011676744,33588789527185871495945218524885071,222564868873164688222773693111585282590625306602104012972651039279084676722771,297430878405752606573146196,2436525944407211570102243274838,1119215073272697198016157266008,20771653708129330714904572409163869,36749823792141086240872,4486097662754631791,30993433484731068329155527873441910,3477198975971045495,128285998612079783930423636205862563975,229723062540942268855726298,1881891329073827319744087929052,6228798283457241474964809794671769322576211965015283872049,33914447000181500003836463190290740,2535573237251068093537361277268,20771604165132049991791881273356649,2505820363165887938671947788659,3060328028448395935792596398454,49017324148853311601922506466175454298793429058274589085151622,28272869511442521291389570786241640394195059726969742825274008322129670646,2535534551182082510254181495288,2535534551182082510250419630585,5149771112613714459355563137821462125561065283037661890479954017071615]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 163577021216267222651144575245551459014713369008997534529711878721705604612961960628493460556956144110055215170308990906194159293158029748180154429146345248984906971671433243831300749603237777887823886618307126330746126325419879746565299823208443486706384596084295733967347470063978888540111074538740330580529772980945159307469390838785311358832328539231137248163135822823363740536847999748703059730059026256098240270026878318240286072307390304535941858352797116486217647597203478212346862754059508114161616008860973526776597409481455242213600734900222242890844457470136172945168264339770169374013068969915953899138451321771380454262836635553166316595508368480940465929064802641579259423023887440795051931415277227093647229997537797690086044881329949186837314423732601423815220843550552551141762247050165653400512539812929460242150931592840152649869001398929186800614461047664467725373543526342315082762678719707788803605659395667672525165275929254638522400622358004393331806682959827399537372127359644720246064556355611395266782031411299231627707807577089620891336141799168175611491385290250560827612537862404519192632791731609458905397729729883291848439523969236922285421881782477872474694930972827759683338117539619556516255873061705620517316406448830243847058092975747092374849841366555952718707471357600484721903318346935223773658317257721623872641575016080671654810413529100474298068002615488456006050341200216370785695613125416587482926909704044724921186061415358753793018797670349609652222727937140563187379815271644233786415850663620808333606249250292201827383186488894623662347375057230054319312392810234357501275388161256943075942866188646604546093996345915397603491327265357542779820789253632981748673923709966804757643799478048451971483416520093239084522724425935941561732000549644302301375478051358140110763415305876534153825921652602257526334447883430502911134029331654332436796473760519012519143825596653814154749291056625663462429856652633960378990809209729943000907995401271827718903649611804575623352421961511170963840633004051159395860268971609777215027113391365484053935529805395598148759942937017574681499119873371437001991818007493670178468245791923899459991159234060507531068540202604618849938766966840201676933697007172534000265440608294570200683842081385201188598033334999557254036554010250930421536112700453545179834515306906812517199191187714448892052021099446212628995241329561129630602344889772599459324325804979629233536086490695009775843631103851702556971615027423073538107895778122041277748738258360036563239827039321793921480608752842585973731635098338359912601902032715824275844650411110528146594526645237075072511834252730775022492202657986472678399843185251940195472323950231761386265891180212282363520802743448844468984990224635290401643748629739638071972607989753506063406065206054821814097666109958032477429955816158771829080854972762861092388672882087421)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [29856974723800339285940660092449284,9024255683240382517058891347349312962761341824216674841111,167502525477800362327216208234809537049,92816327200402456211434846238802585491787050562084,2535602259293131100622416818730,2846554266492973611,6228798283457241474964809875801407737182893660804289016693,84413118002228051727808036518541374331,3424318069866531917495959686030302144968966693219855673278656863417260,2831107562542968254718147668656296568171618704595900902129137475733177067417514996,114297668579139244215746499184265096796111930036902488015332839543126263411583828362845058275407180799]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2515285362641879099212583735285754492651633344644993597495461502339954571874017521801545043323351997688632074692405165409468336742070518089414518988722206781371532888238303822539379708143967861185599147094332485557057765553953911497290353281415170921994422656263426320834854595971326256416195970767200165787247738336392291320108801876895900089103271256746077479693822552965009016843151256464222142683322298683532430590602250613840499653222492852615650204204156391587116280490422913992967664422293737240243438339106391504367700213530299133675501254928352071804974597612104593837064569392276263763099612106826813813355240301029391912957072499728526846760159444448971522045729483217635401792139159283835516236360244353067056626937820519776440896524748762034158076512633335430935942199416079054663683771927536061004358990932223317301557418051821686494778926216810162393821513876200836848202645673421711411788979696946513500383691488465298142618855840388039468325291143491406725136850569221038242361839905791188187591801998376435070107268398811419041133243636486917299915353434601879634487419867615562405145930858469194604093566694421109628393924301332154760730323845507104617477467284681045869235421188571545276103627868918602810817980639132040433611055188202989140735921339611077823257426911976244871589266758724235457736487792740738442578125432412577824297446145414873541253466611342751916212180181853901014335564611995805996151116400050333668655912636039216863281194970251590745646512691482439924935933811645934862713329885290458624382405062825878482905161743523240102499662880389078338801154447520294654174208655435369985554633729943887353359425645945074795200816230489152165969652654235243017631693328262962827813875721312221590316728236239127907716267177585724495607740677882370684590525077095225370679190483241890039334348241319312179122610422406444401790404340055379732332984824381060844980823115225628612874466861902173332598379205046519366322509820260502142877893913437555103995378575507947591764479133266581735336265658544660563912089941185140986206050947506187360784639048509057641904967102937800782369907142939550302970134685423569719595088176262169464641598938461492232122010269491293230389443171567146462287622397908821986556200722332742629046733958462650501389236679950481415713927874757948010845408127689051912107196342101074449782067310743425351558092139656095349330444169088231545585963810342187666464655374679435032581950222085199492742896932040796518764054994957580891680588658499077672657455811780816855273528642050668767762737403152527451706215642734253578869897848745118835268308456423034987679935365587890204537066997599323698241883325877739990574941494748732910016629766738736492490556476754644288769226265778848408693895260406856181537924890780)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [128285999206293421967499262680810206302,114094945525,760351352961089047236914861995408274776756506199995899,297430878405763610013021692,2416739461273719753917286462975]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 68641644706584947550389916477896129158765550068601384398337395631915123128618249971308393747773278915046648558470000664077251138916365005499370095986952169782371501560807883502955176600292625022288728339299207742741153932618885267863991879622023232931823958857254040260066369515152242732446957240944205066248172291418321644660115981469921255185765025651081631780444015742841295629813449380414310366575316347670119517357269449059626161980310128480881431680543956392680572488546751935159420544107335545662797773194068751972889861125078920254770364966871545533523380706326173558725105001155140513373779396107990337512787294863605007765356200648021263130194520944501166876807992803943874562150232620776975185861398658052202076894675073795832732133814109337686577827637356975719361675126773924258451913279578599599249387672271559020218908650918946333337220270773516665079424036311117803089464321801863023937638258992419019705807677939581024710185475016097893285635221331687801835828104244977912575800858899687928050691024492746303998326763120861180587060327409159776039996807633173326451915944793909790625792431811542147589296408259212446252334183903987892627995461604164481397600601222160679285518269090325855085028553745519958540961002268507357463472253662084272016489968565263933636269118290846535536421459084764588855605810962592836525912244778697128096674000361540540023829856206577027863417824563808314337137335345633219164155830160690735304824812142884012742646683365088494267494601454972400003021578788264024468501355437612164995189137780368714022197454063808157729552321287651717725544075752997519041792430798209113951057292614824709711188359676939832559644965018342920378217075895314927718736199530386555915700759489464501320673419369598439109679389520545771235839940495320753337922894251222467125488730452217461150288611874726826322188214503385286408997066550416851114252315383579931231935626855674700785048838130273428287962645881349969167801769302935519122829395342346644949743524915243409968266412012330402794977297329506101927712779334388144841242953883678400051796665336642033131466669650541957375275544663920241508621721207736794055377880266036019162628595504765239671138386819913926619035622177068779420290638355040461979650239999776423973899514199306629467607632229055385387316319232252450980313682657235140288324199842612653289575777798785425036269920898810242783391095528936932086435837346482639164687221259696684057035287495607089842747848097211004249966670772261178216307582430436997032236137393563086634845255817789892036607795381870792960268823527695745865358632972741978806423202906737846562890117100709276793142237327651162709830247432437738955697597129004152457463400271829973337821386490462456636258586268243276074988)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [921985396014036066592049157471427003081497150840288777,30830530399284500783604893213963787,8600633083084024581014113005090317,393664624539150,28042365964654776923664,3387266301803076757033658824209,4288366958481865786329352320531,92816327265757940336101701422975371463294326814228,138255939232545334245889767746384049686,9898935108905744071087423971833367,170161874024157863711621395535512876576,20771653682738346421855246325659287,102284048048,115170391729,108808341820198209905571520,459410703171527897864091337,1388518230740618571661052367214966217619154,3050406367162404153156858984148,89893234651996410054604387742724762331332763072238,71786506460144258936858119873542567682,2535534551182010452659606697743,3134635095102961543,20771653708129330138457019615295372,3477194577923684237,6032632858780914454398821396709906389070898967580689446849,24502270023535241852161637049776066,631635859755516942799583274856517872203719,113023104968,51227133720832079353120420020324294679449177155092742874740720,3278759083030067185,50021807587985066722432323301682577645520033656310516967454719]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 24408322446141589874455596780753635474871688718249122543867520325139144157796973813864701187316692626646290585795865908240531074570504387909357717159720483027803304953649680603456108816877321078538664589740135751160759118257110322172381298022560480653607594771961632533424260124074616744293930638223731629403716260059726154258148558668334876552380007440007421721770163261702301877063440883691444313010610578074435009909396681690111186035009853280819051646980536482648519180285945478093705787876115188361646262549616966225681331217588100457396340386605428352829229280521485906614624367632989237153093281897166911095876510188889142675926655577219505551538261741023154922812254558269217877319970419902274487178720227882916120459678219329374401092444309399651042384742169046672206175370185417918887626078659929365367586418173079513026840641139363768791148606065202120895284344510471884822770050420469094930531848234567966898235497149721504844718225147209569970763738250657544038332297964318162303742458261128291840708637091261696762478099909555512431740555704102211728103435330648261619012025718715623197791481037463169372088097973309603989493803338777300081767149035918147894735142518178501473219633241052637907251450566383965443149051867786585638526451363136856187802253798380100310951721324250286312600251631580050046629762046227317040803410505628988125014396592242798760304892501279719734205895574514491224203236616356614244208422213573722356246647248416533444435132325434141691128520164363633510486157673923791059375949914756714344136741474763774219156137615820419291603608807497514626941950219656898839430526206300182412212561903560981946716914760745242019217733283478488260851567159325443381280968312215146313445058529726966755846745644948626493977386160644283237596714396566287117166410884009920384890759893842741445353916416592669662385610144898117106423208526079964179165314383729850346920417125815604936483941278614488600525095703386372194407706719991948231844101410402357185673813954558473722461686993718550585619460231817493828348914286750830021428241375739271636149853680217590103044014203150403834849306226146518958049382083134485708664850690703759227386619408704813988678941342450358118264406210953885228527319298787274620176978474815493859838124446727269237354728709093787919380377810718352227797490909292572619340289975472808622045891221721420113354061254156847739518303952823885164363410925555824047549633544604065748635258566437540577028095996334050080741560469810907337690897692820597194328873083444470949116470076066792909809497359285915595356537576855999712550073929973477432725407671008947007062173075450194466216853327624565345851104549912793891034888849854740240815935058578247451159252995233300658399751859233256509044193155959481084344732202926508992440457358352397175131039627779143672984168367518460740996333487547089041070123531901207062218557778148336485736)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [102285621476,2535573237251068091348810643686,2535602259293131190784246823143,3387117599499919468162947463400,4594091680337705193,664302963572076130396118206641637491357930,111947725035,1328607927963582078972101256721281667971323,2535602259293131225981238655228,1388480343035991466508737271181790590449925,26947370197625142779447225512881702536177782923175233581697078469371771146,110338685195,241813648722548676975409496,29518267666326742808921,2416723739924159294473982753121,170161387176995479577843656787973814719,49016980842906816661735353864628966260934968196826495693240770,3477132980844902851,2525695109101813856376252479941,20771713137713992640715894544021959,309522645611292308568750537,8544987156377194537838186692492977703644805491104817581210625673442856037238335975840936182561247,170161874024153027712744614702118517217,309522645611320895871072738,1897368296785529123003447564373732913751133424559976222285580042464059832692259312,2525695111460925094493051664881,1897362868810153210106340032125179500772731383636228554362078504959365997531118078,2535602259293131225977212680703]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 200216669846861924451196987822640139375018448199314544707485504567179402549058665975702452165621282369089005483991328307577044098426008059299890145079817532962878116903467250545613440888774159080576682620053625351097963817261715980748004899647430107403962593355558083921744058474367228690890493211359599162629062897557513086453246501888458647728257124439785265438878770753268832463536478459020490505741835435370167497643202491718080839280084157274180764239662848988370160300389481440140386953850579090473313255529319397519457640646351602340208093736382403106454916599123424767007410568847132507821441599042077901667968284619038950529234372499053524999871608503046219470728525352222190143874786768810977208001226916115793244893217548581090473439051462442570489340332877511404948943470901552305967940285295356784263358808152949514131904081065790162204331335717727565954977671699028509443809556628522202991285589620650096361683489662588889021960890762921551664889230714907752101418900781922885213058737051032670970164420746656345313242924204810057440355315049914145718394593725777324322723328817157945362307100724849181984919148885079801711319957091072960439837776605661280713414140077685671163797177377399057578828754901031996384316042034186670933500766125426179976776535475913353980978465654396243394433687588528628692512787452074152220604155380361811167025135666231095470401962686343535187375722348161225046391207018614551248138611870850054567697366753173913151612865450941527707762126170655964431914239579063659582887597639674021876787946345665641979972796770758221156896523121052076597644093705331303982255295681972468236941916903625045321400532836857262412867375760657188807636450370083502392513858036582937579606857560187722234060365984288871606480225672020085611837141855138123582554905867729512959759506386183915569781853333743838068523885560420069555447705424362455166660774558142165466308268876356438137695095296346743548548527331087330811400532520410590320595884277772999952082552410264847334631192195096974293825154687346602457990296928054528441578718744758306363201593113897651775146596940087568247100601934623928575815720577383816161422357277885814208534157007288700219704467783069433610711743643131756134461884393694593019445041852634353732871248994705286437612642630594076481952739539385176567970168837443945536456033690910352758830188431500505740305466279368394244913148564121605330014568489704329684628932935227058446173261540751054460292537789925168110082573967130141536082611152548039739073526980358379584050689765742948937654932433227087907182245044415438790354056312672178244988263513516816319831782879451690396797913598388129205351215855211673952865507985630107992527712839851549610057799480453809513393392747465030467417206832113198754412783815970370067462743142791122659564536208502609854755606861262596562136885470127252055657889936772994712108)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309522645611292308568750697,942933098223581972654421611823409420334458030217837171,20771574454575684727680251181415028,5983518169299925309377764226153347263155344741701969132350,20771713137713992640715895349295937,1252323525821113308850080198654436314692423,1823251405808965053510123789390709964897006941442326852599525060075046083008281497,3410834800501621032654146426443553403941831905402117426865122457828273,78432646458880715076033638846721899444,28272990839433862733729792100354773222643731622457772131855275795443235802,84413118002231678505266880406065495003,231611678348552994432374357671026615549935518013362443217147396455001016384502,421299188604440334621694089448030924927217531404792525704152366078,142237699884677208951451665498654096383]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 699560188867305021750656118513991680445916436423160706819566130156476336120386369655590318838954097409672473311716298092201207059634416041068679351907842516885319326040631276896418670231731894707541461251085633656356779373202916075962444314146804434654432106390398544446864541267087379657208361049636759964506732321514901597919637236401598508412481502399721448726013255041749742047093562230537074891603324444540668639929521609650329756936717022719226105614940632322879169929638524158050621518190109366879291351753480543744209236214784867954846279177328071722882347127130863921451595818920204220902174178476545548741933528698798217557350638766937786896667653569958430801263748726260484148633121875753462263351878698775408937160964769136694992734077801565817086157308268566141794924859813598983598095783811438101799218247040006552888866959514023232637633521320509984903249912041956712181368076737692860662955156055209429062075430185317714050813358080969311848562170888242788620134509917537213507520661568746268876863253485401239100587591597965663911054536651544793196437480492356975076039449496962330856507618810499472494553376332188437386987791593772197039548513888691965612722695665376067625581007537941422654798185199930634534145770716772545557340981408644954802904593819937600526900779515233303793632197847656094265857124497505194559412856435617081810809251386457622518601292091857691759370286037170103705413905526016181377355068128183783658865481475743849453006055491294400845653192506351747314725487815712334856046720141699220351695168013324516298132117179420953871952992075466309240557124809695689268794998722727910670079406270697347243082455075711287043881067005074926737948363998067572407235295141705776338734815055228728004745391846989332613911556043270769226154072927290635227627056352420659757213778069056413915389333167065301261151754474765620463667888549232419801040768313028962079215749126719633930686115660996897982211834365784199702469601786362287171365892033911281077526830970403774125561994595161057237814102677446378178542600179445284412015821504433825997452413053120514481032849881197763482730298178809363264763112083043308362660780855669909161216029402168306753630137154084849914068947054927846551595891453378378856033534874907714647187772637493379533647773182369364941904305603079722570638841481992810382139363438097802287956466761099008563952193280416045204174555437970975667186687148307987941273724952611637208280522335077495452764212714589445779826397330796011723654406367978496916973950667640975683243355938345336917756728570410434796538831935403114298145385140923646463268767422920506351669567685287810371468506893046311569313012070575183998781059665875817162491136947031037828969381800656756924629933066549427354679521749399798088348084620456)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1897368297227294838715482029104918329377242164647707299377608557501705665643428925,33207742636835680074815,730409932775668340250496691059872087117508021521890389,20284846099372637051291845802966102,4522025277860920410,3545749223199817133236352662619,89161368747059072952362156959576673976994931555450,3440877671008910470,3793203037191682791817545268359,302259202013680962824387720,696982703006131824495057818981187177659533,4449958879138987154,25151356648453666720943343101754515,3070399609965988300788579679390,9367352144305935137805769103995892730061027569322678959281,3050464403865959057973161639115,298632719882923624488353103,2476109802223759500195002760528,1687964715001827585640003143300299516525913,90258610088557708692438660542395433106828625329653,57850286539813209783798,4143555776949239287,51428270737491857980317506568016649958895002473341102664400383]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 159977359287599089721327749515376397020164974741387136380991294334803552608961133827002342510495111387050209235903130888965232163879203763215292146645950173266709149927063467278221632189374220507279594898384395241947990000669926801684318154505565673134533831519241284117415134528521128180230219943547540922633892908770396716075324584432702398781222415226802038019515321447956040737956927402667126371265672327086625537449850399696643218231920381880658093486529414241608093185731535742536125260733851208703574822381514994908616206254221800553911673477739728900502109212948516551010899451130689195005942955176847176715900682895386942540348997113558947826776383329912142728640962928276900006995662593092466372804659621136939020841241754647546928050152406564586602010060304112889380818881806444095936635423375340328930407935041124175187162596536752152354974130762975481738105421745359772980480063770379357985193108520421676870195724576386264197217146938866153631758121655347504108415076663878929228527908332380997722306882346799802843257184986965687539040838383580145325928688404713648508912667891981649911971679679551291645464904266807821146341622057443480659415518222305247571281438695272929971897800036742979131968953262288551848001816318900731568186855320933030150710176393713906526210248499933077671543232690467388672869924362606720849090428734006765174851908231883187439718147521459438292832974025816026368733565168328829337107859848122718996536944672830882751176476545025678261064375370799588785960048168156652025634454449106787137611925760608093753486443999013617876019672188513694159924930282411238279504778897635728698450767597566602597474800653876425541043037724896034884697198397895948857561787593802364824903964236554320367699016683010686357301651726838433979526517478388370901565075824222603063895786211907258147253656560529223531502153741000004768412743823837890579652668418131594349577787704534050077858837796995376307105778684166174897700524705268605111483300460061890544234318130085244809847979352519524956416620273386768587771827517008912507683748903153168410157121867150432572529686412860943995749427235850977304738111067534777261702638071209662755913501801667400689154082389244459060783956038532735337148148585962960938394080204360933184754953027839747063971839252784638063836131030023730446136028891411664834624798222943126526963604764009515027592877894717988340793418585723575369979580391140184210207913066511688779506552763149880385212380907422201483909855452363399402254932085649156407970911388866043514088001037820201053777926746631149170307110583163308054064379454969899816409734580273573315366683479562169757949635761276069425754109093382856507055203778404931440920281592138877689195056257209136193331221441947148239272160123731680202598510694523877532887649663953328615643203661369925579021071613174970063645145826301)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3477194574165589526,3329954961504726121175734033231053658055797918642881489635557826772664,36454639629449381002937,2416750342048872217323494325988,309520579395704286870814438,16816106801233380054107989428950184952853315325,11017896739325892174365112811088619543647371158,4558164037853527959,298633162604781393517592472,20690563619714942831618274240642973,739398533845464749605293084809491114965686793177808865,93547122685928412636895042010002187753076885569506,2582554049001500349232852741353229641535457920689162892015577885480116999833685957979069489633327043449906507433731047423]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 787077958773123194357573250019568410406749573079736145573513361339487940417109553839709604437171785973645580684979628008646141781238725052669948009099705180947512376374394008397872714653107034831196045136604438320194604590246714751720144786904564061784311386155155882845013592205436716555460927609794306049242172345112419642974659609456333290674223277491802472083504242922021759340456676244665111772751335566083221187654739038887268627460343702711625975324577459683485850628744895927669965020852444093656821274695670101815099584346824468950246640682837879380035942765564286720717095258814023853738755937789828150874871422530294676922283466535030935000765070461987550028026796150403575793184096222141482699869558593656310290186238873784509848196223284281743564861967972671258941864857873588553395238754446823436508759712250230923621029066860684447922511227967632856316574817446897237019887557346031314050500590252356935164814348625672393989443745647703107292104162198734822676293896906895431528825416110284743836119603667151083014396284077063421995445791354041143757128174827661893808133163969512835063484234999817297730664568927788207758436095779335102801967780557497237887082032386232380852385723793804153266417502871611053182625403668613179384607851778612983734800536185111775526845284186304984486397288877785401309861526319534579847150581370068934938436672627970600474862180668098416186379942465363614283656852043006004149411182930681731378487146989077473928294524080780018654020762952526138833466219900331452520257055202660571133689979836304429463779531441983825292138432420118906608652200536371111716201495634882855495695698005057554322872213706533100198374787964820493928571299249039225985990700969052615273554624896781430063292035798596733534943981678215565270400887161404808026821988800098258376204405339053715687643975758309649346290387947399674447233532840857154155384232066844222137851099324186274931242214427846018171552056898625851628668691763537448211383175069094818530694029929404966844667464904468017649602417795341703583763773372285923967526482194117696082038089111199441693507353634142245740441041566794776377747206651078767725882067855224730877316922907799578179693999242852605324545763945913792417825865971543806730626949818988995030092815657472565432609228429234215870303054253733721883659011897127185939059432051288873148540817039480224537931967221709507652656708081389789875841866361893335521756600049145395298252923607562910741794418125554858560763779512812351067765978994733085874140949007254835319047514187509794039731868176005025930835827166429224071021959937275606209406227973890494829820430846570126440785263934523320763374823224050025402326423802096016242260859214550782214787114289486351717394569025317275802335855834599574377613680313195169869364)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1233270264150701024643830110311481227166203804655370291,305894687524834084006576180,34235991835041696554789660320141132656341298766727016530840381621109932196,2476113429001218344082526879935,1344958098062242697060888685395383675666738,3477194539537416499,113277394495856408332830074477710385481276186083643,3329954960500169113270512273053401737175829264878632522960816323838294,298632719882923628784173400,4129915469156687636049093804378,1328621885588308711287857795409891839328606,3387146614605051960194824257888,30507190368170103677868103079575908,2535592586705766489045004108139,56965455423790133952876,3783299521305176830842949812589,2446464524012787017177081102704,766340221429402344790841696887827654047679220762427762,3070273862641348312204681232755,3260933824142262644,158196387578636864997517566537238757753,20771574470293639006201277164831098,82361852633353511992041462161033736772054827223561877509259650,30019224103154753232419264168444292,298632719882923628246974855,302259201454988289433878920,83570145842181679585315450663196524257572748719100260104356234,78660092299,113023041932,19554580369218378979874963997868435,696982703574168051256699809261694903009684,11017896736002091849769441032030985934601077141,2535592580064073812629827600791,6253321205267430232188414774867841052151168129369117704657,51428074569077314767799566942911883678714769436300261202805220,20771574454571847336580308647428585,51227280882317312210741756754511445922201584252773678546043391]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 58870773031150678912614121674703017414601858948798176310878606981352200374300073130345040907436797833169163688668413982093693346175875329935059334512766087650639652830560712241080541166871781960040468968415029459252354634480163593315198433990948367974180125024634391142068355431698214285178666711389620771403996968578109819171211494084793004667581097640612458698606702424902465803791530145767894099134438872979097455155986951769038780362705200890054786065898115198364944655787604448934092250977295260769593753670198795376547685253105273714461721700874671182866933605709309723791042972843633343111553751376827869049663326144931189262100685632802304837458187309521529226299577322444334462060899967585216362771695479447228692044715941473366985898183888130785193646732728748787885322059052806770806818673181064269552883396907105995081699936149534885524031865346564987114902089906351954805482188919974367139124517189164828644418738846463279790341129219029416456504183502214933559307897419096491404036740122284668542929210546284489986747846644211434332381129162238149394490782258386304292761853299950850966850785820255337969673071207388357084606258573274890966292100482119325405069229463627127024251514742527148267701311117847196299862013440745132719268552873434939321940037494786449118368735984939198296226027412061780367644491706554130491149718101972150155121803160416731804082041753887221757218643015859927768508297942296936561332429085246053041128857286201742217938274377983912206833514508902966941129626246788626572837413168789100909916495058407131471607520265282419397888242087203661530477278936803571230356873934252902063119601700471537862819455036061026814427573481454402803442428636637974214428064986697408057593317136914576435153665875947386795058080462525560947483438543732949833013288793437521052225854491925787040842359713823240415104858706239339394753630514245627626518295254360905672929973485095937216109719454523851985246557475508789735173554886895688842180786069750369662427873721812854077656154252898100687062241521697909395665018131948071875033041080625873879816607322597248424915140931326338739611431408588409148931188401438938263000490751703720774521784343407089390274757675523035472512633226258931409267972951416252981567716127501536878686606925702487950015410278457154491771367905136362193385001899758411320408694817709562852590204512762738735296604172574712994061866398656996504120246767114494543657284644705583161649691845816964818121615878513786307930707372542634324424879886607390252956823102165278056206968763604877281864884281521474839121448709619243469417880488819728980056585253326083542941851176758885975385545772269442827260183772738950653166176108956574059379114892452626286117275889607898942209838422318305681043827909715551736114223969607009117522441119148191504782262286905495602425089156766728241598913374803805333586487515437470536004455464708095997)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1388516236492709266050143624773020530131662,9006469462597277129992961671119570,305886716783746862508917462,4558067285122499287,11017896736002091413997609696677224183596204919,20040932289083627618446118254166947,618759534689298287983578889621578353582912044583548002039554262015]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 43512840648382701634632533955570715420434177498438433139701068776104733399562971305145957307309430211732316714472877960127678525304566482905344884715264664245994484112145463508170403493274210887868881745823702086331292733343133976138664756664624923710127358812625225065946089353309182785041793375222654354675323814130908004520137426146683687843982840399185016972790015390110633914367209159843112171779571409287842983022117170955303988365743510055848669985233703154555098665824628428894784426620187083815113386287885227604812567892399669144890757507095884608186363461450723687194779386453341194958877058724168849603682140321294597370772778324613335630540589763328685453730656812268553795220187326089853310163425208163267374714543430561395976026759961103310126981114483363542135826475387862030976887688568643451526391084521455835961641780725094253066884377018348705152775789362001133636940750263827458451612207737015936267350028493809765904956833423901556680025641510528423663680428160012421600055007392737000026632209317358639101775648295973326698561624528638088431951257850125247827567345396006365809563512538382916525910533077748887269565814698562674786788331531922981738506506650708169935088708186920910487849480118038605876538900892613339885877904570131090215907926481924940225819212816082686064528334797326529289938393379963913598642901338309841450147535410998674759613890303673256778988597313055632953708518881403012147308534433947849795694962257576114628093896022078834105260429942698216828825927313631143016641590565210492165213623769985178597472554542240277146034506079034577227603826757917220415542243776639418114373358338346066721887663847901596135155146414987680549309509219178310113713802772538780594223458212153391083570216944362942498729864629953200920839479896949164662319464789930931747166690156916579964425398476279298510839874532577585865099277523689602064061154740406096900195768600230666726770522133306463307469700788876298795104026888389003203814438367950141943831547500526533905027535413539420508321677553964333216405810591374816383643813991123343410944051078735859035250584953217338347108333320494317333895084958222599711467299083949267525752709265365373170517499775497009788662304372351595218654639750901198953307093330209230533769721081862802330409936844754407790044983549092786791676760446535774758780515819933368592844042630054294606938821410820689929367758741384819290128996381796505353241975498828827250234292137699135230526267750029519114484125411409987000937171899111743216668599151216105675816213601429991063468129159723174697172626543437394193062584338253334624872726240207102569093198437420192759939373386531954268073727104471159753549583142778889202904153335463318088805525198180301961212497172570893543764830405551798764016)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [35569520432581857264709,4630195248981492886,302267467199971058545214619,120899075936034176599934327,120899075990083970003453304,164179455280335119575226451406227391868,4594091676043068797,2535592586705838553247386486147,42186763145485003156759136581958827251533756646807439846631415925756020106,101554786866472840134739341,37045007528176639460751,3369077396246775184,30992789678531565876379086517945746,302259497341694941020898708,18288010449454015266026856595832104781306578375,20284291487721875716333741817087433,10883956145880991072629341350335217556022773196,2387020432536822460557791512016,2525669716936785051348640908754,229723062631014259792528853,2525689059749898885415436731863,2387020432536786422964679525850,17769203334746920468580101931288030,3793203041324257920268679136735,89161368779740803550856121076551794583224475076064,93547211888894583466324383016023987865951637751265,90989360950779303604416334216619841471039199397346,766338759793895208482777929909371211650840600291198435,766340952314025483428056915919905057590263054242563556,766340952314025494061880882199232040820719536485320165,766340952046383873938465028128983954356169266422498790,766340952314025494062124360270337205805479279731820007,93547211888903223691745352766974915932764175746536,93547211888903223691685900213017907699210475423209,730416875890124949098886524220481141604448314374112746,730416875890124953751914795055661928299541516717540843,730414683593040239758094297333083560666027566006420972,730416875890124953751914795094347554527209650308138477,11151701211846303908991989438710628997915362798,89161502600546213366564943311844668518983866926575,89161368747053088343098311743162654337988798858736,418007175055419593965839921657429300576453668699828350943950161393,5983575046925992906770680113844973502037693171684715939314,6277847120231009679499806424496111867728087978307740386803,766338759793857096857439395886219493649720875236083188,6253327191578136832137530543487641374177009426912538150392,308304569161698425573066235,1911606726310250776808783693309,169492229334964302147245947356688827903]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 753365340784917605367200565434742799028979381919737539612767782595642319845693478672107915713596385378940476906958868046704940936386559528047453992187080709077167309832461880027043876794244689648624176504210022531073938544013061153681225532119413530546957584476775273966215673181293144569327409095408543859397252371738102754041206984383603727114480034076364127917603056458710588694560418908360140821481192489386982645697055754596321119656787576852653648281524867132174918389866504226187094488541037244140457671984191945192289345251690253283347959659294232052785224087353515373196944036623723397523358816422257707385961877285902314289907734671164946582649788968161499785439339835655713118723381760300267841382881758250400010700375799369510579016703782594979365588647701433627897027538281404102054497813258191083530436481653467578402666055771205824125723726230473841567996594483401035227202857986761489865701709192267016300832831104120152435151211603376797338299076684611805049002894692546448313061373335054105052261562001098484893764752114331900714964538562040770268018396297706233121601645398504158029816769923365743428418307544964643213909014230726232492204687952012678588915569053468389075458019332069298452754094306800488811686267666782354790082850676230334621488125703035206544327529353830335996820287794303348159079100620405489398352988175490455255028187361423619950880161168821696248248282294120782962934058780059211536632384878990678531065905916721865164894044960964847396879297439002423622589178581665852660330116839595825990717044489151192483499688486424508247194606054020903552486128448684402010603715655968196937190431170799520116970208058844101589864494510707294231620518216458959095534628766318060945019223594064176204670368012012921951817239388046561689719032520176036400342126725925983280684494268783174091607965090832564595143895937962965761892695612977338326432002238362860872916322918946957032761504024521081801580911219744710201095778134503573716841559094045173060590390883471390982167165436739649367706569601778374449532212180388947237668803978034929911035707227656252223728976034729229464259387571396198201440266751566854071637281717885998871943806058335187093026064469969668079033634597487886318269924555967310918643199827444622339948778327690822470676282519852260453883630772104056261359034346122993625228035042092679567279937838964073818911583617303437143843114932523988302948355669063157830260741104778150496311539506081871880128121773964148109020779192328632480783564039884253832621995606937494202411896492661805816780109625172819187737342618993663716789516906532952381518366164249470197798124882411081885008268102947853914760562675300973223525724616798911657762552864612413504108638021255000038929921857836543751899686765045655693540216960008598895682402089671964691396776289926122027473492604790730987736750341966224945750155927298759061384880784690912098093747668559980693579759372343894316660071103620259005032)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1355845140690974540594698501302446861043304,264782501767757045802059371,1911606726310196729210108233336,418007175055419593600241466755108722753383164229069033732213458646,2476113429001218337484919391984,309517775202462680950523678,309517479982376745077557023,6277823170601760645209607330547088672778678560923004684110,170161387127454905169625099045520033615,51428270746472422307406827614360726221157991676093277070575558,4341982467162589128,2720497454436796363,930964861716930720564104907504117656496488217524848595,169496124072522344049376725302693578715,309520579431865049446631389,3723874771756449871246980302815,170161873885478352181023139169133578209,85080409565427763549958279939491350500,229719520333741153487636455,10883956145880585077770532444244071163362166761,745384845310268249427091464501962390389496292091774954,730417971882483135887537294394900225069902379661281276,3289490357931083317525293150856258041093153296985412846655359354292223]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 99724456728492625105566857112997514218184270026851953395871451151625521692859603223450017655165376761095881528733612508941847709894761510209549388205084504301899309171391413445395931652463677823283347705959859701969012184754553644835230544091672081169448576006329965354750491497070974511386221738676078388835834283253813751632380591785341771778286571366025286686674049905855968429238009561168642264068107101244323624258321045440625780425074084301925970632626704994172728277992896042708208533995034121831778932207345990631219369194899577657322349007622218050155059748744868376399519913128033082007195854842875576651520022777739230805429041696005880735981903281073954485260480187356330263722441516683246595215016308187291816216593304989467069211384813498875740331354858399015208280173443097971473463219978338083650914229145028787980230110333368188440562508421314838582359619745307266763434418443271300548780400835983452023508575709938472700067746160418541594486189739105751140644445244704099277315395721065640214910492061581708593215007975682592746943826196828813992222634249629968450077821944609104194657753157819704102790296168548420805842837041193835047176055059617768281156664605780608549990575466131658720233771553228557594849191978069124270396724384336359596057245265854252121350466167929949471640177664503186489779203640898719520154451947721236456106749450731831382508648882171838944280325446571589314927067515477511984259747661968983247824931307279695754058186861133789456388316073633564185716578516754521119899527895826932803531445972892659850735108436932013497699905966116188502483384521290184726295071017853213587636378915341107661638357553942357813492020761216298103557498106559408375282695927139164122475876412116227999056090724884759279945404811236269156547323237588813701453647961232961744741260149518619472485613578383607406719310488293252943278004566413152285003849753262110550071783756464632903322398114043888224906600680935692487147891932706837253621927119612150628237477476965935394662804723043434206531182349298712828244984517767159868236258140438062377634803803900141413858131342819581396314352007176130158494544151293302665666513775706596522700582596898511341286462350687106716045471345718053284485933105233989224809083061964817312803061138675081040809276833985942903445944069502143333177163438329258314845815726839762281074498419819168662566965590927290244413490341163859668630012453486198222144951894955464466039422988628384963634332814867343930458779549568962837828750152294631315900716250214917327266185665313110132675604580980766957334984517137678863951649169614682600102322242218871179799259792089328833411553858867922794058656796651836263577674850023671640635850568844866919860906369149038835537267327941718114285671282165702365142876761190472819948180396177411298592129257702544411340037183187495564768093340556596625405)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [730416875890097726509532532210201979686501590491875362,5983557086166996337971992579211150296715625033081652398116,3783299521305122776637540649064,139582015476439524382179868482713238517459620776043,150546087851787397230952756506437988884651192109184,2525669716936749020352598689921,1911606726310358863199840782466,4053664119340812425,2684468656880896139,340173498220811183307122719701563466030280260652121155325607306950560829032719,1328607927963582078973872144169952118458740,730409932775891590077890952803099850727616496307947894,730409932775891590077891111259424879256291683395848568,766336932381559875370113373901013745253020736550750588,3909388382436477310,3909566512446982528,3909388385120831875,3909460959330716037,93546988745327657062688540571171292621165600590214,89161948615450183573122089215783900001521659431303,766336932381559879362746635664370375709371082751232392,2535567196016494986795332618635,24795396734090349037966,3441027209422129552,4629977526081440147,766339125169250096029313154733218625820668144303098260,4629977527157016983,4305718348078336410,4305718350764525981,4017487970317322656,4017487970315487651,1822462948319612202672417622439,4629977519638989226,4629977526082488749,4629977527156230576,309513052259448694551628209,309513052259448690256660914,309513052187373504032688563,766339125169337208315244914979865249720170676965231028,748378000529663022233681492283123246378826223244429750,393664624675255,3441027207812303290,3441027209423047099,551988661930429,3440890868369672640,3440890868370196930,3440877673156921797,3441027207812041160,285334240503047353600985545,766336932649185157292568371507540932124358322332518858,766339125169337210309817273473376804871987352291920331,268409573888082164520536524,309517775202462693835426253,93546988816108383711272740361174015949476857792974,93546988816108383224237418345362566677563809089999,4629964325499455954,4629964329795471829,3909460959331109335,3909566512447375833,2900529283440003548,3909388385120897503,3441027206738299361,3441027204590291428,3440890865148447207,3080589700819732969,3188689286016158188,3981663689977645550,3441027209422653937,3188794843964328436,4305718350762691061,35272498801250775026166,287752387290181791840160247,287752387290181798282611192,229721881805248148834568697,4305687561752758780,309517332408529725697313277,288967807336567043341666815]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 2457871389962385682761308427499844080660658711827044707350558771407288481617008315878051619175074106791557243700811229252549091568566503705481329060743952314394258171930088562782984185604615092976234403322704799539114576003468234031223054895467677845028591926909139024572657227541774694852413724380161058836904038290396997385228628441643401479315953421792130889831512379407673844914030703242103889792064194985944357941454565732040008164850410968466207689187419981457267351817036342348330615625988587320423447287798768810388278005994555791741443414749816128728501885520831611654822934516212048063606336568142949751276784880003345953557536245939125006780476852876384744452077480948473473648983898244452871317261964920279692358441538480277301400351132862769367176600914418910356005846200705047294119860649573905026611770076521357081762934029292987741117297884633513642777814024938958654770110271302062867766704704849266948809535830112210029021687365616952823440676823558115956445203676644628270182360511597942042044894134060691681029324765187707513623809719173080225447858800358755493632690523929400652969733765071875884147973117493553516681608377981926328749123716382039707516046759921698006632011679034426089867903021520382156152191929765895876066100758487262893510644101950277831977397454303819540165656759524786910936526658916673416200376938754075341820838057444219902876128958620989604198429448062077861732658835447722864552764503471490443883827500401320820068136090647418385231023995445070434596189305350117164223112535983988186675096669406112380910746060012389392020185376204948084477826207880698198588592145010996879568418243684843498878326253691006597592760022410406589988836217169775554862943926586867730888901293119060825324932122279027477269987219782635600062299990705499041674845017439145015120427631782933212830016133107525085857099847319739794205539558386242110429638746537226236392255313770750160266808536448941001136264572001401272724691266402023830219930074341871865730624675227608123150446722920406589722750358244345349108350787518853524837473372371550975856054405046014248687722800444612807328693550882184837258324668072023461400556282824182268852724085442078882731593926844484763823756858951068992379725411518812951164903908652640963422399028506914678485227461875921584632383125748877636948302969168708184792949862390860515964198861512461613354312139784957668997601916056634724688217361077278942567691476631800985134764993939290918985672157566655499904291638994723410644450614755164609571425715381986858172923120970031345777743531922250346274590143193692035507063348423080734326318245284902458940132063669416102906396929900682517065249573266264262056828848754956631479460449537627494031863722868017223900649812791160741704807530966046090095401513754121329131736458061434502105847261567651225155011772529675393524157421638991367451434449489828555133239992292195915786847016105375740855760322027105949250857961211111150264486287064509534857177542152671427220611249788717989782020687178759801420666829158729120353091036452527091440910558625608960904806397)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [288967806904016967266978304,4305953672291437057,4305953663701502466,309517775202445088764480003,309520136601859309996362244,309520136673969689182358021,309517479982482315373726214,30845982844473566054920,223676071791196132978903563,730414683369994670165193067183519679786678171158333964,730416875890097726509532849122852036743851964667677197,3405128180814596622,3405110588628552207,2900654627765570065,2900637035579525651,2900458905568954902,3333052994590624279,2900529283439938074,2900637044170574364,2900654636356618782,3441156977833560607,3441156982128527904,3405128185109563937,3441165778221550114,3188794843964262948,3188920188289829414,3188867411731696168,3188920201175386666,3188867424617253420,29517979400753062627886,4269924866682538543,2792555040958532145,2792359320372529716,2792555033442273846,4197796888599218744,4197796888599611962,3909566506004597308,3909566512447048254,3765451322224036416,4197796886451735106,286549955228785302863792709,3711282790689393222,285334240503034159461452359,285334240503047360043436616,309521022117658833593453129,2535586532924921348221964864077,309520136673969680592423502,309520136673916904034290255,309519841453954130643536464,295012731618552189046377041,730409932775891586089233409787376951835845847405185619,89161502600546212960322538810732211109969655646804,227304030166014491901708885,3441165780369033814,3404862071350643289,3404862067592546908,3404994014356589151,3404994008987880034,3404862071351167589,3404848873453013608,3404994014357572203,3404994012746500718,3332927624226490992,3333000207026637426,3333035391398726260,4197832090420267637,3675377153470024310,262366420385347147490052729,3909460959330781819,3909460952888330877,4629964329794423423,4269685155697150593,4197618765568100996,4197618765568035463,4629973125887445642,4629946733313411725,4629977523935005328,4629977523933956755,4197618762883680918,10884054153185812530040496344315110362731924122,3440890867295931036,3440890867296455327,3441027209422916256,3440868874915891875,230923574501343532229315240,3440890868370459306,3440877673156397741,4630120480041355950,551988664093360,552013628590769,551988125059763,552017921395380,552013626428085,552013628656310,552017923623607,2900637035579460281,3981454775249947323,265991427100947726281362108,3981663682459224766,3981663689975417536,3945494137751358146,2792555040958466755,3981393199377566405,3981454772028721864,2684468656880896714,4233759698275683020,34535385691398438570703,34535385691401659796178,34535385691401659861717,2720497445846862551,2720497454437583577,3945494161643096794,3008628865952598749,3333000191993924319,3333035376366013152,3044800599483173602,22286315170952791149283,499205662722789,4197601170697636584,4197796886451800809,4269898481625090794,3981663689977645804,3981663682461059822,4017421996933466865,4017692487531318003,4017564948745898740,4017692487533153014,4017692476793899768,4017692487533480698,4017630919443565307,4629977527155182334,4629973121592478464,4629973128034929411,4629973128036502278,3711282790689917703,2756535038958848777,3765460118317058827,252695900209068110098516748,252695900209068110097992461,4197726519855041295,4197726519855106833,4197726519855434515,4197726517707557653,3044800612368337687,309512757039468324679863064,309513052259431098070616857,229723652944902799149255450,3711405951025924891,2720363305428273950,4269658764196858657,3404994014357113636,516831403264805,4269929250499742503,4269929250501970729,2612397857966017323,4269863276580850477,4269801711714323246,4269863276582685488,3333031001673386801,89161368747053088343098311752017109516563986139955,730409932775891590075538163521683551769213317229202231,30506952683683298844723240940555065,229717601331723192205462333,1881896164923706841170562730817,32911261507815740492611,2900529283439938372,2535603467923424584672305105733,6130712573396331314134427905294750556789383008581384555335,25476598186909184560250471853771593,49016980842906451197280932693716943833199952216408130430323532,3404994014356589390,19310735835213356224248912769665873,401550120613468830581968719654586994505767516320769862311208700757,25152079633250167951996918132886359,5983575042541086341794312895195743267852605380529241344856,766336931801691486258365021596675279930244367215643482,766336931801691482267516611878439996471201379128331101,93546988745323664429426784472227464329941058734946,3289473901077165361246214950574407215883550740065169192822020762389427,93546988745323667755761791899467916228027120241590,89161368747053088343098235579360098917875457084347,30993413601521029469472809687665597,2535530924108700968303055031231,4017692487533480897,4521897732362554306,93546988745323667755761791899467916228027120241605,10883956145877664390958796308264665281165413320,32026574447600938798026,6277832145319456622748123912994867063336253676225022544845,32026574447600938470351,93546988848775490448706931959732335330599772244945,18287651050789317766623762421277597601055034322,3289473901076895534276697971032227654453475502308699562604899699936211,942933098223402254382926973892771592694171205027580884,93546988745323667755761791899468420631185385737177,766336931801691482267516611878442357978701987121613789,2535530923517522382047029382113,6130712573396331325026124942313534203296913471293566634980,5983518169300103905898808635817278909727546140144910093286,29517817290944800508904,730409932775673786099056369411033095146281013856848877,411425156311144402007897255651378430436441325814681536744510966770,730409932775858899706661359964175227814472703695277049,1881896163742899047671037578237,2387020431798844584800004492287]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 22943639057369934341796990475439090001617369139174770560659090003334789118780903257423541127173184430600518694863749193980944656405009936574761673184739062488781487196751349966597533127808379148547907054940147362438941778727194710692117434028555015940109610457604936979085583154112879029338449899515916252117357207694749340383102589301075880776482113441605179165598957831080093201906145662033398785981719143773646222173613203845566722994974707625328188608984440544191310296234287349583603444047564273895380926908177137900949658579977656721308986159820785731079327991693268647366844817316149394053273373424029853679186414182413608505497912134740184601116143535340293811817146881093481660190755754355902696365679989634585353585579569381870355126167683150538169344786933057528915970009459948817570910798580130607052689712847655368016954102052453630138875362908344223497893354519975175115977184729073843639143445536353290850786908888886567479172135904494947754815670062092285452183929541771229252204327913701921239183707288461392150216742845174280190742075980702957467624141471568208766324500875694746371761728721665133042809227227322862245867429057555200723614863159374307785397431517333464318348971816872012958896960974767950165074781395300213114922351967305546634872986813210872769380395103600331159853327417313059939286220450502573924441145542841212633873896985801693899666305671645603364304122589126253199695219488022543702416742572773475789209270636248521479062164518923633417169628371296097517338485033960637698668135411440651606466706615610239749416421060446713368908445599250014232989114169067389970250091290821819786998011519621292172399656045136604042345885622670668713973244043559085342320663105923392933569326326201985869093995540845914778843880575270248355437803404594557203561249068753407205292432665321219164931880630481769041917173726330732977085191673925163456515311588268520097182927668460586595571126926953608558689774236535148376221680838969663237231243189170315805675481384201647713186740040323993329409193116203976473774941742001467383970961510977006921617445518633450149859116710118614659855645499675837612351751077870946396591228554296841191607018636881851548667874111627632811805784335132867418179015739001783183194164998035712531630289161652071962362288548658937200906963345410600103852604746088839943875655639550953703865539746922150820534048983232958976524309435173798113030203094879266909262924287489467303108163842477235734939635066163743799784866381877653707406131300308842838259141544670451135235561172657537066064290966139789439525154595330201311203722515445498161809320037825239484155986919929790855681685480752384993581177198558015534753547961907323182783104610704946355145388687513995531849225215848121049098571496672234233828588446867475108149516247104550511574967789512026735533611193851814389117594400264417208054919684328166349941716317564953725671302173232912627762318285303521461825923768163150169460362188783293336747182510173847819949465813123553304494765757699603111641339694049496593934349690149731870385637546866426555220100966272006916814081673603008184560670502883033147683834715138870285626601358590126148277741985421300681690813973323703445674059514923757337881657545926477811531860478131651472775084362942952661352899458850831309133027566465999045119033982690398501670274443292925862683497062265203454410238759260866393434176149582032752378327098357917329350763617904505774650341218428635379280723584613292782615537597356405945353782729877960267405575238083690067345033323389352053653907804102226763777765935942420)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1862084287411054504755952765953,2535523666421118062492677786629,19148892524370049631392208384969736,158191762783144862383932673297999088651,2720497454437583885,730409933043609399553667948063404610922944657343007764,5149751360532837272457886365412045453606514343406217925947366476499990,18288010449453365852547069923586250526382050328,3404862067592547353,34387469458657462340635,2535588959633159713592530455580,6277850113386362933159736400408116665707705387192352132134,229723061982438738307533863,1881896164923742905151954242603,5983569056230379937861799476917487419908407710615004400687,227300783124642770018192434,1862048015355956666083925445686,2476107378319372179825831070778,6277796211742201540322300211310819128395495582853535616059,170158952515266893959070879408716467263,51428148128865835430511455072326518495964419106844049316662337,930964861493596565605001497168629137781083881967733826,158852969029199059879975741917513632836,309520136673901510871501896,29517817290953391623242,139581792447172245314398615415157402949422311951439,150546087824524928441186374416051691823435850730576,1862084285049006488624959999060,2900529283439938646,340173498085994990706995254656369435949537422571862884851571465194417425370201,111949761626,9318303298397379927159000341239488576425060300785762323548,89161502600546212960312632863563881389578676587613,4100264154433472812660119129183,9318303298397379927159000341239488576867349812990563994722,93546988761663204516946685313108435828067110112364,2535565978825056846473212087510,89161502600542220408546973239987386419789731613911,10883956145877664390958805311410702347756522779,6277832145319456432176039514725905608536083648123404963106,766339125169233756492389710562975476861828940988042567,20771544752477517619692218925731161,10884054163820367267182715205218887481928076669,642521572183222312864880513917073539648898,2535596210824948373963807280516,309512757039433114537479563,309512757039222004277890444,2535588959632727137108580519309,730409932775668340250496691059871939543555431845481870,1328607927963582078974463466807622934351265,9244779436511348947555292360749444049354013621153892322733,267190907484909716280069550,1361285005291079876891857715532700247838130,3723878398533872699535383088564,6277850113386362933186985736927682441948217723307957308853,62073965498628176240013251877145768914768196905539747261074887,344689337990656489524677690503388906860702223801957003212426141526052070903249,3289473901076208970280771972010382573913319816445548527359264169840104,6155232502050185323507371996071610790671655183953404251632,49017446787413447275037439996367611186222495586238009749425649,1822441183670110169463532768754,49016980863865846445694461473533740562917614913263826841259519]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 10483014211052443314358937195278515155220159286226542957358805265030619090688708523945433906041236296018326911033043767074848812982870988263367966603389285199491119387440768055918744490017666257522760418300126670528292707903021483225043780960687528144990896370586590270813542058171087058298922524208721387363794522615611267383127154500486980815169210743526001100674054423419408403413003586773456658021701379684691662860537331571465118050706959819955350063360929965482422867970780348600641794423215795229954019763071946343101446295107515191860384447803385219619882802103124715797589749034590916780183236322466626844374535692621258986706526754698981876757587216662292754674904220989204855208215420496749801959045052163147136295846620045008875985634767727295571876761950729968278976863172163845790981761029100150513690830147253547343997924625795689419367107109771019592283642878774328787581121175766651402693719952133529872889258696496405045181336332529351886332884315931104492027938706208229084653700889152144533689187913644632423000258316610445183514070422070280191105609962808768833153817045403917155680304209907069609836184492539686924228569800145143250097984089648841139071721777343451134934907704576557989030143477613216247072792553693031528955631521461091712851086450973145530700170969199527931251300134655151166970792838147957227357112418315390038861811365627918410129156608142048208955124332538408237494374965245750719725643111951147627559610720685760276919779076927551391436096070104129497986211321199769037262837919808293592589503132791202592261988164786566555275946357193850591711322980459303544777125738571196002561460048151756883920883724399022138265340597969807947182132888451431159246794674708523337078003376092018145544741445541026878970965402977212414268011339846272545129203213406419962064222997287421291224078907622766631392922849030794122943400009083238673538953501162774243035159499977395701690983669224971744273028372993473764091295352458862896957026214424184268078490347476032794438880541449321016524688138810695277228076609288126571754653763592656358250633356693511198708459935023734700691253387069595929965588078999161055350534320107357134988824458469672340260169553029395776394663558057998361731457866731274620536565376552729794215807753917994455458721877718431591634829901392541844049344183122403113796844433837839786769261959335806116045774068835659552340453515194636927840135520753555563307239059613991219094962611122188708965069626869867530757771644793831437094022699759177329434472163076214379870897778127027963568126122623100147974082348917723944397469532527152754639695876197432729085234685045448302803567864980175958140813640181046089099109408697306885667795718761985893537255420890054885793409258656287020557245694634578441542342575294601127853126578313848917625344294071856123709650284131759600735833136899338450465282361916967469854496007895415367089244521355110544038640964998866294204508308280884400164593603470702893208490760611977109000336885061714260629617741272280019963320659765413466082033439601160018620148791817905316345191469113121974127613)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1328607927963859379963770335520166687690241,37045007532575222910467,2535530922336354256589333351941,4522095628886199814,921981010170883296182883828428248943376167321392270856,287752387290181766070128137,229721881805127176785481226,11196302697590336399129903854717823875275443736,154865366161579200798224777933210766956,3773421386808621145112662691542,6155232502050185323507371265300671738533651676313196318459,262367748839148635733118716,649570619803360764019097428997460480694083300722724610,2535486183817751905401205378820,34387469458659610218246,102820925191,374782205260624452956704604,51428000934459547441143830760415234734699572867051251634687848,281703477538549664532287338,6277832145319456622737490089028587736353311450118931500927,89161368747029826690734533109748902558860965728147,208709727993247201168622592194142785431,2535530922338083682830466830267,51428000976364453137514136707080124403871804328948222315614145,89161368747037802221146787637478793610546266394562,421298183655071653241308170708135348265736037783570796880684011462,89161368747029826690734534320593453773133576032222,89161368747029826690734533109748308070516013289468,49016980842906449636059975448515827588744758564844706848460799]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 62563390474630664981676094646380104299459179081918980666571430028465399525918070626153058098193036993207978379010720626042422778422933093767369889154833069720221147593748392355197490148585432669551548662877145150679882037805089365403037703931530600072260732934582655980347915863414879858368425190470847851669815850864569208279913588245475780615702147966460564260948154833146342682485526510677218482437662465101591726633758176670733838971430321950025387643381278281653445781131533752171424789013374733553461919769115646675125281264837292706615158303652529839865764375480095587272747041572178414366121380993030504894248768246301954635806121404140049293059404929462623787417051275275481490010059123194323564310355121757440158219674772891179583789152401065473631792812952158360317737043779915649150436894074178266782554250408526452003818767860294188347494708626263423146432005893268681404939819462802596010431824490642330514006959606353269315566678265433876066135324752106057576893335335980150536792506756882567970847637283993084883261912253153830040130826280074566050900901723096099196940657518914382630222796607527867480429237820322432538892427251039073503611727057300447623548723478853306315461168626601015030239494088184983353143364293247822686105414777630488857976544915658669365232002895909005344743298294859257829241886761407586085340974568303902673826777836104400763376536819459918098004284805714695520748163898825447027114036394584646011524382125825701535260385076132514350407827377320465357558326475980317072306467247157011803845466339726945656736737137455199185601230742936044223293433409716315991499692514866761506169428591370263336194587343917913419146065215989757673453040736313697355440764526480189904207887940944085471828856622879017503279387652987550292775019444047389538620807348646709090876029002330318898600398114328867410738012014483235256276667317162613271493815722276527456426681715734722339024260245459656546955309993174580420580366449516587468670429580786048963726292673813298441562966610008302842601068327265941512512794500391141895633959972309242249219174123219911730474108296198423280709143659468377022510512676194598920793602493583904057825585086755732713073764802143964615180680892711344993225103900695891874026711348072083131234575126416271340967197273799726086070034401732456791277600065875247296884121726920512339376441030919858756869570600028314907117735515690184651888135716378289019336410853373371836527880150925115948553430696187553842620510741672445307830214566348905471850583944487149373908151245161303488570558499727406616791914915841726576517012735800192085243596667587783568546146278817036989152171613360014482821911903531094587794189279876452285272470602751381343251660483795966157250343478053032189230539151706374136484992009389976266879372726978284738520109261587666846050103642004278406386199764744339448671782258655241763987450309211599383558781893281785778)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [29046718226213709979128291342667784,89161368747053088343098303287766133303629010849804,222458880821304818114908174,2535523668783165995058103537745,6277832145319456622735496084745893956987192619159165751449,302259497341679523966374042,158852968940057705940721918409940127904,158861893953037905714242434320496480418,262363025607921848188031187,2535523668782013073550811746517,766336931801724166658923728212083543389959555277279501,1881891320660634658920253509955,1328607927963582078974463538865216972280137,6277832145319456655425864961371215904948047851845783015778,2535586537648440792181858521443,32616077573839368638820,2179001770810873717127442747749,3109852876785516261938761748838,3050406367014830200567182578023,28272842538330612257907709622694915023536718713035369248254895125317964190,89161368747053752957096200582586671459175374934482,10883956145877664390952758762824411626909618655,4159633293247806316026236195296,766339125169337208315244508933111412882774913213944289,170157411250236439299209956680205750755,3289473902282908329877687096844442710259066648409465231726477858197998,1808407401749485661570473115644896310249898859813107089040536436925089600156619263]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 472640304606127793507421912147603090782252863947736962150116915201835636111431414306095233765915938990586680480668394787642733255371107933105600495509491840877809199206039750657781320234111974812387486417187668277184989623020687747714423502348523337389263239939579437214326548616577805707075059551967240875250774577823726083113313555578775537453746292746793741024057684425856735722279499530977933385159773086948578641208723361878356057965428588267125782136665435144057941901825378083695277218532756914813413308559618638933820646977775384745863928970417121404254674516501207081455275972688101745703043161304658438162156095135795516492474502896694898995686241248469728351763841047439015837498911252626692796161386624344072147612077183075681675904264740192996016684374356826169829094093640992256790318943406622881748227973210869141037117811245526499236787297819226768804664745831749185372669830610163272657861320689146341877342902427951838873188968169563407246444390832624036745317958365927841007047168073006782092425279411255343338510562985034634047670510893158484642991402467366741972076514278754088802307598852802109982043325028781683427271703149018117492746146188724880025626294802387989961270397270796902155471280782203599640203704418385644743179767457545420687307655194919402371644483236621445148683125715543693512866002817534132511241337848450244343739816147140369919545978051197952655990491635461232843174371299638009630796542838629826312151611673199094602753148391785569621634709070619228846146198769032305488980311347741324158750346604415987917038792121427706107137516179470669804807057101047162580240080692664682861478907991808456718317265862047676661152647220837147728843642666880219783688285374287520620092219097461496676970230113335268696728777485687578596309009553567238476220678094741311786153030672539609210890356167656192058940368227008958076274961014471808640555105840298765795971804409160370980067047844387439495148572930421011780517697242986800832122257059550071257927894155461253330442698574171678411238111226390562194066936556079698463130227727117405253119420642768629398209467357365368716000427491024008229258605687289948165406891161988141743148562120892009694931065104202657764584787865726502558911326630341058760250991292993219380985137550534479561127342246391192647255496429158375876980392591829407455532427355588236937769777603862655401362746796623026836849086560647585952590344260938774555082567404107706438070718017926924749972407089260577286902880806608442397075570409407231998327520405959361737560193143807983902980847303230602682044956082929019614859889846580978413883481074329269611682475998573611855518875922061869416332582151983031589608169485541282640320212656678933792819379332039279294461097119533142145166770581347971601385087551414353101672147243696305545676027443729532523906033342352878220370203347358875679817077374733673333453576341528)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1393951446197462656250381448513822449881607,34125685213256464676144057125720656388769790269215816838803278429426700861,766336931801691482268409057740677572758595428223439473,89161368747029826690684999785057507990053950739234,54446645672879160989837279247840394969135397294888,89161368747053752957096200581405215123138105201563,20771168360670493974001020767720355,730416875310191192533713134598860663818155736089646072,295012731618481803659203577,2535596213186167670583927395323,421298184121028130302330742593378426291182917853826852333412045823]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1211823066687717867535330679741798830829457859115597372647007286855468840436477453392137228479862043489280923920118840011813819940370183873491829675588653414865691071196471255090488473763880539161165022472359491859375810958928996882883701602211113429242080126477226381863758028344634527364652304256648430239021855651345609058498417738412795843466193457596989066743145292934128480828797854703946766684592890292359561104538321226866852505761258078743730837110880355376724646255678811750284435388249747604663390267844450768557483300224476299720748929763927034898737108581529169161968211641328011197384185013133095568215598728843683542835390478357736622005343800254461892174957893036082424434984382305888371160501479451495067412200161626140990534085505461221613512685337806427422722842908584755024337731068807253286282842148418863247318078732199347311904848859013822880968135795409184692135895171992570498550879656677660910781721534672826110566692967672251102084337677334869576685029747251978558100308992830637391855707451087306091682858074598959964275087912817085040225403231393280927684266075635792392919341126501582640839278869906937632242225447112860774128055260224163001656182393732135826605341446646966861334530041041820045444467547365873746104229483013230025398683895522460051145558343906204054962347450057724315715761064270952803773160063814791588026698581701542412675482271713391587564073077737152319482053792141056791883419729810604724805159176364686235028060612962474922259956284522982730952115292249802523484608825467636089074782530055560757786791044112665051784160016775005936574474225711627430591885682596677357207770224083812358174911642475623613900672391520254431437623012051228623191244995513421281465287566616477845578236569224916326929979607075012935673447601293133057555281119813738565909525868272488632781616191189785733147403843661457527985806111304988203890478359209160106692905034196071521670022975147167194613655840907746507274848312986151607887705575191442055643945398904727195408024796691343385897643624486742414993506479732677277552709749095516214782478977473629606754834645385039763547532386389911541529760510962471273548567049305836887148877351864080535112229449083284904824066108168759864040113239081713932172953118615510084465706581298236358931814976301318518526206666229548302804850839937146402528697521042263902868503492593738530739231625752682693453282239752354470109671384081766354587555315544662691790659365478045373424935842421770170713390409747792190399408063667588767531392208578776013383807164989347629390054327148310318790532634538517906438140639232661250837825926813322244158052137973300416625270685056110904531173602380852502277639450926644890154629311211912455054151314402565650036941087281874150854971698866845098042130152741190714548072878221619842709714143545960)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1328607927963582078973725434915087966950478,28272842531748594028500152199344702582168431796818104188591719435364881490,144231542195280531001880487384172188757,628631757877543599572353193194797337506000340280208870049995019355,89161368747029826690704806830408620701307345196126,30507051718885703715301507660010593,766336931801691486255200599240443530923239608515712098,89161547202032617388643785472140276597716897649766,730409932775668340249766999729060206898362366907274344,730409932775891586089233399881426537095363256428418154,41634785238561183112843680973366844964758739118204774513963765096719996023,28272842510356432181734473427461629238846601588596172940257519821134910593,2476057800112021802302894396562,49016980842891469154965459883286447729480109704241699210810535,730416875310191206492148801100669656588497262249661609,89161502600542223653732509829715575044311324972203,222464046450125795955004588,131787672507960654454936749,2198811227815303293541936944303,730409932775668340250172697453241921557427857994437809,281703477394408096768480435,42188542651712779939499389766268918636849836859041604019968864926194095293,5661990347208699323795390645321486325260733012793316921263541086737606,1676988607523698393455331857067281700607179,139581613736316991288566940601683959505286310286543,1822401280853038816360177489250,1862039549481018454117145007459,70711551779530660087649724633777404420854858098648590144394605,3289473901077067173777275218296791892940185590834490746258802732848563,730409932775858899706661389683200421639790243601077688,162180744815030281348252768825672357311,5983518169299836106396969941995786837139526362109259437537,16414742387655807838085023781487011831444690402,1560496887434980876907023987005102153962324787454739928504249653471010043088849590359235253759]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 216076897174781171179257885639433729945539732102365488857808201188217835971780035023634902581741121036381625237050816612891187354693602051050363835351404954842270551053262617470101063391829369693524787891437120317490128691280574419843830918759011025573548569334632793780193310057422400472700459817902196542160986454062049882473921985975405656758138312184960098652569644856712356837825752229132057796571410452678611351253750971413887931292195503118578748845046790610108535313533762302923818988420512312089251079614251030088771680786651144511656053719868857093120307707885313951436775673155397720932178113201552576373784284257620555721236612623968821721874081598373056062732590653646422102767031767484131529005942854339438211370407219883326202667845314795158780171394433006554849838678089552292640303280333141168366343406973954707286799509529760314522268705168675670706487771010145893307171023114792620866022093042965287856021795583865367368192488464309738450183678216564044677833304132700325443446618963115134466474651024436858420169471463567145643216815914877280596974748215786132667190141993006425761006970527839463756037438174599037596855965664695152782898219367721174488940446688900357204768304956515609168395475574501805364862851669834107123612969072542189103225451126484320167511750766291803266475888855068432870315242868509556230813983781547113125574075561647971686670610512274741506743928605714316078745287577082828017965437254246175983565634819246968378256503203493783038027291840097637132453369219368298949494266834784035523027981288047951340630846533436663339027030668663493069419374615409252429936792907107829434284308748742465911234412869618300137782904149502692220800487498945677256816493700817615633775823222855575058749493582390423477573202149214739994121279651966434529600805626494279350543439155635315047145985296579412723700514212965879745546942382972858580188878068408143976967703797677666815778631769661772574359709072738050862907130335668854133894368585253313384220566981449640037996482042185022583876515803546619155231246017870203320999998354109550579690325944750824667767084997575010610829529040009876620970263149655894113018308441487556814098150899567927939607161527925593035842799283654696436645433694521665982802435382248670452588120966814206637667368176932738628078097560316967731863061312746907052700544695908153074649691890721582431958332014528508428518188965452697419657249580100346861775506783014940188908986219415717059607547022353123085545686529323338925149452566887609925811742378131792088631554640628676747685966001171901289633171373981078534992558758874389416932089921052586916043721619592352682157911764492411284235081517574059781708105104677356983572443912165874507822043065857768314630052830456476049702981678401915807600772075986367227272897514528215574025824624177103569680588825544203721340172093861981532245723969682730235390850057624)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [6277850113386362933159736400546823978694475326582676149860,15543159560587213578701019541841094322078246184933706257806053399305575366256686421609,1897358344798243845056276799541149209238067161246790314673588731957487791028196975,6277850113386362933159736400546823978694565413972681315953,51428000934456987939841672456342250207063343251111666768565875,25475964284228668315065507451950708,49016980842906449636059970129981142742064495484495190140278395,89161368747029826690714720017407076176467799725791,9024387428847189767852870914490957914391963943150045648615,1709659700647402259153704159668426920417004,2832579700150223467455416325869,75109252228188723651690083224048457460,766336931801691484926865049310509318548179752816891638,766336932381559875370113373901013745289049533569718013,29856974723800044570458011854952191,103893620527,162183584956491952999722237573213345615,162183584956491952998641367065574659920,162183584956491952999812309565760755537,9342823227051234148892733812504610797121829635999308601188,4610552428596116022471086427307936047503250367267495735875660883384170,302253149427737035877078891,75532071598341841225515549084324545023445799171018878314502003,49017324148853309282634103491537642213913084378971891112499065,3289487066921968561361976415513364792930290658016759057922326684129154,9342823227051234148892733812504570901831804506096127596432,421298183655071651049055714711780970643290092546999090006385907608,1328607927963582078973282803129311485122457,1328607927963582078974168354931240600491930,10883956145877664390920114962168032998179362715,8631745296089461718614458357750313808149354485856470980508,9220223583781963040224065563525067986981774778194629384093,9367343155705088370626467364948944656243479035445605455774,138853539502581654893741009449549160506769414182817,1328607927963582078972692219088576627759010,10883956145877664390934623252216702705584723875,10883956145877664390939460136753338875948980132,921981010170883296182883739233700791563156297802995621,1328607927963582078973576996260374719125414,9220223583781963040224065563525067989342958019629451990951,10883956145877664390920114962023917810103506856,10883956145877664390920114962276119389236254633,9024064154551129266354196494933483263065484584452556216234,9024064154551129266354196494933483263065772839019305916331,7356709006089042188460314523290126364613305552018248456108,9024064154551129266354196494933483259523709722300322305965,9024064154551129266354196494913671383191865179385237493678,8631745296089461718614458357750308971265484406622360852399,8631745296089461718614458357750313806968762865139059677104,9367343155705088370626467364948944658605202713233759033265,8631745296089461718614458357730501930636918322223974864818,162183584956491952999596136783646971827,1328607927963582078972691930858200476047284,10883956145877664390934624137660418243643201461,10883956145877664390934624138326975179897329590,10883956145877664390939460136861425267005872055,7699988007243001292732585393186744308193280999364332771256,16949894958811237169646117251104140427499820987,138853539502581654893741009449548872276393262471102,9367343155705088370626467364948919267768249460105201735615,921981010170883296182883590680896077317523312324007872,1143474506311656295242488692005532336322330972086228930,76737275131536083932172020653661754627573357591113498473945027,138853539502581654893741009449106312548210818570181,138853539513476677110119852957472082512370270623691,628631757877543612360581831714672560100227453396148396330094319564,138853539502581654893741009449548602060415620241358,9318303304974539040678557908687272887156122327298857654227,766336931801691486258040156417375751902773138688989140,112546510030625402366074675199426366157611852519381,9220223583781963040224065563525045017243628147650633553878,5082371244941550672954550900069194941987081444204293947399450829674455,3451274720502494162809383963313187162377214512284434399657379601733592,401547107065071676486483753166423240203352079215112847299217086450,5149751360532837272457886365406597612341221794441123404613664493164531,5149866564131603792683807994238434289151756255774042550389283226540030,139218914911914380623291923396498531270731473246207]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 10678352206232142611415506399841845209215229139094889752687621374934673365292208931378987641379106659172614460855255687515618659465384883038667571209067772473128983340298560951748127166507880657267555746070097896495707010057403703295555002996835821747957727504002212781930858233447512911967353688005625811162263401083068095665978524636680464641034126127227069806637137691656030473504141716320790787919451845001831372511307629401434377441217629851587593267947234791794701482529326747681407743762493015047446233270410374047792999878893459186389084130688180150097214570579261278993742203796191725227214892252090557112551919201320811793285784735048577996256960038246610054554310576149924855845625757369498462911604041372163212209087666225002678107784934167476915873305829195033054766224256758848217034462533525906434450315165047037176703000398084174770955336119454000961704826729470345506834305191919772747265979287545045541005611302349109966810401935130431478847627882418304667293119597110095633607628348775568359385653698504135296573139257339322838122710733604134750831763749029564943827367485269658533492312589872013066680561159977043527542322026511050623696224820480940654748737525222863235112172424745961714311445538283592731691032119928473028254189029669384929529172877850499756368148723782197645463419511547468882203430708107250921079846668241657995649443528466944987719782514433908490592441997755337244737994187813875034333720969598226590246342883351193674919467689756126020507745225642039148295056407476713488931534281485166299543857834191338372027301842645646629542361065270012993462048352019883228107580927339018255627188749180663386184154171240615941457664897617018517210448684259510297024194027656278303167788587047916871385508753739197939347773325464421267741177649926131222146630953970211319044485491486152217122146961222623498345870986805312546695072676700890281595188724845581114624338030596843526976615776418411708368453134097451529593736964702469578944560699500813785520241069816974778270198496439839208793065211722555505196114972523024934745463316329819770481876781369255725264819744262409882331626760787977967732858901504381256528182416674531445018482900316063984780111939981003910004130732966749956527460320221654522157409197000388619959436210965434743355701185060891575790132725692722149879717080272253053817134431120791771430380739486934181265107151612815006227424184638991388658748708381169718038538619980142834548254080673760961425672474109136545089249281674472514697776409039748490919731961384932349874668026746394356614762425230120538354410829517924620150215312341655981253414519329506245052853479212382788385750441987863476104812031594984067611456263158491050426511210935732048482384059807472171757068365722171143139933069638872672778002569707546165076161593768223676765866192560845754700004117587367633435690301935095674795084524866152528834276299918228773833470047927581908180433018605451112302510180121206293094707352348655622109089913839755417931710933471472118392797285681442908549400261698417503502572788544532786571604189864842149702725)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [16994496449208298415929182193746985067198961664,766336931801691459005864079674667291095474827405711361,6277832146415984405731960799928191444322915583101240236034,421298183655071651049055714707793286655940181517190008855629551622,10883956145877664390944296282663583169129633800,89161368747057078866652748171574761828570777933833,89161368747057078866811204496603290503757865834506,89161368747057077406319256708654491304368685340683,28042365964653166319628,1125515574192134160183601753359991879867180102055778318,1125515574192134160183601753359989518251575510819559439,1143474506311656295242488692005529975139089537263622160,112546510030625402366074612334103100526381000185873,112546510030625402366074612333660324594627969177619,1125515574192134160183601753353947102762791210092222485,1125515574192134160183601753359991879434816945642166294,112546510030625402366074612334103100526378852440088,1143474506311656295242488692005532336862767325417199641,939939942290405431241770103472644725673122547387684893,939939942290405431241770103472644725673122551145846814,1143474506311656295242488691999486674206589698477807648,1143474506311656295242488691999480918660289321692452899,302253149427737036414408740,91720111698660035781672179639815208305634218760230,186196270744732635642615847,1125515574192134160183601753334601928465715708474316840,1125515574192134160183601753341857549418739738992334890,766336931801691459005864218381980277955501607734892587,8729825010704878605549393460013002241525471004695475410988,8729825010704878605549393460013002241525398922907618269229,939939942290405459155721096302273905321479326336440367,939939942290405431241770103472644725673111556029569072,9367343155705088370626467364909324525929940124027300239410,939939942290405431241770103472644725673115954881386547,374782205314667648484759604,372364058473490014717532214,222464046450125795955005495,222460946856641077342787645,9220223585243866423085463485226858702128653646133721978943,5983560076764319980790295836369341083481814157697292851264,939939942290405431241770727396842377144003762389407810,9220223588897620516412720780637024705756960656638721546308,7577388366531759794923492660784394402140968704889320265797,3545741970973353268924210731078,49016980842891469154932784799233343152796849290953694183839816,89161547202032617388643785465056528699635394304073,5983518169299122498885501425046926352847450062296038922314,18904463642770898426850956665149515,49016980842891469154834775499028062456986945760112344774367309,61873098222140423883408853350221924358377220313686128806582352,51428000934456988653449183924777475142959147353432265046513745,3451274723113842044494647485271570139424857389818819956283186212657234,4165733058258845785662116348354572313081774417329253890293094935320659,1328607927963859404142583370937196956506197,139584290321247109760307502540357291932933946234970,93546988761663204516946685313108435828067110115419,875220383127644,884016476149853,892812569172062,58736342854866250913887,59326638665224956565600,3951620676003615913322891597922,3991254102435333423181805803620,3832797777406804747994717902950,57998473091917868849256,58293620997097221675113,4090301396164705704361229637739,4129915477421837873158001612909,4169529558678970041954773588079,730409932775858899706661122211980607260751466014333041,302259496602893468249774194,5983518169298275043330744290061208375541584873523208149108,89161368747057078866642842224406828449142974339189,5983518169298275043326755307880749600861703165310399305846,63078301755334666590065310298943477572586062809482150080829561,4233113173849715414678037462888994424669927226536609131688684325591164,34346541096353762717341979178538885061982875493216323646967298531299055743,231611126074004375617221289006487940580816086407684380957616265709941414582401,93546988745323668648534440092092445937883713263748,76536407876003710147729275391956315189391535832243688619006098,138853539502581654893741009446744841076399844251856,49016980842891469154965457224586978101841383071750547645028593,510168285867796013491923855458093553103078074288774397054411495695,264782796933626019550484765,10883956145877664390956383326673955667997252007,138853539502581654893741009447334758560198447487401,1137488195605148940151178782518826894932644009272564139,10883956145877664390956383326673955668265687551]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 781654106028248647228530144304067548306537450793411778638623084753677208929096917692855701058744715726759987751488221965656640982158062728407197710363981833868336318997733891466897688785338534733202072913393888005695288916142421100219381271119211351071683618511410478162296767738422719717963956493954185901806522572805234083873436385264224079517886368756282524813229318924518337859684070859037802875131679981132624047096135979862438833428972061811106275708774980515604208790591249787841884671510404739810072291217589018656212216031923841106788415277435959166573238806197918280721718348730019701450272041450296471964899986045491933787262816441101854850018105660684601442256622734108312899830154691071966406275187433484261091415089238843914962544293747064988834654256174645307663708079826164944616054483407551410562329615349283027847780132459034183246114615014340707294898871322306546379065142393491438304943873276642217303578855971155942149116707735919826030170023501954763913909811659178256721540253527341709986938678515646313510028660078574716588129617577895861496574609600259135885562586722834791956010081731152848332319990426355735657934983759873778288549325446904843213474386816032812949696293845064209780192921258034793395912207117665936398524191587174797096927453493596755738065151122864305909786747022297730920026806651527428445279436428795377550127510076713686430236141742379113265112131261691488174489950229797077948108700666241333771726902021266313025236418972504714753021091899117117906233382462144628465109555062156049165843169399917321725287112539444017102479546782684430691038465710675263059869816836716856502628303932137853930274887127048353389763163704371029227740255884284711487039635935185596314809747690761361090979047103685849246051354816520650319286420251039033660299285958660401507844826252576311601932586220284650459262393234904904626989241489144331261529137991841260430851993825998926635382537395836729648010801411689369045782874785245603647303993897081052085281058912881298336340307324770960912557739159186989509905998973686122760843433257851064106009581267516943245312953627752492309972245109349548487401858500290355490346703198896419765967077906322439903136043330122085127851904795887532076399274233001339810075010565710747044695958858414935975614199043048138948376908461166642315210813999032938528623919159414559335760660678471691698799004102271456355063675988926990838724409142416241416993238697513372519563211781806089748569114661452831749673294765119539275342647799403280253137204214562984779688180949031786384428200184905462423281752594005276073007739917846159233863513576912518713487329734932365369955254828660528163897377856862562562017208729882484594889871529194306239351843029542166572800337642240714393750913946314519503519195568460000529196743363693960441558891656715418293227136617933381025662513937807936980873662798897078732255543637376824859983012143973961844102776664383724653042277816909022368814281284976191669949421151021173866420476851147157515148317660776415921526827693806543739919325661372736377223457041047526313270334925696984370316863091940878331533151336099813122096285519247930374321739310216220859657444022203801292)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [223676071737152937450461730,162183584956491952999235848813457333206,41966851006977791113825430816898423291890241113293311523862406087563959257,730409932775858899706661359923064665569164484716420059,730409932775858899706661359942407478682998551511718876,730409932775891592734886600975525345254092117120015327,1393954771863937306192054685680561054309347,42076335203936354503962091028475745350994936390618885743641271945227295729,730409932775668340250253500217451666466653768239537140,152372429647892506887125094152174778438586790206453,766336931801691459005864218381980278045578000207862782,730409932775668340250334996345362055382060247957789695]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 78794203677510880438978510148531146339379460022261684609302508527177554424982841357048163690451607478912802930968860586076835357030986960231337165914821966758075634526453285383480624348932122669859543689750124260861406485888936222908689324256432061494385913284199342144702174125396613290510521714485470807039358161518789366331047935097720012614161617981127221026275186897421779027926936103412626586814561962297300106114288854347669561916684316852278077739540284690537635541118924749927786630996172118254047606035169655822246983616317060122962280007018742533286071347008418947758076332492753521840971554152615080734626233308096173193066712769365604343827243413662368456792660800771208013109217467888770192673179905945277135494190199588787855676315244530639968718950342074289402278386389244510447060193958246882480529464176153932179854544947214033412312418960209086728168909189730165643998763507805479570278547809363238046207223019927043908624431422232423544829642402788338307880861059851810422501827714558007307346964607145250709477589622894791394635453709368409374969262443386470234034019428467581184118511686669551187104673325684039122696430843537209919472213267450387627533993196750969225468645461675511737960057103094629962749752878778712019947029118128201447780364078569768727533386197721812637289121110118450443455268246135415642396572223517368702566032476757115544890753794287166039709616440483852125485428655135310088119760156533610647684209209259286507984783592728561636322309683925242445322964809786734393506647717587184131220936004320766498636373133272200503563886236690638502029843329349196954382802663570723377101354469327729819172075384128879548217475876340079886696255269917366403716269877807616759243569751744358719931012771175462678735283102556951456738311723824866475448877039000612545362451350750227552236381843424364105110778678519575374807114599775495164166149035194861587369540352020473229717325665269917532345882769288170432751259564958478516769359666313701450308874984198864114068348315324808217903128600550851799350810485919228399916287354888312751993189572298468397363440251166034459733417843424770908082594378379663964854196660831630059456589115822862373157469927465309674451426006083150834607405608654754238461760217080195044647630758104621610874015734797992190789750303022954887857288557186606380986411861116312051488540112430099885177608363955488209102663965653175191787775163050664041053591896266993077398105421814272139689249744339273003407742820444085058919566372778562923150729716575301932781341375264049712655233572291154549709699311429076770421925313410497550817433793027668020407860969875674461325202181649293661649322804545028913618841403118606442985175955453823542716036167998810986098417223326183478861525249110857988082780431155686598019323012041100872098118448254006344803684600455542427476523622554410229567517842066999636157139639217251997)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [626986253320222393530198224009576906065424733532754492556571466763,9367343155705088370626467364909312436671798020931081624588,49016980842891469154965457222071870150291232465052022170606607,89161368747053088343098235579950412758025835011090,5983518169299836106396969941708515838368138374533673278483,939939942290405431241770103472644725673115952197032987,939939942290405431241770103472644725673080765945601053,11419310149575643036592015612727946745981328415,10421700087820819905177008577590744731850783796385452809248,89161368747069706613732437343643019079336229493795,75532365912317862407225629575933294388107731619973051292998699,46383024924333664860531840166161378312525862068109099546685863473391230136,421298184071937386065149132124956520823853023269534127304584617154,89161368747029826690457160788651822783120762887383,401547107065071676486483785845493840846472047273220923213092904240,766336931801691482269707131955311279665728048010779955,730409932775668340249929179778936126604623998308212036,10883956145877664390949131985365569938408758629,13738587650222827437264967325940319888474004857,5983569060980661808731699021081733596121687543923509976453,628631757877543614554395350777252508101694370492825052947667639687,730409932775668340250334996344152981988506223246204369,401547107064966915317477025579829408609626927266105277648384974335]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 67053500031737129937331911832133205642012440092849125084932693720952645528567739415576798816732524243089657602147029522113006501601482114700876258915617956577062284277559611284836766037279388658948022553372488984430047960338965376858750562406813305468766440919338405631301752454110860669392935276225289333140679680630177358457915833994226533510712710257507916769249446085299713696890312063225616600976095072558579303916565481734408828282153774601548913509610405853642525347493001287355607692762011184092908535324907308898266833088325296032207104541363873827338029287631310124619345809615684450097622395432082157304132323521398287069523714612395374210953151002032581809907235436440356644556863043353009630921575113328266957317451777952109191572189189088693382639800889523063997710526781298362447353493375244175452605637699175725634543373020948175304784320177910208733957500265315057172324487594168622837550177531853200138286049224154258905846067719962196236648155689657248013451070263837232249911787143945195636886500071590387593441610949173176914051501452425455136194223765339174192477703863897550220409147512887124546526256686585824349361567277918040938204198945416809794552672567521852927996974814138897381284628547341960613833553566731984038928534294688915459587646324256679302965765670371200374507162189422443903428420033281492683558275138846459563954516506172913769476853658385922169546454395423758965696756406645682735099246835697001304302710414457036802494385805086462572541538885937019583191160151170169832246123540181894564134346688056167801774349082983601747567687545047117263459763763151776658841937643676691192084802255910903857829168675417937916386577620790450645095579393846940828513629345843131495060938054863417460110525950107546384021347685175413020852146966578209155069173495354268281761781056491780948758869066183676427272695873837869720572743385390014749951092989239095904271515977390505494468063066044818115639271401302323698082872712292504518972711965389137626437650427375880658926519865581141510863108271700520149030855454520070077161121448668675124511400023623406822020376727316376971266113148481934878848386819345289414085582381877920121363177544349666931408893407921641438944075865947187866870841420416876359281860890952814744278026659536753058306943094824595388058070402860641288039358297380663411108646502269382046991111335783943938683815172859118255249386383352761796301557006423170815567719122681116542591589262464862695744307632103341489855119649674762090109388609571354713508739658713680627566119075558774576781199522511738515460182658613626508656036409472708118452218550284663634604305619660598377618234791766641140283567539625781711782472786478963965518562010240983498989710559490508790115133898846014171840009672235022401180322577512487805664234480094514757432016129408913071481184724913425409612993824711071163474353091101832771882595760924207974)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5983518169298275043330742666983119230089745500687521701539,1328607927963582078973282713057318937714439,34236814113415044649171683114292945066757176229073904362848311433801654024,84572667447564683126358085293451667469979782209705516756524814,10883956145877664390956386869097360362002341866,2831217926877833827400640495657740171576090975079836266436404023908143403279212543]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1718574055059336107965966245016947279607151612470146089843363006080097214679394513900509865430590401290605763266294489863886708756556851455032894816994892936302505025949850755427139229629226609071770799482244005225777055837236668099659711461327149345735842320183150729618149409523907387137679530903064484030548585562572961350361949664478491122128041992482599937822775119695260557242386634478957720274646474123632587122682245580183792213618008513241245129305684449997865190427497477781069518246370018902180424762584244117747162670265066075596650904644085582904956790533248866738107595829878722318263253426665374014613380244656941992938852654785994047939621522365676411876649045907923728777396427952424861186737403955129411163509727846937346402351181665714828125500171630642167615660581343034465480576935864829883285360335629188907361907502213047060075321347964644374316495346462570439937222230351178102749274970104535849058727746055110185074462018351294872661270040840223329772775077223636355667564602084610607971962779161015319761747626903331064628254670137348645235268129206463646125442134769182516322146067813044045644755489084510002957934520126993764220154380738854483979406027693606253290477152111747447025092036532681912926956019152555000014432467686756291708932075811998060402497812989047260636905383733567095004748394090079157340994412118202938533482362362859688177561310956302983666315597311875566362510074257829897023239662354853948632930633689211536454234023610877399671351719227549059738769303713843699464553488905222569953926677551465103963096446723488352763265584092188242389908153740868020451399628471815055846594836050900241304495028475191562058366142568286025610242338131593848792192103604430995748702001117502338220018320115494133585566639231907350677203558370822677127342650543368517946253010196849417081535251966868821098962023458875689471570662979380677047683457534129148378292309916538961043898868999644760345889136474678566496011784592877455227049045125298751054608938416998831009651180806852092399519826457893786728435309764764222601675877758477527184514186221136523429128056513344502680388365887120980350850404382075211402498360603491060447583398094333442868051755441507343362713725391231435739412264626257353441896014335717696237095163205650774020016170636037509777006622068085676480222120929305297859448835244118913545747275803715003319851514328004532673331671654340726053946127045652087655712047863501983087662815639061284956689577468228194194447772685802764748273854126814528223574659622114387417865266326173316650063514222418830989386064677284591980196195098608915069855880613326284579455007160124043584222974981454715856499248861185492857597492710874916378201238535654496201829992725241594137487472215112781647006950412658686735730790055058687254567284324181674949474985164829381104173038270277)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [11419310149575643036592015612727946745981329494,162183584956491952999668194377684902014,89161368747029826690714717606639004679315357852136,1328607927963582078974019718111546678600175,10883956145877664390955169530805821393641300469,730409932775858899706661359962959217616447247481725431,10883956145877664390939458217625404873118736895]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 93188839528354512317647886584554964632649557023820883772801993971580733797214678572284033883877033840803272151061399645818503445384492946756059013081462747884655622258222649348165015764683343531403833222370923475114450238383071070392552345823923704683168145299979862388704569674480003384639254898758764700838677337403211210474928182705789692050401387567958136228860474483392909787849760091870657884346840579470540348948345901469894478639629477475326835659155398989147346565900174240797229296928618674128447601660525908213093072117636278578112029399563401008210249167402125331621180378061442354168664181667112499486668767693035571780158744860108243270588959834676698610631081029608200715515669224558579558715946705277750426338038936706871654382992212050055441527385547536375796018049335530318651687866815311139737121440587369559888795401929614294516876401435583666808153120498754526692816521076227477060646124905546531976174373837672841466083813029561368258647698546506131647837960599840894574109228940439102102608329549186462456170092492118576849219335880124112613466938456303607125543237481282290814504117255181572251437769247171601440705939320947105534405195344587832100771845587443875987629676749490434957025255687387583278072988835952867213724612305519216898962342018272047028241328289511822175102521491006874213566408009086653561033753966112841987152143011257190046484012522302679132137681591955051315513868311831433380739591825361559175447060775631118330187034912907530691255204448105288425662603948513349858754148577510724092692946507661472503541169212379424671695153942998813216176906207141506965497881559902367240854442817072119960554162473593663272732820090038078797372790303335581148117801458755066017621538503768352814256818974964500829686799369964781743450210673330251458604449641865629671210996408300015689671543779799724879871604319636338756330487483525496882486717344850687012372575126259141901370323139421134587124942042488640027941463803063605669959775415245153996142144688775108725963773350069110289662222480380968386741797905900549855169656883180834129956237459596377030307456906303683075464840476335298011630852930442999500519498622026716322864605137506466013740711541731369317057824962711655457518156408965633138688390332549783572550066430842152057508077327562428289784850148225177899574688581415189249476547898301986857397708212797675364898766721387361854257473676972159392231491005798108434835454263444892001278143433680911649762169689097002500390961626640193930384866538439247580076214737741027080268575763319095212605179307523483658017537817955255745410011974267040828746444429847484626411946196608674687417532116756335441178508040439042440790344986265838594796928545627501541840988343887875540646763327001687652241689067053369406439136631381526183563544969057703613646492416092419601649771574733521919888754230955183708252687140018119706047843253129539395586640468)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [19797800898009271606279461604844336]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 305 s41 25088 (Replay.Compact.unpack 305 25088 16753567513367956391819226645275355633668108448753453010125302562738029064193660294881385993860602417062962543409469443330035470308699039929534099130321494275658326500660538694186175482648671521939619049296047951118025907023111559205023442618178859893646642314122516039379636123872536859460497722958240378727724031215091589111346847714399503672024028247916638055922941818513122713982855465556768955696388433987143544784918976691426206981301296169539782735586769587769444590042624421068779009076147837104188193498349384132727620607923802364964004298975732881501309636711975214610077540275932069442826649883433103224085613879654266319806798601713021220217893502380708076531622393307767062382530618739145277469152092536781440410986372911455948865844289678354598868888974113212088484526565052742127671516764535937642223184973680014083241744465740970366227927789082195330486650565432369494555258331002250320551058521681220665429855813271619607520657742805638997828042230555746718990314522900006227453934432346613052323178065689043892152363246524489239530876054523517508718701224089271075555724304100193238445763841116265666934049704789895589049081345739100039373534738017471376837125324203958371536615085708520491111464725799527589433344601164125028137123398796386027197557018048617328946760444884695337301000256873561911471821994532640840708118186200662516355820543285926094201156130401041097696656160581020012807730928335552890964348786078540558670716854880431644437738040339285320314974910707558768060902821365873343895201356261103442436089233708487773432404183157455543590650342094455909727864200768111266367743194514662009325038533182479254420478256205763271859584299582407079545520837601001971618490445656)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553880597987179111459638277916713101776331814831149333854851990290432 := by
  have h := step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))) 25392
  rw [show get s42 25392 = 28269553880597987179111459638277916713101776331814831149333854851990290432 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112446.last (assign z) (Cert112446.linkRoots (h.model cut))
  have bit0 : assign z 105 = false := by
    have eq : assign z 105 = true ↔ Seen z 40 1 := cell (x:=40) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 109 = true := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 73 = true := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553880597987179111459638277916713101776331814831149333854851990290432 : Nat).testBit i → i=28 ∨ i=53 ∨ i=64 ∨ i=147 ∨ i=149 ∨ i=210 ∨ i=219 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553880597987179111459638277916713101776331814831149333854851990290432 : Nat) < 2^k := lt_of_lt_of_le (show (28269553880597987179111459638277916713101776331814831149333854851990290432 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553880597987179111459638277916713101776331814831149333854851990290432 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=64 ∨ i.val=147 ∨ i.val=149 ∨ i.val=210 ∨ i.val=219 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
