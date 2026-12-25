import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
def a0 : List Nat := [43759800321,6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53960544266,53961068555,178125447532557,107760998453262,178129742630927,354081671974928,459634788241425,459639083274258,459643378241555,50583172648980,59379265671189,182524567982102,59379802542103,182525104853016,182526178594841,340889143185434,393665701318683,54981756096540,72574479077405,195719781388318,72574479011871,125351037145120,195719781322785,125353184759842,195721928937507,195728371388452,406860377853989,477229122031654,406862525403175,477231269580840,477237712031785,85771840229418,94567933251627,94568470122540,217713772433453,217714846175278,367281180872751,376077273894960,376077810765873,499224186818610,90170423676979,125355332702260,230908448968757,107763146592310,125355332636727,230908448903224,125357480251449,230910596517946,230912744001595,406864673345596,512417789612093,406864673280062,406866820894783,512419937161280,512422084644929,178140481818690,178140481753155,230917039886404,230919187501125,230921334984774,442057099481159,459649822462024,459649822396489,477242008440906,512426380529739,477244156055628,512428528144461,512430675628110,24430153807,24430219344,28725579857,58794086482,63089512531,204530908565588,239718501879893,459650896138326,486040249208919,521224621297752,459650894303321,486039175204954,521223547293787,521227842523228,521223545458781,178142092431454,208928955142239,244113327231072,178142090596449,208928418009186,244117085327459,525622667874404,459651431239781,490437758652518,525622130741351,490437756817512,208932176760937,204533591281770,208931639627883,208931637792876,200133397287021,270504288948334,490441517404271,486042931925104,552014705430641,490440978436210,244120844341363,239722260697204,239722258862197,244120307208310,244120305373303,521231599505528,525629646016633,516831405510778,31947657339,33021399164,31410196605,31409672318,31408623743,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,33019236486,26577834119,26576785544,22281818249,3664450022650534889795930886282,67385397387,66311000204,66309427341,67384742030,67383169167,302267762492004626020765840,274910391472273,266113224183954,266113223659667,266113222611092,274909317206165,274909316681878,274909315633303,257312835670168,257312834621593,257308539654298,279308438048923,266113761120412,266113760596125,266113759547550,279307900653727,279307900129440,279307899080865,261711419117730,261711418069155,261707123101860,560817778692261,547623101763750,547623101239463,547623100190888,560817241297065,560817240772778,560817239724203,543220759761068,543220758712493,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268134585,556420267086010,560818315169979,560818314645692,560818313597117,552017925607614,552013630640319,398071264022720,402469310533825,26418385896230088249539,27008753821368175268039,4089534573802983628,5122896731179576151309774553199792574221665836044577506745354661990610,411265403556051,3070307716844950973030197301465,2476177510334592010144664064219,2525657627678480807669109723358,3723878398533872721526152499424,2287973139692965937119448633570,2535602259293131206188419682531,3477194576313061604,113022570725,35568925878272918294761,75975725291,1851213178413910845215441182785897046577397,3070233960267881539989504987384,103893209337,71143887098,124232813446966944188149453422171183266167672803588,301051014280030654671982855,567357127332107,38960820608334628917517,3603249178610241807,39551188449896945848593,3675315566593610003,39846372388271364215061,39846372423455736303895,3711313577287061785,3711348761659150619,333675922930111125498958108,336089347386791491111817501,336094069753274360757031198,336094070185619924984598815,31584104822205959606560,340930363327552033328271649,340930363831955191593767202,353021097515452191936155939,26566410312165589324068,33650104151658133000485,355432160788891122726408486,355439244338615427194229031,355439244482730615270084904,33945143970446965805353,33945288085635041661226,360275537912893099765469483,34535439789602838221100,34535655962384952004909,120960507810094,129756600832303,116561923903792,116561923379505,129757137703218,120959970414899,120959969890612,129756063437109,129756062912822,47815474015675051315512,47815762246051203027258,3819501138447864124,4107731514599575870,48110657954049469681984,3855534333513404738,4143764709665116484,48701314078768254816583,191337842970952,186939257491785,200134472864074,191337304002891,408630210234900743977505100,226526510551373,222127925072206,226525971583311,427975384820241810414702928,508035851194705,516831944216914,34536448719079703908691,4305826106662457685,35273327472379380404567,3070233959382329738058779529561,113023684954,3644649027093734715112788857181,114095001950,88860627295,128159419940173982030434657,80270692834,128152926073697919178445284,128152926073697920520622565,113271640446199185986434165831369732838181170942442,3477194561012240876,409780254968644895463554256826748896581831927600988400624939700735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 172305045785033656413969846071490245994985188726473063080032511780216625698841599127451019227997338678894936657122413512411402891955418231726961575404966554216126688752968107242855597436880905848813888794698995304269008009434045094130509428117529963828669434608152824521424854781154111359477473247409646719466255718546443800995354206908437348029325951526934973737713418731405068629393076421002250445979303258903312115561395101544929895966000075845597030932797008928561187659698043961451510430467337618727516921207566261675475079236557119451511173479463704834883836156643027739262271936774125299156922979478080860874427076704032230412849909174220596953870630542871944786825956479091012745448107398410965214703348345221819540265697251057328180298237966241889711705854298566475402801952408417481399549787051440654593290562646158871736422958304107161617496063571363646677835861675686135372510180139034788303499227003896957374978833716140278321064913035756217843882423206919996029798141525763142444935339708405299936024638909744616120676924635972202862474801392876643310271099413407557192084781005119791163837063959075351442445096631020713010453802422828312846722497795007566970383640179893752712568541084667183441951158247157912881775181303583105287173139501892154571566471793741633964591579254483759587613153138072325959759939744741653549432831820874462616153562962872658633354118438088838600241085670249175598679261614819936204789387322798528053372885736356618885503880768557488985816833838508524232487936525788617817121941619108497687192160441088260325496878906914227374400868085735008744277611259897909265720986383726187423453705216084800665316604788767700099691520593799575387683327077493974238423412718037434313797634605992079492621383023854667611065745458450769189747822966286899177183197942622721219700924797377673517203752670456509941112347332209691893085481693433519477413994585780828029558450060622057718964229209260169314101790502760711388847454220130425043416383271906473344179783932612450506347346308135288404976977901160984840794133703163503741478972989576022599760424698174474722320992289226971281703042859459636804585736144743857741008550531196391291213091203863857188707658698710596849923417299777033608529137875764017085753912193050776809329432377100628829790727382757874817814020449377507370062599188921061375198738717603788496297252600746553347525616386982911566959452036687337719337713328145084240959836218345282048580010326675352678855832461519698920631831088030229118049340309746120824377497522317493656599219428684424308508385924655627448622613582508286685936069633393001268206670942176053412120740540659203791361013122754789475176401137647646447864027182292396888851649515798085319546652352383564294111957181471760577694645647280766555461494344439887688774394244042140173476456240415032262743716252081017468407534526635112611282363725287374033499563186909604797484256575268051713345984956339482456171751296298342473091336707951271545848259735428105504893172669774521320698282620514064857564561424911155819433245071475960293548551129465713602510600010656993859107541398955747931598128551356703157257926458223541676329690896891115562712841745161999330044041941610059819129144473340761466050781698967601718983853214340558345119259220050309347276338550381282409312145864213083093706872547067920557909343737836303821423697086288578954910380315566893528283533731135628906516585113793522927252387907299568526034606361093153002754712292380526672889230251534014936131508630234577426932963304257937487880310088775734907567128961542325282489548399772111936609032246404417388276920129152850691712563820129230407338638160070447727119977737823213877397783140730277805078260491905371572256438495817924478151979166143245619930411470219013413873525991406557312116504510908366869496098676276136598079000509704534283852495461317387086546237561983616134190966787982597239212284883786648038408194)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [104429883911,398962198239209832510427657,111413269002,102821106187,3119762450584397507533415059980,664306290536714091588688754921885205434900,110876398101,206039913664162661956565979142877581868,1687928825927061061317168802061840272658992,113021522514,5263591170488516853157416240474555842886439511,36749967911727208600153,165508926912646263209834705202967351900,170161711705452658319556149254280450662,19311171596153290128352630305919599,102823268988,3793203041324257920268678075005,691536856232048342935885582100866900300416,2535573241088459279214689882753,35569376273417611514553,87048562582899218348249787,3070233959825051595829419381445,4341894499788001990,4159632083584116938448679408382,3763624253738522702411986768673,16949960307648979379853058511509920851248943906,30992779772593399954107639445525283,1143478892065578854292566093606099232541310861010998058,4341991270772511532,11107116066966718215353375786582167101312471898,115170055003,3793190947490656690368984847197,1355849129268398219647628898221184860951493,27747505066844585657975383476114374,11107116066966718215353375786437917772818027502,58441194949686898070511,25151356648453666738968737533629424,13827817872218254745971792957922182123966305276,477541785984147793152152575]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2193423309278453746186999625974918652880269112659529978000129129985272168417203943631643347537653572788399874445911627819694731968815925755159523866802557158318112883602816571067953266792866476297625521004515321244729257775515292671326771373519125591051250351700945874501374151044381447321373341742132804191043344459901069876819852456752278218383743879834531147911835750916473620084331108835200348296213054957030371070299143468527466721184339345715790014292366667110498340399136806090772298279080033483922697007135740498248012822192714594706181942153085951658668438797225856237044154801049710609890293451105787421141122614863575743156353156619322528687587124767152104809318589704431623130832435350292666627338847933127436508246644417694508102534355487607728943284542442506882423585050934712937143848429847286991521163932532524608021119993533256201586202192624803004217839871793452980126804251360338835382522318386182086617563326011187668164336873347228960233487785243221530528653206820712443716442247858517078519411915936931126378073672114231888800363129916887341745817432826957121426726151081273968610105287733228690021712902963080011033370790248487667601512269059669413892768469173140672487432962302316215315248678960582483461785228648607494799034066478391992444329467271568419472354301338988799400143265698516869393576693585033241343252291631935389367460861235708010276185466502126537057889096094183799361418682045571270535071555161808310101100192046656939372266636506969836597095407429173815808442280886199794445202715224162743370577311249654873067852604350597405049993737945735362208204360484449023476235677770187517259682307069443913239288585973281204036110224474233607153505314268950353629449176521264827136222465277493891291762470959407693752848325578299682538757027098409076187086779464372155555492832876474447151634635405824991062020149719347315070726262535984293757134051632095695604492847912699462363945498934606358204655314928175347787412502372874027995834585250367252181060011154909230693681881301119158149772026895721953190615447488828605725600659328827809375883534952545638486079084975690688549547056953463919058851247408377357727100071130908847423227720822394542983049470627312179381481710221074422506229660419823755159461002972762666147568534301940922296436927343066908433262841551385880985499614485637233709081837481113445446630336937560639176022096254004672373834439533899282832912284439589294506124855165046499021524008650292095897434355776607994942086110088004834158181188033607535260125677353403025563891625228649642160841462653986734886914871341342425714262937444391775306706309562506412647460483507699672517587391570422465816266834812010892843590473604451267481626730612700408043256458575732800025859841031373569876331516074826011326534167441030204125117133566138640230099361604105603274253561083755885129374205)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [46408119009614821452725243974273801693513428997254,90989494820591355620343219125317318942943217587459,309518217906306064357266693,83493557511,3080135061992547499192058254600,17083715757569639344301061724964161516350280990,110874170655,33207904797208590685560,6106201633343903488376428972572839571393540031027631494578,111947912627,295009779743183624014009780,107115025845,88861414838,29045579300823467150449069700650433,29045668442177702254745893687465411,19797890047835876091973598767093190,30830530399284500837764649860339143,273836627023861848109543811804695270862,6106201633343323652663724500935241953179940711803078448624,322081425112847676808723952364763071864762271263566556034768773015104517641727]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6621292282408675040031665461940559163842612561089665908120000528384949649576673517398187541755318318598862616953328241831128177115141065155054552384976947796692120445879524813688339712761325984705363273234759893394964085179624190900665615818037986511920779085373215231976615873439007312848795458834430688716732970473417549660582218692836614652369049028894882287880070716531787666535400727426409956507342432874082194898756112405412920625170497575627003286860924997238764053608762648795696133619022542085139825420783280644394529756693014723250142380099327406484220960459102435111339892608410448497903846031453438379963095331963393635562577609305600924599841926829033591039747939308127193019279458788329371946820095052032924628908380418124682130624192055582132684097024679797402740805549104386750120420853714196720961801263868215378949857333241408768247392578568054979807056062233065238458209233682662920080627640069256542591028835816283125765649204712357048875119804332188546477121945776790654360753663837393654583861083075040014224023026928030512617285016499338753984296142934184533919382784678452292278697629611570985999044634295442994866056806641925881732785483682593383021592692027864358489498982839736440487287716222139524731597077393267399096477964754532247146210267332772353883192772881657485344800955665605826849355111028083740032416261823742248495023500195637615821427734845240050427249966582839706519112788383655225265081064862044102957561554531936109215458138580200846945271869071803616594208009534091554345438436017558811820869054635601294501632769002338233999092675969682233787012866577940372827454791797052082316788007319815108034257439474965954694293476228070546351170661443316638441499982833745001063087988996755330948370044415017111872642192032340351695185559160217308547078592107866088422516099214702074428154988299181638466635285092802450666223838778111657087218268483579877508869830896989562365195469239684376723622641469967071785427394774126110133077103603337162777402412293373974732213036413912337488767343933202666943200346035992137540008310833970724506731359106697930924436993965413010398519585665377908963659296115211000323987353795087580756944994678388775270694683937266579104700020503423443423394558621957395355788569746462445814328758663812173650636547850819907904556159012644134866662199941179354245757473486594409078402088686692926689810193093000651808720492801666351280012396763696099124747719870235438076712772478666704043089194989664191607984721668778930925526075365216008747075937976382030782720476027249486360073510137824952639328244579441662727419545887181511743554565740775301568455933871036136921501904586370415235442183405531754065733327669628263913419553120518354709365269023513495863105852184571405388883641553879148195547782051922989)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [149815024779071211435846041416216009612302814352991,102822549171,642530209001119204771914347996292357756596,11107116066965906829837546890551272484417443510,4630248025539221175,102823139001,3793203040733890052310565656250,111950075586,102286005955,295012731618618159744030404,30506011840789780536677430304970440,2535573241236033231813224666825,111413073610,102286268107,2535609513438236562946138281676,5709682307680071622100935627690770145496962767,4449958882895697619,295011698492843859677157077,696982703330828670541331043375582245820121,543220755535578,3724022260706406862396331923168,3783443383625320935505759409893,81092076481532481588218929402447566566,123317222723173012348671722,1010230405321830141081739138796,4449694986146387696,3070233965875637697401241179889,85080734143412216745472401551610255118,206039913584936920983415799535447381775,3329954960500169113270877737660270739157246690047641022087464932480809,36452946262794277951274,206050378981439962524507080602678171439,110873253680,96378525490,3080137487223749159026731194163,691532202473600847616202951691865775642423,110874040120,113021458234,295010370147111160102131515,2535573241236033231813220374333,110875088702,85080896392781895029846871741784102726,696978715322273234860389243648972665886535,5122896731782472166031304343177898868110907047187038440296359658952522,3525793483219698923553518917451,28883389355890008686047255474607948,2535592586410600569467410290516,3477185776999667541,3783443398825456104031044736854,112486946647,103895570264,93181390088923672619565805196524728480099152074616,20040258774735867804634979870611326,2535609513438290639127016085375,4594201648680081280,84567365506,30830530399284500837764638853994371,696982703330828670541331331641151360604039,3369033409338677128,25475914766627096899847914417198985,3477198975970776970,3477194561820661646,85080409585238428742427960376222750609,3070237594866759871129879517074,3545602941995052142389607208851,60064508428173338613653,38223563444901229500310,25151406184192814905302504451315608,3070233965875691740596769232794,36601673306234560223132,19311131982071885530319834742986655,93547479530516701859788999249923973735639375419298,20445867343062730850008433035745192,2505885650621626557118026487721,4558067285122488257,30505942512520507714423794463152067,51227207313542749801576200835966890948354846216868698455414748,137392573279162758239227948180654843438708637308910,20528215235384368305688152761931762,1344880330191684417801121313325089421236218,18554916987880809282425836801972385876824102911]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 43422894680592485375236261399179530702109217064085131766033291578899579393612583779337784211034296537124936604214995546054862959019571888670315178082683624736764635610044544090054523876056914657618441937523901886475827275922898478035671462697527107526219180862796999374052052938688616642800286092151466407147798022049602457126643818994165933631271529557442574123813529471483317910376502681485531565978991737351242119872351617160097050045213344833652024840420732423400276415243676369339813206876926556299555006595229495960569050834607356199143939147568154739210466281134002925383901209759995470905906231694523046755855234360471006080353151628406786063356617955645496672839327474337949986360649025921582654980910665136074852779153333969062499742974362463762891913319667595451934775184008627545661911177365776867763884633867803612103740973922917591464112322289783371695778203356542259029880942371930499259654797008147871882346515204322221765587805760766115444581800574937129898855238405847172179244376011020198541949565022227356573816497372673930526759515383298959967296999461166256634030603689707461326257144145080832098996506156333336161709588377021413902800093263156123217656276241798942202624983607476793432129674747682818959744269435053087865207126584727656698759050774168595566454131753141371595956404373809111502181247604177244489254561068368388779099115130394468030961010963140593623419748888544302796687519541910847716253807406575444655542127105318125643243944027502056165987455364637801473090581361025397874058904610536726818695480566626848461222387101921687824186029193538379250997938650740125425748715813830142228038459678803746423848891446715289034473053744747131433892019203295488003455242965465013724511595357940770116585156478167439964888213899508220845779300079881317631631990360660684536910150407537389310444823474892627202032391479560597666827754738797630123971193323292937558036263514411304156375782699343899550104827939321035315930924831837164558918090027593159974609707766443175823282770074581003249407223356826162716375572868841530849522390865906714603196177794247939853379903010785975944853815482194517376684855578740356214388333294749609435213049572953757929233505078880341324099733952236000374324120725127511403640919263600494369766461098877746955432123886120241583317081188487939470711447223127293110436744612529971956798814670664564902711053192490225819903403416896840772490275148108733390518991952086455218234017133152909465538930491135997710117843216112227476014119480760623055261618736805652960765346215555484583111210308425489728965183916835290595186573988473432566187060799994247709596562133548454323695461485915521046453021572258840704662861369858223915974166764097260299123018868537618962880430492449700542443896641079109262364272811686353473180858750385148256840448013087406878189946412354544807696093868617036574863914660600285560592686657297529610848665273181671711912338816438486867943097144626276305004030516390147353140284353427290979070419067223994216795563548649631397373822240)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [696982703330828670541331331641142769620994,18555559510109817453162122857941545811464329238,2436553755751270367225032513560,11419206705730752361392077793995639194311727133,696982703330828670541331277584759812528176,3545662180540912968527198099505,268409573888073368427501623,57850538824968112937016,30506011840789780536587258002905145,454574852247070194982983741,268409573888082166668007486,4035695889584265280,2476177510334591968354629720130,253892933046530587658666920029402667075,2505885649293406934004113479748,939964052963605136430976316860694142766222832213170250,30992789678531565876414271964289100,1372180688714140568184555177949721728784509,754365042254696018383667387512194136657517742276581504,10973224405721326509803093583754330665767049351,5983518169300237737616515358483059434149858525744317995146,304684728561435145441515659,7700185565362701071477117840137249236778696047355537823891,17039816676437517644201890550110716361097058539,104432245069,164844069486232948137899918196735088977,110337497444,102821304677,3793203032468739777818263034214,85080896363065286210804340662056950123,2991065041759606170366187477368,36601799413621734381946,115708041595,3179184781248341435964895009149,5983518169300103933145324174744210219840222635575282112979,3070233959825105641224507431380,5983518169300059309852264831308128467470157406819081656823,628659076486435871479828757995757526783934651013560099893673859583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 15132288973896784163629644919572857645435602209522327251229440276186644834103246407823017984882084100450732589485710172383491248825078646347436515263799167168176856633259171853472743422561879965960200822083120071210529031454779420824671336121302262831486255005189495137777307525867899516910152625084228875679363077347179179177712430883115257572280967049616881734567756938758165366699172365168016359070715755611687524030335326872323122053304843978045810948392510149411554843365430234581096248729559330440118510857170767017515467332243743354857406418663230886274065067329856272431486733463590222354860835356417529361039466452824893614192585432813242322366448004126055571582151151340441495102678538106559919852890533208931422776923187800026094016231291764835756260858294124580048421284303098609853723794801264069144737660407557528463543714891243552408394255794107475086206727805981941287416081896031368443190166885005092119148569433712637837918985167648814412807109791229731349843138896509749352825634599693611653761244504836241068743805928548344748665606101216518173372150539025233833381116728727107719697927627628477479779550106186074997552461660767374832969196916316453563594571967942705862491119907665288314349642116243709955263524196960465810900502000675834822860070723506108064648034877597100050368384202721836095659286916908832881819768104865515784864320801920661904712578402235467305067087639718223745905421886537259684432065151444840883645461888581962510543035604429796213338251333196118200670180159677208024458988795877444741176530804934006096716425393085438687913073409115119485985938614167855326876306835047272046118095791182590720921998207701369383493999580562967069191991186070282902998743717725587431761475189974189036011676070765625573308074292119606005479903179925819272665295744924802899978893040131080443257889725163123951854411627128167520659390642582622331481375031668781535435337134562621573950324197373101088639217918082944649485187681939284026628981102267197124814507344300657867652772468663997662517003481195181317812873835041534736953661986245333892032519254792590999044992656817510613616487057201959180024618097195863124137840046952844674055608535624991710005327366056026999361116773900302376812502579871166979835762215267335884406640752836066746110325100330899969833221177122076796859936663187806617884447880766650231645051375639284187408917279889285158041744980269210640317804310875370781094888202855928535513545818774511335764588601582859889604700930509272199485061101003901083349291044256627798924494731286245221415499448460413386908838082325342839512037545928563349868402944595947711460872878614760243576026704120887778999849458694920235455931555693138872538541024038560514338979056359372280106279445545413376363735195521863188336948284230286499917526193947165016759637422227673152174829955452088597455974957910715971814645355330339746839452934594495662)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25151356629110853625134670737807902,1227285049659640996040828244455499740268032523545549356,730409932775886146222200296790543025814215002787027642,2436495720376259463441191377595,297423793991242605182687932,297423793991163412155931326,297422907880871151198378689,2069045076716252875659735492531993064151750,2436545287220325404174139759303,848832104045256,855429173811913,2505888063160026887237903817431,2535607095586705483859917183734,866424290089732,5983518169300059108404437377462466546411297144994152717124,6057152777934115981920930876841221705553635263611219123013,10304672454430535894237585413512007,2436545287220325404173333535560,63079919992796474721823203810170675734704615344048158765652830,2232337407897719323949993558984027379047325,718444254030882932948745075926472785101810319791692705,404843138081859592456033477155652108155949377421101505721119153113,89890825980938898125986464429967058186644485839847,3410838096532637793619295077426941026425197252875829439275152784104424,692840382841395469611860587602166818425856101183886295131823447039]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2050177829432128377494918577975341305393009741776737978368506508807144256073346846537229232311555265795544604480090205298530271670429646045288350077906966107115395796131925245085201712491013670976718549930895250759813420841607482244505766852006150283041462983038093394421432388688223977719310637418201230721523658325057701657732337380871410722289984669131723470538370101605539430150893679615525459559631447102907135338006950611475886224465159274001054417729808112683954723263102012461600313970111525892338439733072104393397607773226602829734379167448212987242139657814600581863500882466785245346976335619874810474399520149159045998638261714906182814379481925729299182864395355283536260772783221013177837084613819525161736110831512341076503700873493230788506314414177712973377474203510228316213442505592228250162152337717096920251874993213056987684346769464893949144954686025279441101613838829910694098780345616558731868035338782063540005708179634197377814455801441550216675929606962708547742047177452099217293989182323657500726886913569856523720853487086842504143526094925887672057605878154533072736198062446657386124763555306909028713867890479950958989606711996924842874605816322665469108633391822390652802249251811071591329899791564795339427318074339549097901267315708479881381781257798490912049362875716519284339420866624627442405894002821997662846336156680435097264030935335305955731118182069195859957142722308403566507803672632939053465112739988768009674153789345362999032475509141785590312602988892104333053497969868178723146119275850269888156338778530680583694854669618161250837307757694039350276717668437676064918101819904884842655751411230055405968814011989005097511481458696379957013791560297383812774733406713289346132624431440161239609976110103861010953285853085767939985660286094133802941694216439502203851228562891004386279516983218220693510967175633974572682895635337536553467819823551492163004057082842471058963273331804737483368844256440674002848172571346604110522867019319398523610216878563475925350601787803060962982349475051648384460885457192547223580790858640711929940521057214422264704567070778345835901872429797174318020020955359727135587685844677730364806805734974033931838594275694955562085675926809141475896748767527620798544876269461384849614980429777988894809980130612759822006444559316983929068006972038765787655995555357810419690864736235776148572564663753327474605015163376405054210424767834250842590909234742669784067545810352343082909242467828081536628795634071853019876079882736246413382944936218258602679321987555443473374741236248709627641513399442779881769949564882778249835967177082818812634255613097155180656993845628419720962846904447047509894389445435423734264489410847986758954273491582632949036130932003443599464422075178370749684236121688496701479557460693231092528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3733767409819642805337719970876,3179184781248305400570537843774,3109852876785516261938224766053,4558137662456601792,245917078204851665446804386282645036314,3763642387625762865457791900987,25962752079892577412450068075027782,1227240468551460741290388404027428446436516398133157198,730409932775886121631401047053523748215115407235620249,252568653958692590162164246796788211106,253892933046530587659531738717314325934,49419328379133251032023738776868212497738309638540034749373897,2505862680588332021390114823627,79197150668,11017597257604918234730285728123522866067447266,14996783911125145962394991248998458671416426530930098763973664664667322986748836224504,3459030610937028089,684607841364485189476475443458298442050284507419979314516451925503]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3072496887495090432114087045113383044828111757800340602782299341766536630940385394481528767508058145692920656109775045114143950912999922047139708482741383435726724033090682740406535647548420909008296215281769836661817829858280059191261392039698837603898319843210297508894041199346121541443915499656208794827459034527094091584035805082023204344533118433952396162463028412343611219118266752338130716447954634444400850388173277171259622145087316908455454091596942485772898221173688628721697744567143798309422081075074404694482967457591506841680666412084129958442722625954721045118875741247681990373584406398963193588367664003938432984218280835109835014713426006808184350282156633635008637022530169535892807721536719751720197074474364913866673907399126013635376368956650504377220808163145730230671627947201250606156933325904836862339594412224848341249720715289610534971725267568182949425104331775412990362895751895190047563496990984333723955123041020513051177479173491532329344314119905121380376999366303007994178011886876788643297645933520123814441435411110920043713482473817371224642402127222785797088975201880213551251682908177755172902307693751545496396349582115674904415178831291388092376703005312587505754747488018359396273021262062320966373618877934784855030428419883876854679198389819587036627934544420587373003717705437881191154866981363777105871776259246769656187245195700223164925360589760907627433988805882655673188070003395390281042884378353291273662288351965648797680431929489539361750673442072461297177881763944091265639963171951294361419771127336759341149737996952495189067058166893899950783941065683694766353575228347833413699758840152511368742477098098125146809554633707660245691163887936621920004283781622761104229254234886791258121058465921074456733594382805447562353046821191218351756614423599436578419979244958614624675655483997616222250020923882773565441705122384227196470663047208290957549933546779333020852378602890260523145877596225623979014570869972826130258460039531715740747689409625915223045942692116849823515844935797920492813651902849806487260520344335504548463803844198088818656487232324873940732780756637211800255922300186936966891377497431113489217317650562746408015991898313024411804075680035694984267430485569278185049240181888624996597669324051161693699128147513385623838229928179271150756287693545298523704937063959040983506306758355003349846727303446953604009294082779535391842251359820643093453008567522944500055259710144094995206771320682779383418205956040210871428915338527877153591222018052825365656912480665877187358619528666212575926441812733436445350409702708740269932316374238198436143778294808912961442220958234338194217537977606218677035784299519297803479544108420227293500229912078873581015879124357536972181471322301216140619736472037438338744476527696719292886117128925)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [313124479180596406437617293,4053725705950600846,309517775130387494726540951,3441152579250167468,30830530399284500837764638585560749,13827670832345931437733634192648360555548188343,89161368747056411331958135626650848164191237185235,308313424643772492255567574,2525695102902987069333284626140,19960178992908758046963369266323194,295010370147111160102133499,137392305621217718678003742506512669858378324647679,4268572015819476077871829360384,3179184781248341435960600043265,19960248367123705682864207402868486,297422907880734811756535568,3410838096533103699208327868908981423667081326295468995730400617570095,111412486025,25475914766627096899854511486967717,75532341398379903987441628529558633796921059410672290769936315,25476548727336052450512877645111229,208709485287821148207919912448893034431,4594091676042731456,4594091682484395969,6204278354803387253228414459910782282425972873707196915698,51227207313550423086678161112422048658395877241929353290194939,319173093982479522598756349,4558058453864423423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 47377494321822116855790268329921279267359467573038039309089644281658887689628309042225089609766996895231799019452965888254406754804853282549471452228925912938941165142863068101881105525962950760680069420883563506088108073674139067023608774742372705447256154520458696808180755742670976472896403491138023886245823234613486590980210052931297454236271192630065630513348364396716398719607821818366126849537081725864243404470843219140157881143831296900407825226983088904060563550441048974408003280114079768300026987647892063031788536936674610620060731668925167334439476513559039538529295313135843219964272085430250682018705946184109690607760390213911333773987446869203484312477439043500135423314270787987919793991313218279976919748479380084757734260096299382407291117324352204004527366757475289535058265801910199780451535448123529675917687811763335038180231114770323521604426618821404069221669615423079960640167914583921660556239379919006753944159721935460224883177802324577590831618904997226147590534449990124697193188622642140156863485034013575629561637216037728209975114882152972015334886613031052095622025220636060506056456683437902334075741356295348476526967334978572535088087727999911371009265471494770991996393682208584136164624913735211730075450101171637454996667594531239932508795781174738876079497847238666798883607244235400688091198900538709149625006001299711822798047542579325096859935266823093537187627213204273881266854256366377488688604770841198655530118844794500836053470424626942909898054215331390810650769247947435968297461281735936141612810387747797264502216446535018865053578885234706738671658712008957671249145964976878438644931844207322971856586221914686155543266681709281634010654438112139030638406858468258776789310890639638482316702238246869573892875372817835879451064701857013974601862141143395663810089265178201276831454867526640954285804264415568047382911809319675390118152078508011286856164457354926866762472646584204104709661064106987511816726010561351783452642799798957893748225943326713885983008026259802652405089067791846160083070842569459518580447481404869266428549232176048855397719168332010329999953245227816637255540394827846252087771007055609937004671388691976533310126833213326118652668195237385303158436116662716893087368792512765199811057094243731072784918612069888326242315864236279360335328273616253515399722266252868089848112756277422661960989439170543898784697352019558472451317173139298793826288486385725552571624680408631009763900614005910026412652146502444095010408972138664615180777697545870249464731032882058757701725750359369647630591601558726535878409967821779556299497115244612110735057969341015460238109153301262603709497727930138348315790113227790455369449314462393954699876931911393444746984531913420152447894876953733176185315338290341161646200078393955557993057903525324345056370308575516777377509151697595462261300630468512129512423711834236)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6204281347958740506917590941057318475266285173784984821767,80427705902265829152585056978344517642,757357465741930418061062032092527770686694556911411224,37635375470912281026586,3296967019207794715,163513786309909755584467315408288718879,29856974723800044570508589390012449,1125519594793703848458850729883499245504003105424679141,30507269711186178832010646824689896,374784861645812063100150072,25963385923333662371094558515044665,4594091650541494587,730409932775886142899130307322208714456624206212637140,3477194576313065951,3316474987166593784394076520095089563245350116369902654171613101957631]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 53828288262174997823567702032314585577699771055642488896168781748933107878480696655880538103069676130493397876653261568866592716915514174924867694798992343515926923851884245110792668586739917113964936285189105573553426154721598107396974281527562366868413732760642616636525957422744060091754872508810799535752898252803988901780902685905493379129478852064614494999053756484004937390335971468780065249322116807972105255605682388449606915088945178699782737051864138765638847338807819073943111907262568198259718539601697061373093386450884357263103312371560221503090454360873801233222276095064809858162712743423098093558994340576016158141882151040067193162585168848890862709994697347201604851077066562783155832534082866507342025527539476364016572416041587773564800489250510303654236296743809300482945087030695509459597329831609093862154446416368445581301049094841340628769480272772606215255304706210746658217548411796285476941240335610907262237477190499225330553911319820119956825642198128914502425160444501129714453299813776659916372752747082635609015906981720413560865213403349455713140899450186873614754614719251869373036437315074403514464641934532067442117825971469719797598155975311915138190439427384218800935668936629968859139713808728951202807637014050772342873149055892747927889726633244728201678188219162972499354620128293056429117520668164960691857808659276031307840333758016191756948328479403315076561629719105317318708254581128339886196425547691824331213434583785309835918266962426094948550353749095445548250172522597480439183512286990120674682143409277062337183757366916686920195768782894477990038157114285170098582314432808932453620110502146084676971857390320903849082055492944014661057025841371087643632451422000405644316080297420703376793748846082707421109081266126345016628376242871556456527518758683681186999255617179057296913848719228158173971190449238070908058139596534861449107101091995781480666370421998257035497159424476620662116062836295000931609485297835214866057961485541889616273810973779872667159388511968470999101243848154247147948212217831382527566492191156685302459993726181996233466045781501053836497124336360740587984878347476561290515853721224500938763672781786268041278259320947662400112111843081600946758024525722302122458320527847044116902648968400483891559763849017909316893189115184441781970735324730992695312956468539604188718200527313587267613658663815204639010163779229964885710956986067640035621427231967691183091262320540445913982835770251270704561374238334583653023369182727816782006894075912904142324324127410004471618218888887894152392618564644707245944085878128712401708413459890426906308581652724031476240222720568908893228212849608594409043476234732568954823702747384381469191231643412800727791157554144019662217780003081982)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [57112416776864827712017,2416730996874286876257057120798,89161368747056411331958129582021750091045363655340,101210301101,3350816675993723567,3855347388884230839,88860828344,1119225955967157794397414499002,4100197654363700845708936618766,6032632858780914438091852425886985482172436603738797253578,19797810808792142836257160755454923,419654286697832780207708359318097165393221363492790786773004755941,11285429435188627800030310287525773326177674216,842244646939420621145673119304328771678691894290895817213366057156866326715721445926620517690168382235647]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 647759010749697648880722736852460852898711017479482409781970319162114092389226588300180802620010224036530559004726889728103028251954122124825774397664151799983434210698440295590964308082950985003781853163371185818848064513932981723189670649728037248624565861978936494748994434525093221259955429174776664840458146314642410702353245276408020399484671954672702516175798520572662100919182293982251079684550760531945364469827099069816132977006091819017121430023774058740436757443824654709215155811117841562147606461507501662916768509401808477421958824858162207036814827755636155197795780851791452824883186516101725105139403932232564027195382244057159438143627853239458689610217834700588466714642831594313744817800854678145876949982881557081009416338891930603388488687065685846615299080749151241631009144886672220413389760457127509078581993643622309806991746677563255786301683421607279305499651326678905038956974514441429264508021859141351275249809342060337379685863394092850571640194723111113718659298378221867351294716277752172842218929981622943413884043297320532364639950445710241394173952733110614531487924686532462026291991511325564914496599420567690700923284344742459519711503958391253396116368277276842408508674345038079131010738933039863843997687390188275162203914998182014346488825824638547446182826248671930762676362699633058881950487348952214655634631038062928320046229550880424016723340356605036417721541554998572656518896516027411897046018497937883536109141263090182918784444438200855948102154669595785576241203295934944411606150502849095367596807809576491682931849949091797307919843916169483534464080519830282480668963939899071781168009468755745100561102281753614938853961213426293193122492522101601393041584990439846735159070997889621825794150934820464956333517983863038729896952189897229347672356068759874064224156182249029335791549422654484542521933153396360683889044453882124820273785529925507932987923874476623786272872517205399457082939261685980121927398350715240199838259836345659944442418161293422291410033675761737760564786251771054630580720818874532929237056951648527939031413366171174977099520128223537967821947577963024784129507851249941600276371196162032701294003364229247705658126868501275920828336627452967645404473922189112261548916649771448179774112926715645860484280482083692633958504825192306329793051272554063698840973285450512206281289310560284385575767454323775838033067753220917463005398325352489464431905296845062213280455367279506742086918579037063746623491325614392282288309511954281959154557538739311298811510225003992743889211831931345318196216998313253190568130389290680223331022895371250962066521958158787082909032285931329017180936591350491884034878244070499438048116005885419315365794694340427056780659660322615823926318353939615758895682664)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [113558529072,96378266687,86178112576,24502240312974299003035039470789697,27747505077725803496247984981845058,10883956145880909586420669967274689694115177621,205376111140952781382079254139010950301,85080409565421719069190764119618364576,275159607235239617200023450577058014372,25962752021863400147132925538182309,102284240038,85080734083981416368874858088590910635,4110115682525797128192438838445,11374681407339315505318090421474040430521132207,297427483448143740028953777,102284436658,26043881732822706617713087550497971,29938104376723827339110959797413046,4594091650541364408,25151356629111296455078831629247673,25152713539559085437913798896755903,3763646032554925964267913389252,116243080389,4053664119340803270,25477232093217512236695176133125324,114097169613,3783433726238289540885537301727,1393964742534506615845595348284303343232225,754366138470148780743535745030676850762997980126094563,3783299521305122776650426033382,2535602259293131190792034723057,19959772941322316965993508047922421,3783299521305122741461758977271,4486009690011673880,33589928442902789144187557320762652,2436525944407211570102243271966,1119215073272697198016157263136,295012731510465797989475617,20771653708129330714904572409160998,36749823792141086238001,27586543309564863304951944952030517,30993433484724132335358417040024891,4486097662754628924,301056916103073189237761342,1881891328335399011481569404326,229723062540942268855723433,1881891329073827319744087926187,6228798283457241474964809794661865804328846964598525273599]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1834243857322474838433243653259859212084623955102880770678010968892307201193371806659411610303978710387110545256024655165914905112044958217454280850680422656008387652060110362568239593350205593427713534531379871908965358138355139214707796637867684823004178450379830780722501138471738587979940570897842230775017995390000630358385195085441417278824536683003511523674822944741155507819855592853190105752434738143352238103577710627351216210111848813613900735587898021648098815389976670394714736598856218882743809216561236245346471984408205587203619672012798276615771385694605693619713998560170902558401264582411488046552608082698407819839732922892198657918711621079974810942610637869682797388880252463345167271968516260659757229450859216165767082385253867727016077062667768327031266563754351361541185953502779078262461504153980990098170306649675813406128429979588769830960907253291758021113446667227878004880965258085045110459056654362833563592477510925204950452687998092554201039269172085369772536524690426109428113226108902886339904475914390589237313548204022017346107908766056058395033316728237034271586618220582767027492102506053559097547911054356680635291070384393591847082243619917789514538099348319450683597689736512362688696538780061594823065108964581181475870795415937554965855578671708585593032880572092649843864812261894062484309980300388437748035440725995963787101770066682722488044305573946562014742018129241529730952575912824115444439692857458739898189110570020331407479726975660617001861304509989587561161893210033598324972671078955373591597656481246639584082994387349529069525390255284677663642466237807204160263935440522803252355139361295218402150895137741780824961817617441435628413851181943938642582337143161914345778348745898904000661237403276962920758849997569281806400571835276081618237409960976098039130201888403132637650696041662897176048421012557802699047215944289712158503159499074194658305045391299043398602475870807827202415775777508490924131723517567464356897942466492163524764493158182815281046976254872879832308473625709381796471834551772473849061980007223666053289399181417728218694667007772405627016903548691954410584707585036842633452293932768471665626293762277217637210703683948628506838978811819470403699414516953032938742598343618697158919788943618026352207205006547891519699035345796956537613675103777823710795364476274122963570370993665549747814680167034419061481067505526171518725830815807278542873195858810244434242659445978350898848270935234807679356081983709027772292397389480810258272009826810870538121865802194668519448443842213021585818752948835896787784000416173469407105119926002470122886594763154933778029339816597916477017784757022939789706363192255973568513315230412269447083561958275421328398540085302711688239552946314730717898769358038587234657777937813881785365034082258094316297809434777892370283746589991442743415818331009131112293828050268060538873104713858546943421528136219170620653767549392461)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [760351352961089047236915258137434790315152679057106432,33914447000181500003836463190287875,3405132577789322756,2119583066776778653395011479050,3060328028448395935792596395533,631635859755516942799583328910709858903566,29856974723800339285940660092446224,167502525477800362327216208234809533970,84413118002228051727808036518541370904,1119225955967157794395803690522,114094941723,275170398715242334524047754395171333661,84415876667405124492317482042158130781,297430878405763610013017796,297430878405763593099421381,2079965362136947034016101017287,19959772940112653781089461259183818,418007576887965467958439020849230693759846641643214803107568297833,2416739461273719753917286459244,921985396014036066592049157471427003081497150840285046,45720619079157228185987224410948730916454067460025999024078147870604011387,163510459925399230635826608529085015938,90989450033961428411772759989291916861653858101171,30830530399284500783604893213960117,45720619079157228185987224410948730916454067460025998581338275703065290678,418007576887965467958439020849898309564294184815134676841208358903,126335038123621192835760826645566715771056928248856681141134474617299054041277678213801978,2237822472090203191922445465360408547043327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1909381924613690210273950463286832870365593833628677129743622013699816368527322222748613689328716990446157674073684746715611179052152019602897505299598109482323818861432241047488818738557232228248048562415572378079678019632253194026569108824937557792042826821445859716448954570026768724002819352979995292538525363365162671444968566904375355549658385606014723260382604794908514799110408964618479512983834288223988153332634966932406345417802987465871056932782298696492952675067091534577142996342116137229632259192355774122808758840671572751482016054856172890494263396584463691513437518297235876975478313839557122512859866331819510409510196357206314040575968524272928478076953220574999310901373773639668516662860107142176183726545074267891876786745655437344813417584672419091499429887664792339468852184352335480820436690183407647532759805546642209745331069574642304948373565544704874232615403925848079205876484608283498872623577862814574872833497729456321883096323889047166701558954731444786235529031141246779456600954434121069798329536787768853177442626835585557626939057782767155361063451720077982157319479114145651847232839236461441156577717023041932742497106430549616940011004308892424819596390008360733277967627084178177661946112260702998127475639505105195779129930542183438813347003776737992142696310025210051043533433002720544967626597973403205220981460947392728074942818902909412515087034574983355376720884832418961658828733069205590586839441474875710926602536911943160646923444706711186800116788111320959156686427595267374237183669340090331590824125135559267366188102480223214339219721037910747237200624507716002544242695997783694078809934215127068477342711354353552683380042815774760790798580988461747646216249580522890339457945367845162394440108650355209248402581534331797502409328200155585666859556098495000356189826954224482339757291499842449113717509973012242975925855851147580799359962942673331590384832915637936329067371938655307188888189528321411100921001420679165171634109333707655572756981875530338449788758111928455257786653476553097639346235581964213295197537814263185356344360077035956338127554890129689734615939217787151416451825127495408816162256188528806135700258289614638798946181906743096060914384796266992289302508475459538668316463993897052858129033956982001600825019039172645465863948278429053723259508929645966368977280747754384720142404058520686688908320012413484020155328136947291552922951682828319180957030336316854153304755469681692641541416229981145550624133481691691705291225544644853941628246410696886748477422314198134082553601004463492099925843158569996386190957085868864755673503809996105871448211124717838129295574279605244036620494601012822788287251857921582057040327662503135746986611756287515284350801341238484577720919672095376488287413399457271837611016189)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4558058488492599323,3268298328418490935280196298786,3070293205454462146271476525195,8600633083084024581014113005086876,760351352961089047236590699969695106456200726264555684,297422907880871151735384236,84415146025286791021509352507558471983,3179184782133857213492353771824,696982703330798930958641621352485758183729,696982703330798934585419080196373282269491,393664624535881,28042365964654776920395,50021979260426796354915021662965329788984474164402737990576469,3387266301803076757033658820950,6228798283457241474962815953044523414339545524000141486473,3138925056693471419845859107974511107034830766371102960016,51026315538081722162889941774735690034857061612874357816568218,28052013542772155973565369137494443497561666020963595097474809256845158831,49418837875789870957188566949198846086288889444761034709510583,28052013628345223250191658233317973182572550147692922754875527288316635647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2355092607268050400874057825289751381654500268950028589137034243429057945672948645738179327299926994261727937357573854863054562855976769853844406113649660983342963407987644596719249909630088789926413735345661131243467903290248465933180000056271065029086088007016025269587402988761220307455436390237519469952006493364450929207053654228657982746347676486364530630661824811994758370826360909871388822763311855667905549009959638405519516668970521062890712017976350433928298235152364327962439387039033292348172497713736507382449977398826496757543321855837054110735975868082703974286940777064579412493260733578233987095156001325008695816753061801891269361974597264732345245596922184791019979614437933641506342248068644965434850920488526938200378497782189919996666258872819610071735927104504874216559238716112424245666242093959905771353938390220228217014649940290887526347088115091224789341183780877011911359577258028838380597714069617566837611568937499223756080545779814445025346251901036166050730120202558717943243413618443849700237476571589341644206779723752165435344073673973098396534056209541676074071905383948869351870015854407373397382432039806690448774236117958507045853471800731395907014792548013853669715627203610614237013794933373270801786851449504296344612441195723094362701850254094730448091514666117409183714236679548874066241131476567156917916006989171300255935911846142083897162694981384854187791992028628412197604142884971818263228580506187544586144379789419796860600496877057748082354578554775601043486588659914575672677775694330803990151817052115459168583534311481127265932037895165742648311037690671401598595179905947671388683622152928965544428761805350370030748052827216202953652454513765853730764312485973243218955556233011910205932251446754483622926536780047954735655702109575813242867517201114891176549448905776450756134115109661453765295512269723155964208111638640063708120962433635318129700394427637068392074718457815829887862433340601564672284361477043140788980368490360627104665253195273607963989761198882518936077574962514145920164586922159309692014729392534123138826003457432680256318689672440758486489471961680843968792495465455284724836759580436528792595908625106310820345288253327427917367607788557154443424364665654224405825034195737230786580443593410059967099440638720317777249549411565074902710759971142800023518653130127292909518703197388316574325454129199968568699024209523225567648785647684850448036697480200262132839628385774441989328283119191286436278268888077205508316585645620365963470708491565114555805476920535902125671377278739358921109509379976876901782758561206565944761123252427147321646846230642319603499143578383170185591541476284105817209839310717139862501402212045671577441385143796993529914266464827498237561700282402896217981)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [642530212165224627797439172829179458300526,2436495720818999346603846380378,92816327265757940336497843449490909859467183926112,301058836564314606005332833,62276402098446836204821953048224699103814340373698085098269543,9168669325553289412126479876533100,9898935108905744071087423971830637,112484330351,631635856185367139739608831080037912554354,28272950394577348335806480877330204683623759151394202501561371167149665163,50624531957232498571723282569462322663264279068674431220853661,3070196483124643542324197960606,3397354830181569542074595227414847977655357028827100179027149080898542,102284045295,115170388976,736405378269154596487476689440745608062399837209766898,75109738728690418756195016480969272307,106041289716,108808341820198209905568758,1239281046891176909849084686572808559696041645278374911]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3863813967631698186651257266777167801198375765683549359788182884305612694550316175755586402252318432784997180710919350637881825743779704001879433067995151935166431610523089472986403042146764563634831417473717642426092509212392992517285414187826787089007394455382923629768482066108536172398570386152539276071871560023447069541071288662817428333603262418716936192565867697867911382857750209095407307503269573428325616691799258986629327988275161652258948319554440873029371051286478706769973250363762201298039126457429925273748888982741623880832460178128369253687967195500260732736075187230140149561077849107718818638497260746854790059522321522349815438868858441558533382714709518754047359474803796904194094224849013603375750863412630899243711870060895682253047903610460699496263308769198410918065846966839351117166854155854298473453139997364502545622831569944245976670842356395053979785218863208487235786370613698388683926469973000779841699268993764765360437987148537172941704500148626042843148658124493915737173834829301661354886381046365139825476590013015188290247311930906943499738511427222608875252847971427963154440107990195320832993522200844101407310805960273232345955137380273068060891514398335381980867677233992993094600621010575277791008000120669849127694947590950653300810652569004813485691651093035629404040135600777092915137825613322742257426965585673502621357016542310951727769193122573683923083384870365631623577516228011469314688519894180946395786377879626798371098843043401745007664322346732470550937090452813766250865536687702777164217564915859433635594998703449615315358939603443123284062402361328081605959751121858592126572019021221190483338597046678353255019325246415132183206413345195911141170650221573276413074608486067201707523308497141882954411247994105397230108342549532485722004850297780441262730407861405315743190346268526803293888606183905256878014743941309846710030370854688742310554263591652924587241409874448232104894484324525107207361425067540170214186215452967934069001978559812088914483889643295912729536123361120383952469396681364090579231902998837050414610532805650466342453289156467240616744831035960054542689940861915763420815811704628340350152431416560680923542537001709140882930103716265922759458762912254244273745546978468998753440647554777431925975162102481293826031410837788799644550538723476010565245753350217275908481819633934980627706723642408960325021163535444095191276430490973454399254800586102825624849767007120032960787894432569329929043084221269521230298772172446839925060003467458881919611541944167474769560544472459091164594794117164570910917328970880568678738753545868097788498559271258232658288045016137990787534094672040374934908178820632322478189944024604347346403084600545354876461004443923551026330659183232291531238610635580138376625339050282411796072)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [588049140975613677539383123599038117719066,3070196483567473486485089397787,29856974723800044552443613613894685,736405378269154595158248693655829735158592776929422663,459410703171527897864088905,459410703171552091414867275,459410703171527889273859405,3050406367162404153156858981711,2416724951359438706440229465441,83165027350483895985934878362404098845450007353105864306077094,111411244457,86177918378,6204278354803387253228417461717337365151422641990534049203,2525698738978613970200258129333,2079960525695456534581293460919,6032632858780914432645343714964848985781974998585048968635,960849642022630417811289494383541572701165391170121165,16414148895325297148329633801812351761980861907,4594162060892253652,127329684596421767434035471926001983032129032369412939178765494054721026682900272665996799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 81102249658696451941767829158861258491331571772010241731723494024212778416038312775730056513557680332476489372430688152891633527289530723799017958822016158888153246621067692032321580635372088698506959260887554328677559964491202979761788691937995461831724591183538020798174947023438682544629160915917695923352167711590009929579647635884487875715352826151900839992220028788173099325373935911194682621291502588064577839962924206470194522457012925394287156205997912806575851056276095531523653452349398545907026140058673367006732751414982212390507398771428810768356858988252829108551072589295424175730380919021417500963335841168856646953003253279133562809745724791147407859245594247359626881822613309235898700473186567943733077380455968848140152888342947529406536749233909243237849893909669133909423032253065732349081238412271305826830887793777222012011222056596643074957747400837081860063617817185661484977388991659827123868436096290459882401477312784191707666435963435433789176503092070994615535252052608681328874225137147058250857272860554006896565274022502204733741074431443691231086978481519853716588046458345340565224053893870448435853568463887212318471882506195702436012302966282661207942535859080853438114561184101277107891871432326002180535183210689564804252887570320598167821131640709215331689574143106406547823541136607585663122700374054811913622753843660281069074868918692321102339470761093531751347428402336137163830580127790892203994357974238762649273535163225620946165063624918200541779022224965405216179816535550055110671578647074608897545422618509592956005538837391866161233592233433591485571301124500854778260847236593546047927338255750307737699335920209306539426235911711043117350506926726953324707411358050851449287072590713120275475534507576281447426206315714841096400181619836643186785140803389997577820297277037185033633134073044458583456903694789261092461251943204776057116376531059148166244263862033872017604999571634506899767729448581812364777452762792260441060291660240873277449513135652692880764179136223376903824566178045941593898848027666347729270551384525293680280762415370170881724056819736433279356136672843320605204955853658444145706782554552632808490565378030458940563452301945289373085084411828579204153056329693475842413992231985208723516227476331363437195925660979304585612187688588107725167989917785286864494916776173429627252740921589010021178779358243211426432784038028833661800300368159472250062051756465324614334922309003155236855621347544262868447773400024091361941689143823902598254774696022822496136697975767594425096945341257905266563414365731094495922248946035631124432319529498837595511232055558815714747644459422128892921632349083499706656335548071928048880242673232331840782257877752142229952271531820839973493751847605297958869510574803595468218204)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1747773322424286366500022733507257425112678,107114835577,2727363278340502469417544589505958903096017309347478016692765691167371934361464479,1499383818852326808025799114844979698626701300104996330818655395930945806128572117243308551858,89893234651996410379479469346409895341864868785963,71786506460144258936858119873542565695,2535534551182010452659606695746,3134635095102959530,3477194577923682222,6032632858780914454425406038092022049186441356177423871968,24502270023535241852161637049774049,631635859755516942799583274856517872201702,113023102951,642528218566996242961017271830360450478059,4233131280426427703989666167390411794594715899396930226444915747139572,115104360979565243352516964325600279043694384197631]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 98396942946108268364958961190492117371057734670283343050422358821942346231901061247961817418790482527606990156910932911645040293006553898867529877053288525397822647735706347896793996128807922983838351453903855098378347366938980884202397592861831804005924792556534406281519677670260919324158756019880283938706000921935050179068487694557147408335458658547631187467547165566419422874417560324082751345765143015262305532297117056653559292859891960324362192712032555295415166922985262156608358848572628529373118820632240061103790751247033850011842341595443057214719165239411431523589464077621316232249988838931497757405352392181289930488604186095499466038922321570164973576542640522060838933881690673370357756402648017978485526471779726683302351019163224943533696875977254279339562301283006287008880380640301284163229742624978579061776851322285455486685756712270939150015786078661439167019380197286923581774934683443605969015304157410351969563818076777630732251634455728037787105147325613603128633458049883231740692588886631404432845295265128736651868704503858114165729688623798963360037591367540693900296005248399658455314632490206729662423872652253217349570163379767081567657188433944171788650074228634272047739259532097553477982870838936110418030751417898083986177722878399240558903995013649800579517717034487006301239374202362559373130293110268754215606072315420313531069444063023740003207494792078742054973651502960097083937070915079247376889584034627156853648771516721403116653766199969848067574557720753640344986825267016690687566712228582535522946216181595750180528606954073779975800724210318189368938545293009726481937316931530501340416300082936066325976611416603243366533744278609236109849551279301742301900850391080184397494586960936432160220279893570611450982585773566557142126274117158816939246927024945552497716410432128114900845622377316026266950155990720495326076881516465155814384046377372571350177588608228797447593190127072572621590958174139055450728180805915692505784917675805346622913358213435924382050877037397030169078499849850995936666145508184181232104779995152216580611455261290877442772034426893295304823285857527591822728756886025563595966398907841744035195664072312821198477916770536855482232609393269071519295786956229984431280801214051848135072873858613152474799587558236673320797022520686275148852137272296607454369244664179508608162802097506038069817523836564972024747306077178367665677502457243205106817262278233232699542459741305761490511834375026895496299558291087717748681906671369504595205023467363394052527718663009495008142297088961673800227674220824391656310566560851127516053454352350199346623530178162504849752807208139579888938295080549670462527963049377394085938512352424457626964569424491264688649610561502214116997243331210092718593533)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696981374102783361978372308610254248521761,135204155827133928973630319557056680825087407501347,85080734004733915321735863648983724222,736405378269154596487476323009280035301072667893706986,3119739471842978618173023203565,102285619438,83085918475215906520611240202051530992,2535602259293131190784246821105,766337663667667210305102291297810809137969370890121460,3437794749981133980145035402739729564087184800264235500444886110187851,51428050049146469731786323325213825271935937876749630076498371,43119338835974822836695080267181897560535141265861,106577572294,8511567528730791392339927699870842844442549814553546738675235047881588246397590945538983276196351]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 75933824701368815773112842941924790636773779438336318068425282428012262726476297134094653780567840024761797056085471620478440667678318767403572678360034031494556030623449271536328096252501485607691658256648707843714369284958635953382598239253050953786648259620817534754952184440620296430963419517685517422217358049572603796454000047037029634414926310666456139437399594308254338141604337529084480109053317471447671624025599109676329037002961218442811644285848878388219862411127321539765718031940934662246746426386540796988692080370740356355637506839453754274073428545652247599583266241693949731248846543316425014752533680469094057012017180291212027005765811002643955071563705950037236879835493809121522210862148068103431086434414614213221752114411914816872919689116833339131879407586354731572557580295837705275652643098002567886525159323159180491030817379245892169805065703137136494994076153127126637165008460720517626859561505666675182686759985883167741044939739771248678703508104178786339948046689546099080671291829652752544776207138028791796126938528764667741442356149670826887590345450494690586562740330917328403601389493605300314823755425416723734701121393600432724096114787233385967925933230359778141523943204534811141718189305138871496385286980059567069388380086693316332472093444103948920375344739981207957008715584446306483279475887599732503183765200330166661961135058874229858832309634233159516632581486180902286622154849592909650130287965568478933265105746471853592959459897959269533613978337719632802056553898001822137691141158849061592003250090171031239576318303923293609950702400724595727183511892755874061094608779236012588521890537542061028742038345768761286188289899063255214118269134688574850910986287819767818811814200093343175149374809517660184811178318266614576608182427145699369107702553626600120269632211097921078103478603167866122898843725969306710439433233171135906039390542885829774249488286901160836859324878172931015896375659748584270820363911018075600067634182018967398193447576623496917071951881585681534983605199280464037960687917496660341015815582150986890141959013290724771303004797127709098455382674103451409954959282931277450315479282268442256966390318392972937079472264097742017977146897098154998570219297882573686952313889300766122319002422338046470022087318089543410953056521050087759647141853713485602334471806763827307378590888961659256311328280545862217284214465374625437464681811292069037300763040596922155679875850949009540207849471380184443368188767031656770071783514343862089261344863980437713637979097536834785207528275330134671355671709635635783062336968265418763012938909098614964078028418664101601827465553038807132214068654875252165313762703290964114865515506714899306896037403249995083835226275928912155604510522019531131981821)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [615303635695855944480395985720901754663469,5575801601938799057626507395550368768130527849,3387117599499919468162947461739,2243224448661281755179720584708045443445406,766337663667596425589552626613035428943384256644526932,4594091680337703765,736405378269154595158248327224364162397265607613363111,3819327387958424488,404843138081880552216568331151966231887684052512256996017496273880,11449063127531208490940070322954014212240379457642733655756236746646679987768658140860935567330296918978120642683790498987191895270634488,3053524272595941589948777446553675786755474629519234824162720068510574342388593663]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 86355596103779796360282899052912445284801537642294849583374386826670800855670857587986004647149340687916499583304894010179576938515796831164690738830312147763737063081193457448234991482621576379564462351959913556332717888956494022651068392347239919355365029314796459775170646252219859298538083414935426363659303949414911542202379361095235871374753948199608606663341002020076689067243136763284297399988421389563379364595371897025493948048441923569149828780575747018883388628458868893585908867311914566793226773533784435829820243864114197308288539919439457866641943393665512101212880101007015694630574060416784665211906640445353265265622320764311113533927298832403787750119351667776283487924861509653199906916021180087956424480308587587225122243641052473187131010802865518546168118053125428303811605858112249262308511274947367737332924429550908212770359177959927361375659817117637202344731691776906784489676880807607812146829592692924420488352560217220179811026688182339222251688792372457824558525913693765235820803197595169819425907768807304972221500725912387951548975234674835835700198722437420928139489343260569378966654935928583459070277992875443788350014913858932250162314919776380574445833144165991242323077711126401942159787459479305691003549040652141901126918383672823981715389388648798645741719167086720680223910036595434126213069943198603810036216446725077251156029849595497264921077977922416231402648668202960953215527136272558048953106289580359206617062152690106720713096281062477243723005773587904149503483374756715492815586696417296433329758255686673629293441296832602889169287691945005954099309565659681116157152584853295301068590471114975647523145883709529442805041081215000198530896905982747429436092283341363665999497284934853494563131470444842790243370134421461329468695235554603907911479026049209549322296073200020634456730693375563253161752879979438321982368739499218234241919988557259677421657679021902686365877267494417073586782395714567885259361676000941091124759416265018065746417592412525930129209959114729033162978460751314445547345221005620767070303228036717041222744960916081979328538514367930365230780935495225459976902137099009164239480695104001529730237269913641057227505466422267273242217277671171254711306144921864443209954306015229820446031825694236167098586030370247618932079216112220035995593189681733467763523054603179168008843597141477476644378581638896291944474809486687121551377656381592067520970934731943796250461354093654506151911871098753282046557283257320744042053185533174392080424431535320058248024559235343375994587853317389550511312654340634654550539058325390343685254084755755134888853882389662240253766060857179884336028316854587121656876726548220382215294256918805213029892681870566702988697677500743578812468)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [664302963572076130396118206641637491356770,6032632858780914438091855265543204883193363266496048804965,2436495720376259463441191384217,111947723979,736405378849022983608547103999732356015760254054577506,49419328379133251076848455072866105830914344312769330421839359]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9402063476126747176793335252609928599380781986254728732608374774501324118760031375558630392594769684359495758455313727307520582740983618269040333918332795944185409003540988732576535544782940217397411576615788966599529711003363505512865636457366706680688368083863755197676840459856817003397314227872960120217631560693011950910584530062546781370632263577397041310205308556347782932629516823513592258085515694298971705959148946708711094068025702993142557024810015893458549550902285972595504835211138320067486677838896856663765373215879919680012397680898194240797098030229011963986686612490719339282289718850378098909304976108737222152315565219396846507012542775726024206569013228579200382030524821606282702015039561949642584786532868095714324365037112239736347095413060010888536436388908361663504934576438222579974344629107649482320851847505275363928604621734505039532902428747590939368088595621871681709350543921040364254983765242896368075437114921410069378910165953125950490148678211204570486310559773540455469908261940040267597821796208769247468277473614680480735740929834860003467486381055269195870545889010293244687246086450789573313367064668188824562823025666844230313357570863177740172694027286584502135951773508304483916352494096679828354840061212984032226192869382448959710711390693892304631621164299532947576478987483389381408619812234179333479788415862449241309821651395843097916532558328558074173108781854107890518511113501671379335714109805442581715963260072099119067532494248479125876816869706636354157620062068715030851770534535634208532783047874458789611281601094719239262979204337345274266635044044222811562538193181234539391114755159048216325076650126014203087122547361430451959775342707219417003271970386793295883936698127437008508053090666292745272913813472825196019307010825581331319628138086221611338818559089959130258311915016640946563950485993341971782117092257408614815510414214075476868987927538157761745275842046492180080590205559876952304737170590362277290307405919666436842776375328096787760690664782745809538300515584313689999718809193700938945056136014338727054614873386453179241171672398742454789015136956112749542724760627742322907623245636069116364828668332104824987186949085370664463153507353117014720957464811173760891971399168556243346000459877395068114220475140233535214854689479613376418573740669844142054392331573919224194669157799393625334344637380602860678968977645984024980267075246585502337768367470480623393288423797462508660324975956588032925986219149849402749048142595456287644671043827361200013923068189467893128297225639594120678095017523363770316951507478233074227059141859765713395468100842329890956512909224303458330393901663649688102526651217252716348)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [108189103783,1328607927963978220998616795117454525085375,2535602259293131225981238654656,2535607095586705494856107439810,1388480343035991466508737271181790590449354,26947370197625143073770178075513989483067351144563838462473132755896907471,110338684624,29518267666326742808346,233350577491207153644255004,401547107065092643190712507458395142518202594080340227947334874995,30019174585553181907322048366589812,309522645611292308568749942,2525695111463248951900774840185,8544987156377194537838186692492977706055899118497900829706760663138641173523219051200208895358860,309522645611320895871072141,1897362868810153210106340032140155143031869195434149728779066593872438909100505001,1393962083753946968706417819106718698452909,573444380925697241099443986021017679986395534863018425596258786233549435758108086073996466917171677509576,127330231009125603125055799945303499567855951713659575634096350236297401971474223376250861,231612340956645499546270605392151797482850725061356201912993063532755886192639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18633184858744519079178249846426764305982790819962205475230176002835683272625311465677162808206037904838042128306604403360402896073246097871079298108706734311441195674756922433099835766068298728191047858532167291337940480677660528291338976749311268582290015497998551995787722508145918827355818750158057161782694434555722564423860863018111138656185567410268687690638960284667917757024254033954032101754186747331950479990668808236147292159695959021126648752711643432339509231480055130678216168651073272623081223475318696315715409202457094853011199629824442459600065958473436215205069297189730694397835634715245278460807024565012837258603077460610541277367823030641941774780533237175816681487099649417561032979006992257894403769110535778245752008730328931463273138622722950092614908004520988672203408488058476298428614988748476445674102407464330983345879669393665778544185940274038354684709339521612134729276136183183228433242568520504461389412615330723657905200984034700226494860131584984502901870656652650963759283754354570081897451907728472680567446745676089494722039775747276288330181741717146222875606144782300623352470341809209907755046545741729411203032415575929418284199636563398230647395157791342494151724321281959393854504423343412638013438432212850053218831803311102346483158406941577426264300882823530219095630269211408641934180073084491086084601446455901704559859937045641202403756903707660027470461020187385045105379508232322215417038464864641808140426648571780549789400922226391693341544067017001030453731103975144492669283777677056536325908396814119426250991344668932606822609960180232106041891344238007563904330422196166378260445718067169133257754009213492471573460584322148084993225198714287931793865413350083462518382467089963233562746337337310278352078259480522751191296630218981874092508025080134982346594070598104956896831492016912885632584922472446969367234647804635238034759908865921209144826802964946665815426421261440174534641300648663924971517083679300061078126868554176829872611125777318907804847806154062452699469087860103315181796588804152648118965614969781083975251385116773152816997428280910211752528826437921693989179154332742053979416461076095394891168462828790879590163896882529470458944111868491377529806939781632230585112939827792046346768933263953776058390840429557611094760813815546361640209004991497201300997283469619522557476527890844479834678064186749476447094887918921155065576098864691222737446397630973135561336038857841308022628151033530199801953127521014928079362045898296715896308641006093081676884814666284103113359201287934623284376333406320577134056518477105606184177522593116492804155904528832629416632936964134015099778372930644999997885547445954131509502053649601184621419786905482616745732279470815883171982338847835408947090792435356)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309522645611292308568750100,942933098223581972654421611823409420334458030217836574,115708180511,20771574454575684727680251181414432,49016980842906085910911243895299129403103196061597759435585683,96380041364,1252323525821113308850080198654436314691733,78432646458880715076033638846721898648,84413118002231678505266880406065494169,231611678348552994432374357671028399615010540085331010171696580366632091531444,1897368297227294838715482029104918329377242167306569246149864253949786478529624258,33207742636835680073924,5983518169300059108404437539157181062050986912962713630918,3545741969645007531852361316551,4522025277860919499,3477194577923684556,3440877671008909521,2416720116099134327079277836499,4449699383656233175,4449958879138986202,51410772111574664618936789270358957298540593494931782836137589120415167967408317533685439134317373526535026850026,206051029296172733480382612589713799417,3070399609965988300788579678468,696978715322273208258412699375977609836805,46773628239753619989043458146156486531266333030675,478747906763619759244785940,64285123708585619417435124695007797862875631167127210894932257,57850286539813209782562,696981374102832854185859927442766586460454,253228319048638129722845647999838763306,4449840131882400046,739398533622408283005095829784780565559013532022749516,3477194574165588301,6253321205266672006851664733978176759710046112640494614970,3477194577923684795,5122796355401260741786692690274867482886354461844389891542071072668128,139587234172005312642741227458346110233999757195745,406488642761807387838834720852735490745246936428972081823358007799,36454639629449381001720,3080149569840360739476366965243,252573765571574752041086392148673346047]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6238783256672201605918098378323525426201393604122611795331172983244853735991720828203932770943821745842822332697181149676181640382728576408720795405468590413639612694556130365481758286605163588591996774172920461094612246682151560149039618908493033794219578599538907939443192375055104904347307984175916085107322434481882761979611202509823144178975353268034068157363306118601696840056005254099850443000789533010288598259699084068696202193607153281057390862143321158555109800975263622439406904575842333668953116545880515653501163655280031141972884398001158417222225116477066767267994755921548014192978394419453505240713460778098134082623688901999289449058078377241836297897195863871331084459816340198048091597945203910327834243989139485475733478777749754095712196896577529531721866590588079174111381858042550534262268551547998417262668696246517855056441887758673037871873642233869242644624087585507698297630675408157613211711956436247449247252281194971857779670445515357188496398562247608018283211223614215751439085700396993865838531088259751162174574849933102666663889343891107326707084505341459644395444986605089687687676229940438198837952916910219050919484190682172142653694796990605836642987581177371108074941554303072402817255996800274201862412770045669393350942491957555007941359076995955535850696152788236501493802762442324717963295215399889454578780936315039675784731849130622326119323483996485863231952941395179782188239412292157521025321688875495477819351611493312460897196548365759003601864071612498585871947396944436524074471098533045714041743582797038017404779369054694584884367410923519121267678522583786991266545082328285032610912198585731850143971304708269259973686988256923752010973124632375336557871023443313318893370072306738800578700263439994276864212396341444848623745921859564409664154667492606200536929512156226201256992329167910622775519437618227965677935730793017607544195806533814027378443101905236357033702979458953709516304342655776592995775357048198193141516579545359896211665811474663872104876554137639444961776863180311628099940333425421461987604307470831284595977628657871219307851294790204695995174934892860522798600231438859458519221236424251453277207809856063214331712160157510678136835140226188288770606098873171131888765304317641004366477786999180064894879389765639217541844060658306542743739212145248059615058037873199433862892519742787524044501094635551343179721752198282192344326904321975230151955160876883385756243020303869127070631002634873806785489182830275914530905968433992616878997387549397968097988675467499690318807529317513462668204368302747365258138666310786017336279986338396129957047040260316911117487959050534968486566483050658608811427226111462111100731448792222309984365121044637315864315452494702661214898056537821646054708186812432756375200129608587663214454376069930692879642504900557547167849219119633194933)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2069042418097704923389347830143769396820481,16815791017862862224125473496490261259232360974,15482451142325528558751615207188050332503665270234418294686629405927918632495490153030,3405132577789327962,49620195649634691165996755193681979574466544319464717926939414,5709682305686148469074583907332776355587439404,298631685225676924706798391,2416750342048872217323494325049,309520579395704286870813499,137757547215171608290513804906564060164492868074323,3405132584228633428,90258610088557709179434374526743954820646889733031,4558164037853526952,1143498617029484713418190698875226301651034113960557485,3188933404174859182,1709776671412798657163530826311757879655345,27747505077726246326200942503181234,93546988865121673836628864077450411464732669655991,255220491003013703276691133160182490700052258628103335216970797020683974667404402124584388781031701580195205101072915454908840959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 23469341965593390434668093856206917997435344535484685751516904880506663369022352502692558307988052010067892093774373622592442091541121593168930783900480492141068027090185400290021969719205515278750714008580207817106659776010296238538121019471505541660210486820840177000709764905238239024562683705118612888942599385645916794936019120172236082954590466634419988572636969116766656292656043239326347153021527790945102182145880210254663813546720676429000782211908651606801659647234987278680154328984740972887027963860587283101793614357634506032635097212436538300030030629088014600814945927814686518975972579340601655963614429509266934943635451613019798085368833415416289751152596092312036803240878291375916622119278127237348098323994225193441962417653390202451682862879743617937517347760409640222220134223071295135460800229149997347142249232118739482225942982760120083655635642194918907522956097458598171887809695433525161770788260003197570551200161595142311973454156336485028561928542080683438777450805909231573741362180872640006737391643289472914111988407186318836287586212672144605791245261440262954842603947462653085093553091269715385453283293813746285054295123721099228374862708615028469381879448083168008725720057478555794660965554661653339211945672446678287797408980517115636008613482135450341843487157255842509281001004713544851012692408562678200757157936669271293353459766917103468809588335394256809193768646090919849773758852225072670547493372503040648175472252160408241670482965173938871411447105102384770506307244057198095213753218316186467986952950660086982641103481825065831378394574782418541333931551301257372150226781261789188955570743236323163982157066420430489682035972299663928581059324136874034807350599548993004382485364736611705762411926262515967237983800628115975744000117605716360948484426940873094615098945299450448253528990901214849032743073216357772837565983558450029715056689998861500476589890813249661793567149315696463271123047964159526405571488699939121382442381695879538142393670594924730537144961725248518879691470669666989095906586373020195856122612041360577716484535365442899119209939750077158610168983807466975959712512194063523404241443709764219616569051002266632437817564145828843756800143302691954571955586467330214748638131493145698928359484028595143140044915889287290332278992947916477327593776392469145166934699174899713513414601720566126062126055014960997079727587895524274475534093973912929618917884450340702977607331294639279345109382570610948653927911387967257651504356780692969276706928018643922660289148983140809862066607163609804542999698828125962730940915699616421428613114149802226258015168535936746492489081299824861353724632628935856268676401853649454030842055318245618285859491632072717251171974389047249765152033946807876271174028888933386950888)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1233270264150701024643830110311481227166203804655369319,3477194574168734824,208702750844343544993996754340237458538,27894845989270064086186,11017896739325892233817672671073153601843903723,3477194539537415426,42185199317174211061980800560624610937387169163604707438668506826762239297,11017896739325892174375999046441451710715936246,4129915469156687636049093803512,112546643971230150086695786071168533644521529589247]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 820640843251293037249055059731402245488132383551622773873619242711534734679098007672836850528987588229585742550188080892301866698274833430816946217214447866350027450899253914770858433875250361522191126645927575882497784035437516680798446497116052681076630829720191055611224463736804745015938908283033970950938737663510015973120090690977605044405600655916397923905129415377670388194140553381592165750114970638213400998816411549178816944145389105789727553278484244696093830285453442008132312848622948028207611358778049115445786461436995054899884110799499702427133906036158112762842535928658284448460229280834067003306649918068500997566846587049107833980080870586220568131808189052014670023148689510022166480840809723596869379484878522778427225274886453408767178191264466191182327745170012887391209382556145643655793518484388429622103128047770629470704402779541177250788737546833158562239841732728513219067137707339255197177142744737292293001063091023966997011802149301164985149470525605441470231686119863260070637836746857286978871702366531715804615018534858366506395487433819614336833055458651042390694368646901253729301172158188009088923855176698017886932675122523870832144401884767427508015122182508717721737529055360953351636057637918004789155590810163624640063592515109500208130954376194245037335630867986834696674624433035545068741471216675213357968662276212803200433150110332123304604085531451431104765593876938293627905024089095330657433588341885065737070769003591829384180278327476417836539756552531278355153845439229143218986900940718958688697709131269106585339917355070402534159962768370154864796522148635574688622318673556826738199953931520294206853337176481639282782035818972257225120177297646950993438701429805854181871785269741729644820019814511063497586824838404060899074854297944985632235728975064086733316411057284592173491950653424601830037503768620860822729959052839603298288957652369898563232075436158782113651225743406884579892773825745063895507191503278456136290209819066574860372484872268202467309487647243800460756814406706864981246100698095912219372318354314600387522173228698776182780008564049096313604426081613654705222487273132956182417872238364108405063956801184352389730065581261700180417791647144787304438377775193913701118013006496523371273778567802775217670883231584486817309055048725261319081838458032424956388825854457427827130713505373160867703340590844361525290780576271654612694712083689031257658292060489379035123235731912736441487530560439791889729577812107417258640463977185584876605993388302495032623617027316605169719039380542756159722484648075849075962871000970162436740166742431766413002416821382242393138650070954863600506149844603946462758661279524826716057525077340304850706403122944986564976901766905866438217698156)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1677075683641209413531736279686721002192389,2080011867345974157466462842796447872040457,85080896432399607639446655659763580434,1328621885588308731842990947965067806522900,69064293539572116587848361848275569286248957623883,7700179581607436635128629669801687877106157874762461462106,3387146614605051960194824257210,4070501601268664959395666345701,1344958098062242697066791661695888171876101,16950243347468194115653557255138048141103120136,41524235977255947123624283079677375089065893144947965019798899399383203606,677997497811971554992663769697666900099708103680081685837511540566,625341351977698951243726801774885697218461207806677222611542228850,291384330485970442934992756,6056805547795283637678841968809358742809982173391350382471,1227283948269800053292459452204080452702866497793867672,114741705656808581752764157055650083207239662288794,3329954962308195143303765840692695858308458820418448314650133500149745,6106201633344304950794651774726986277470049699920878649343]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 32081290987010430740293202426184707753253717743661023741885789577232078779609259707385190642608072205379867273609023799394083100793073782867234899368708288668168074478766004918674104723700540203651182378610257178877718158087515033002681604469973049845256327880546545919557497888442294072460248249237658919562118776190720841223863394514045995094781071695040695151247340510739437531477837875853611052180442566932536861052437043165363345784504477316691051913737586583369590555343955158655845812532661903707792634367426512676829480097810029586511904323643500167839014246646947285006770725330548592525046504520369710976146057780874734517512750508280145101537298234587148435374757988028261609106952740850532381329506931095828351072213257989105857301623906093006131289891867638401411352915148840758177141692591678004874263567387084811169081628561156178752753510306589331066912496547871267774544688023545526747798064670857848278480294174620177715420472052501847670265618926897798734700832418198569037216092330134031545828424669465816861102137175172235008271573236696393389894020480591827778612313617687383436721376449875231507805678329092991820203657061179499048068595610023936537165156511488363051875153416176522656000472676061875850618784564088268839222241895809389803637913222943495805519026127583495090554709358745475056059671023622402733500208931248315963166889307042316835921606305839448848141842260124247149329360326882893954893748981793129972586169795266337932068786987797377580092082515126191466965211407926445328169347520867210526988823756024398505690013998083076558287354230192971620636665054362044509454138032298890669794302159860578716737404868751689530012398335381029333314760545459480383602420883956767606103515297160582763284861708155460837889616032262214382734179224913291651511083521241966275236353113096663409734307201709920917452039541969778021929045649589986070267164334300420582467234909775398643477882485547930370657119591380638129647843023046182107846339055812880894862391612310096423518111639518963223725640953170650158665675952170234480000483755751518185091941402463418702223509520176724455035223125009662262852487856104190665142329520706505457368121421892945615663921056736750351023641990514054305339937926795034958028242043197676639996643103967102160368422313710047221521713025642397957643797142660318169188824906317941074701579140379117862426222612330799684892733315353318623009438234165802415883848320770711742899600361875620886210045275725743635523475003171855545527870103432683444305512953967670233814455624377836120724422679928291835597096253200971127047948666789401976130930338046374464149612402134927779028729941305709804194462162218184759208683360045660338935830060872114275447498169431914432024978172199795415637316315529276814801049589816492317888350852001466731152484381568408573)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [406488642859887102454072978600182599891101589018021124558675656732,1245242880389322186357504486359539926188499116819202081,10053910102033458893395727403383364992814758609892006117423,5149958712383969193095874798431230860132299669343178449852647628750917,3329954960500169101283274237897333539812169014964443136347625325740186,2535592586705766489045004107932,56965455423790133952670,9087004830548429895833728833831074,745385941570229934079914151772424746540595713556758699,82763366432125433959065401574422229016077649302950177816854700,1548334354980071144731300632477276586455718815974590475643522960780935296985908677077170536627,61873318985319084348872458146805994196256105728507925509324991,3783299521305176830842949812416,2446464529769180157029519605971,233350577779437529795969236,25962752021863695313052503131996373,1344880330191684399660150505410147036610785,3070273862641348312204681232611,30019224103154753232419264168444140,83570145842181679585315450663196524257572748719100260104356081,78660092146,113023041779,113022517496,406488642639180798496493437243326848121608715114986475054791803130,696982703574227486887171118535298458206460,696982703574187865551030903098822479790334,3405119387941617919,49620195634665624816466484038492046893471590396897445213520129,2446423419649656614208513098012,19554580369218378979874963997868398,696982703574168051256699809261694903009647,11017896736002091849803292725885823545049497968,2535592580064073812629827600754,739398533622408283004852440869536598444521869131268469,63581030906201957013452664874280451804993821262227,2562380221828652796852134174951415854705957293915893307396661038254919043639314527166578080499467895327793900054555509247]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4637710532351940140870804061582022271079000633980978497648541112752302845322934213982235007150707088167890620206907985841932839167677877171482045767353170932584742314765034412080130773635158631218636833469205565022007681255623140221814127980802963677955818567312961889863489673512548720756487083993721577750143125898872088283098318682608458086070881747068076194526274216970506806261502985941703539943158022325263313157127522749620090708861201262124679432425882520916888437982063754503047772104711090159180702497374084874375389439932205546313216419598858550777228464453998143339843170003210131668090879676266862820555525254756472429262176230075779485211858539805439085380940097208256053472106897296949364769243921196919063044048993704213553230340272382248235965312760100924633305535158058618109260435164540335471963589691426806096616885230882739869961399828039936768106486949234450081495391366552029103205960853378873752739008101945154929979024335062374294386745781745362197798762169657385848500604910895193993712802776230291337379275087485992154693750576365975272394002183425155515252649303654470194825592943614340155464020369668821285396422756320895345618191410548741096972052424048244730218025531054835572852205368870962355906049051121319806856394844119933262312823421913492561366475931623233029517502619553230285731213548288951219990155618720261846265710957059809494763542670649503096025167326836196975588160062167065415058192761819112609853014841538762822389552855140949351125587214065025842307675025641805840912341823955634649451694481104929006033712253950020216831115911147966315689825254913643134673911130076119111619775692561184070904888339511012289007853292120713391074541799863271266906646390900773206619739546595119663194586366868167114153186792293906037772999420095963272506054692837382814827346567398161510591932426742957383835923804900657884375935216745659908574405229435635496007097311419252634516977763595775895645796965325201443041232563826242460155050665600330820426079544145784454319462458185998306580086652096947630327198279324885234508058796518878996535901222392093871976913940212338193897718700838356030331873677098354708757386704662629167440510906882124136497683756320652107451368446705441261875381331337426473074262172858358325991345668385718430328729547745829119150640652933582801097018850355461536955041185495228247340933531951588984143836296341450849600360069586296502869878006744836157866521402167804161912721838218476059046192491799838155955807771442352116577858606093573705707303283129882292857929222993079396999887012226921745098000214265874211304962858082630982755819209250343883397503080217664587679751435383532953385473125046759100746359274707487387215916325578654143393776253260427436686928123670855904312091737119685726013740306496788884933840374252477130365311105251396290916279472857394845060993950973782228101664346682533751287610938688160298)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [6204281347959721892181411643179226021114231609566342038116,1344958097656505347922306902309220329079449,11374725009348274307531133755994341211617772430,6253321205267430248527951292564829959042849325815899767697,19797711691370090295421489970725781,10102973952454015502953837963535081202806343045800759542684,1137515968105344382965258112406519603320772107127145373,1233273187287796521773359668457743526746337722049119149,419653483253432356882827602202572933132598555767590607713966375935]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 40519713759040563311405924430167120540651789506517105487940104360557792452290966799044479105643218110803120725596710491676473895009920070192535995645364371941063626735558589900054042856973529544328084307843573846721756788170444543573188337040251499542333950254529908532613826591616668861777754565590570886802626523017039322123854018245061662841969139687297599863609479382890635145881784479315709705714369306437707095177343461437405217561564248975159043894018750673822217781803541194952954093840630559431348933982897639064411230100499829783265096385631634968937595960005692562853727889903222984322345723111316399331237113212654735681037092868496138327480827608763971506351149495374007684992291345083114796283240257029776058767876620283425127214567675240725353181497530182373573044293663475732876305684307586568659745778575979212289674208398425533322299174595452273825748067747215737761385397105359491087959121913862433209459535715678792165888826875998735864799163932813764455681425184989161265236690729734060665267991439770303007788316884559990482976237287241304945985555497594804490233093662281599333035526081927747306743816851373989832448054728679561464654826655845618519402755683659701207968542786957135937135140621527215178766730078430976450752248064716958982089496405468819490205712217008525024776257043647129414533687360160840012345365120988475349491763227739128858569450951109292705465245800960534062646003855558255794252052412720613879195148086584148040487537037168490239441525975341114565739702743284246814817550287881066753078518445602399352341082565922986021332435942339420532207872974568879214399390336062992534088953393161058949549785190842361121936403273311387871658560380076961619185142143725306547263427623581238139898601085484653432200871295468367942340080801712720650174432462355307458842798821927596614071752833470076215242460907314929692875651745275897103130073350845796685734313873272535345800574229522525263326944920237827727559981654238462450272000367198831179595109318610039214270137140216620462762939104039639478733230413041392618967426428984092166028241185895491042740425879437189061360783718829915812268452491421178751407401104627631779453267460374398435815778059693896457089786813590677441279912052638509401135823258685272161594305444700027760803924112271551260018285312107919161530404623095548846830759359687106753775342540165017210600269821742223769477960062871954296826148901745703850234832831530881683258421226349912817821955145169804491727541904929462866795675725080723896891082084478183479251297109339987802954146495911347151962344926602924576645680980221885045653968183105922618330552222133724169207570631658414468666401196937438212039570625572947831853504303702456731475799856236938858138321868904722939442942314921)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [374779844185467209630336029,25151356648454109460826506562880542,1388516236492709266056046601073525026341977,9006469462597277129992961671120192,4558067285122499907,2416720115655295435849331295609,295008893182348863132583290,16949894952824680943031769307264198510180484481,90258610061329136108663959090196724337133103236558,3404994012745975249,20771693327046291413852403729581528,92085710267913849753661977166262552781605110171100,6204281347958740506917591671233999160144905030182128993791]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1895070102101293244613788767842763610836483341784927255054079866920643294696444733883144286149360684277641258985365961650238826197999851661922160013809477361076729929855486801000452688263990859185990136224193082744677209638098600729132069251985013371982633888756490308727253563867525719592480922278365445680957453500535562265403848682563214630658007421059770881154346337753045436396162960291458007024875994719702510623730445655284316364368844651386607566891504715354391526372525216331793447331368785006682799815723574522715699749274102955000955292197362092711683026685264926727392954422310696795505418992092550566182120180155784690964941094264891536643281523994462958211924886986415188411250511889940653887671875774192312591941406747615277629810645842679678363342128665320308998700499974314214908989000742721975752312577724467667375076689533943920153757436154697273415875290697320373000811733665283072804443149230746957847709183384514701721763377978725014478979473536988162758353948616099420643058815762998540858106295840089467443475144461170085503491304880651382898456326101194038863914777522850923539043874128816720220236029176546061613210088159103304551402515212481867897529748270770069193301342728796373763421137195167964375659674006621542679200937345259188713827820114096538444447270398962396965033699366835352533384445768821497194800574486965816852112253998032101376282041513625651749118722609411767630901762473058293769949055973909284155510702498793374029394588354164323833259676677974301990876505262370597540961196275028134282887970538646791844560339888228162872377376413461101385863584733486092208436808451771566306373739634708326778558801632487577314975974485629309717013648958860195359358911630482898593195409048261634446940651078224111596304530091922386983204672821373164962076697859396389143344294713665441073274366421198853713965656322463132734251924854550939934973009654058029395964777050751212107288005694030610454033167882503526339415587492634927050177734944336279221280281601745834758979531288973620584485710666069649988069138840014959560974308291436156663907829095893200377871330496137004911471217063122541519336401217126076978679493857113426486151497570261366722162245940831353069338926844242460615748164262814736611091335572381766444693741023919743732870350910485345653697153086821085849002290854732936816186055483757436494446339813589761272170634500651009231519793840543960059248364578645455353034008175196638970296558264547524192722025387711888991089136408591323096388427659337151136479047346564563898836187956477162193804053934279342505756411380043093981586181926528442469109536122126277882145217940229243642368148995632244309414698671000232565365228207680024198547034910485207572361473246966955189109079657482516263156212827860418674958568639123550353537622819708850817483412)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11017896736002091810139643442456591723632936452,90258610061329136108663959090787182279277417482143,137392171805840876402956513918774303435077469489095,739398534202276672785028250537137074455389087323801590,1107557739313975331742813753929425468009404697348229119]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 127206653110430414527855406605412190610458776359213841286643262044239106765277927395610328061283010410040429608409680216183206000098252171807243282287448622192679463142634357029092344381016900412227303634056766356772870578036017552243260643442229331907403379085745661661351525236892738578030398239200741333150661069605417836083039364863974822527273288162599527683637478990409942749904420596033029306506210452355014775020118532683247557468918859682465897578128822678184171390606564432251700789749555299992557191473485383532020007426699163582819045145333727225439337122686336131051343478685602772106045810939445553595663184259416908114272282445065039475042238232782267754841476224295155003775120302341413811665445270656512895981808278346549302596426123893084806884278794075167385018764613958726177808411185229261529846238631460287304528798343413374796266950787338930065922484006229321073309225514301642234917347430027824355675770857564433965399637781798402184265851770011459452808633413760680438064777155083445278700785850286715358506795898018666151657476219042366102317193987416438226429884269008281801040613924879832583796572058082506305069688376229002884780760767603533485593418536056163737158476516331130099605847525308445197332430741092347515921892357030636964295227087630822462544067443529183804585395382655868161067730208524481998938026772420554574513555013761501801292726212524644776617282467333776189933464691290448602903028508359996302973260539036624714872543067702979795125926527092616600716482142288575153125041247263979086993932232119950367676286593376659674948932322472771270140974186242446256662254028848764888359082984978556468505055322727574875403498424646871358629202873378027739243107015948793389879139175221676510654315758333251757755522503224217371926748807968066057791981293256948551812470089244216745497258930269481139830779467384778135725866964873774436515799751797265358401575860707762112841158220234459499729101826268781877396401581567000355913206916526416308037649082050287238618979232356077058763399376700584305627476092457956114642597059897922335773735264741048325540103291128761740954217630691428655618073297977662505805935669750138166357066323671506537203006215769575624995999851477600790280924266447423165692698842106816208204900889241524598729382147356177315264233430095226608117328289819130201161096582242559363684867477073326898035293994558133804899849900613645626221580597337345042356935412707780561700208000213841172498148714893970422876923334611766075877771494374504561364188719831483647130490282805114095461735779257153749839346600546669606324612838348250137501683018477126553434045410380845347197023866699999471900849677018020174108271167337556712754175183340573533960962512696)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2535607094258377719380438403212,120899075936034176599935327,120899075990083970003454304,164179455280335125478202751910723602789,2535592586705838553247386487148,42186763145485003156774102725616961160787592178173062793966266988027070835,609138569202037,101554786866472840134740342,3369077396246776183,30992789678531565876379086517946745,99601336698,295010370038993982719674747,229723062631014259792529790,766340952314025494061880882199237943797020040981531011,766340952046383873938465028128989857332469770918709636,766340952314025494062124360270343108781779784228030853,89161502600546213366565001346186986321688749033862,93547211888903223691745352772877892233268671957383,93547211888903223691685906262812112309912463100296,730416875890124949098886524248288944230975727331068297,730414683593040239758094297360891363292554978963376523,11151701211846303909005291902389211936892799372,89161502600546213366564990460099225639028796574093,89161368747056414252635046252206607556186980895118,89161368747056414252635046243057022495627043293583,5983575046925992906785967615010288036456004629914203343248,766338759793857096857439395892269287854331577223760273,89161368747056414252635046252206643593780092881298,190087230197331446640711950599826655635,6253327191578136832137530543487646215192968375575027534231,1355845140690974540594698501302446861044122,1862194608564346372147537093860866489567650,730414683369994670164462900436579293994014590406379940,309517775202462680950524325,309517479982376745077557670,2720497454436796843,930964861716930720564104907504117656496488217524849075,169496124072522344049376725302693579195,309520579431865049446631869,3723874771756449871246980303295,170161873885478352181023139169133578689,229719520333741153487636930,1897368297227240908944098334624044409857604199118147983245781330231940793777408452,19798018802064361204399836962638279,745384845310268249427091464508012184594106994079451592,730416875890097726509532760011721095514604953387551177,5983557086166996337987280080376457578760312895635419187659,3783299521305122776637540649422,4053664119340812752,730409932775891593401447997395655047891252753581623762,730409932775891593401447997414997861005086820376922580,730409932775886145560020376245218540151335070242589142,766336932381559875373358569373762865924568398479378906,3909388382436477404,3909388385120831967,3909460959330716129,93546988745327657062738100485294454808677415012834,89161948615450183573171649129907062189033473853923,766336932381559879362746685224284498871558594565655012,24795396734090349038055,24795396734103234202090,3441027209422129644,4629977526081440239,4017487967631133170,766339125169250096029313154781575806557644609108724211,4305718348078336502,4305896475406322168,4305718350764526075,4017487970317322750,4053730089504819711]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 534521574221601183549652434585774672676571517093787942176671023824285956766423930484910521242915596245710864543142676509050965790541777872781186913688628033299136949291739742409942318365413170497650658648935927520699231693572792122348710400269771533425380030403080956330900235918540884626539829450495524474971649022334185516646823523551959330279605960705631160194024062087136104423476037393399444835940284264515341424803895552896263588532844170265193496777237331063593871172795483497599825925372768400426988168498471744558189426132047993259295535145941203960454276175943989423848642932755653156290087055332877312604617566545485786013154883122219518017190286704814214274247611361256498857984920402053459919633568131405329430151188534061365974367579337325791967889147315546451662912749733690530276807504938908865839926207558031311356495373886040021542130072946091083396677593687006878568880566587579183526835808610693024007463164217963022725254255721194753509114118635962969808294822942953132271179763286389082105747973763827223445496968663295750022452263737889023767805050117024499983024340425306076827547713263028302328716976468265155546100470910010743415288045869377273188055592869581535311551892191357712915066811099173809890596618357113811877509402820193474354342058061141291463009102492963547460267237209163970841113105386547713662278649970527449206545893812058980301687314244417790227037574193609851749395762480060865959870463321828974462666375992560231834228491148376485359071561137563485933532163404313348267951168990922741435247864365527339812430323430853355046320694483803835572921128412399009426631562621220272414077350152169687169942587426595942909986124960680024264230545656444701842836767261304947318374064877597989757311429820633722480707614329524012773014587338278561091101666033433911932155040471000614737147757748081064497208300399124532167579219294369856529363126913590956684518959233521582818191332699148319732373991657823410216589382561312414249859071640413960746312803175980718733559848986747613148270615917703388765333313348377707856335046498862043711728393161933810978010297785751143312807868218407042688986586606917677751608452656637777411631913755367168991893859827368069924635615498421700864868333028631573986879193049494651957957544253132779972552713386331453775952485071525723216861447210290388413005148773740229445314787576678098687501520794598909813451971384620388150364576759893806929808823097662337505788530355599893832655817398333972310350941781518121716990008215847102809290545295214459214368014209815296900532207727182028144627912184621146558702502637509169375367573464930520740398577295322041063576939152194210421552891980148628416140850480919772031540790164107183882299975676472913142550815037307851072210028303055047556381860440569336131067213730856940644032976338901745819613227501402576113047247150709029873976581852163229867406232956896016388176776977998364783857934302853657708080023404913206162232270627699951038891976665275376170485242281623093755934873914934873523990205140995321162522856785020)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [4017487970315487745,1822462948319612202672417622533,4629977526082488840,309513052187373504032688649,766339125169337208315244915028222430457147141770856970,748378000529663022233681492331480427115802688050055692,393664624675341,3441027207812303376,3441027207811516947,3441027209423047188,551988661930518,3440877673156921881,3441027207812041244,302259497161586142177217053,766336932649185157292568371555898112861334787138144798,766339125169337210309817273521733985608963817097546271,89161502600546212960797956142999254599975174031904,268409573888082164520536609,309517775202462693835426338,93546988816108383711272788718354860999138580777507,93546988816108383224286978259485728865075623512612,4629964325499456039,4629964329795471914,3909460959331109420,3909566512447375918,2900529283440003633,3909388385120897588,3441027206738299446,3441027204590291513,3440890865148447292,3080589700819733054,3188689286016158273,3188794839132424772,3441027209422654023,3188794843964328522,4305718350762691147,35272498801250775026252,287752387290181791840160333,287752387290181798282611278,229721881805248148834568783,4305931677227502160,4630226034770266705,4305958048057805395,4305687561752758870,4305861302038252119,309517332408529725697313368,4305896475406649946,288967806904016967266978397,4305953672291437150,4305953663701502559,22433961159135534762594,309517775202445088764480099,309520136601859309996362340,309520136673969689182358117,309517479982482315373726310,24795432762900789840489,30845982844473566055019,223676071791196132978903662,281709233787411594732620401,730416875890059608901938078210716489311091356024588914,730414683369994670165193294985038795614781534054009459,2900654627765570165,2900637035579525751,2900637044169460345,3981597729209862778,2900458905568955005,2900529283439938176,2900529274313132675,3188794843964263045,3188867424616598151,3188920201175386761,3188867424617253515,3188867424616663692,4269924866682538637,3981597727599250062,3405097392878209679,2792555040958532241,3945494137751423635,2792359320372529814,2792555033442273944,230923574609438721526712989,230923574609438719379229346,4197796888599218852,4197796888599612070,3765451322224036520,4197796886451735210,4089701713528900267,34536394497730003782318,19311171596151813776082063695727281,3711282790689393330,309521907705524752689810099,2535586532924921348221964864183,309520136673969680592423608,309520136673916904034290361,309519841453954130643536570,287759176700890805498825403,295012731618552189046377148,730409932775891593400961100722923636404571629234834110,89161502600546212960708777312063742249644623547071,285332469507516692287605440,228505427822304283288062661,3441165780369033926,3404862071350643401,3404862067592547020,3404994014356589263,3404994012745976530,3404994008987880149,3404862071351167704,3404848873453013723,3332927624226491101,3333000207026637535,223676071791196135663258338,3333035391398726372,223676071791072987676592871,27303361114261061028587,4197832090420267756,3675377153470024429,262366420385347147490118384,310712679784986916157442805,230914424916282972291713786,4629964329794423548,4269685155697150718,4197618765568101121,4197618765568035588,4629977527156755207,4629946733313411850,4629977523935005453,4629977523933956880,4629977526083013395,4197618762883681046,10884054153185812926182521236089747251248646938,3440890867295931164,230923574609438721527237409,3440890867296455460,3441027209422916389,3440868874915892008,3440877673156397867,3441156979443845932,3441027206737775406,551988664093488,552013628590897,551988125059891,4522135245129927476,552013626428213,552013628656438,552017923623735,2900637044169395001,2900637035579460411,3981454775249947453,3981632903649839935,265987294922175630145375040,3981663682459224898,3981663689975417668,2792555040958466885,3981393199377566535,3981454772028721994,4305817321573141323,34535385691398438570830,24795432762900790102865,2720497445846862675,2720497454437583701,3945494161643096918,3333000207026309976,3333035391398398810,3008628865952598877,3333000191993924447,3333035376366013280,3044800599483173730,22286315170952791149411,499205662722917,4197601170697636712,4269898481625090921,3981663689977645931,3981632896133647213,3981663682461059951,4017692479478254449,4017692487531318131,4017564948745898868,4017692487533153142,4017692476793899896,4017692487533480826,4629973125888494461,4629973128036502400,2756535063924132737,3765464516363570051,3765460118317058949,3765328176921725831,30846685441210545359752,4305962468384459657,4269924875272473482,4197726519855041420,4197726519855434638,4197726517707557776,3044800612368337810,4305962474826910611,3711405951026449300,3711405951025925013,2720363305428274072,2720497454437583770,4269658764196858781,3404994014357113760,516831403199393,2612397857966017443,2612402256549464997,4269863276580850599,4269863276582685609,4305808519037668266,3080829420392893355,3333031001673386924,3441117392730278829,730409932775891593401447700286412051863982502868569009,30506952683683298844723240940555187,3404994012745976758,32911261507815740492728,25476598186909184560250471853771706,49016980842906451420321071060135099565097706574358230632123325,3404994014356589503,19310735835213356224248912769665986,89161368747057079272459395360711275684840925449157,5983575042541086467029522441452409222659386732909570182086,766336931801691485593426148621405765993787746732100553,93546988745323667756157933924064651037331248008140,89161368747056414252635046241433528844562031594449,4017692487533480915,4521897732362554324,93546988745323667756157933924064651037331248008151,3404862071350643673,32026574447600938798043,6277832145319456649981348632109260495550354111411742723038,3981663689977646048,5983518169300059108404437296322911318766516863106309573607,5983518169300059108404437296243680731759767402124449565675,93546988848775490448706980316913072307064577870829,28272842533394098585941084821897285712325844074557291631569964450181958640,27586226269962689858565979924745202,26947370197624339310422102862390677865955131195336569532575931723106110451,942933098223402254382926973892771592694171205027580916,766336931801691485593426148621405766282057705302412280,3404862071350643707,730409932775891593401447997393237047002729638976703486,29518267666326738586623]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 32138196049370885306792011327021821161168322811318431139082228332931750213564975394444856407365703533751756672990167534861452404817017512029626885680541444244588528261288921439232360756765181455677702784556995751842781899284501158042647534343769599920814642263635888084413433189801062951833815419077169455715234279265613388237540623823627027970850592619193764067066954705521020242291762362992237921971135386902815090022687669439624958221367799743727667403571789931954434777574069267101795528462878231372596216180204127210145214687692459550738910859520722974090335416655284238574778747711936245535625054987304140952634968607517522269730528476368706641064007656437554986707366136641187496633120317520965081113319785070553980564037735497429938479933273980341195961520136631405202063825695239119190705963264132527320395928490296970237038983112793906150453484844164554392546530119004848100357961192143071301050700808633597649889330434231550383158839348832730114941083669239871467633427602701617353376769124015515641107866775114689001431443302726917512823446890065581787154129352573502348781700789009881867603166154702040652345180159935699428892520857580031232679726854542275069496124783076612715658793176498221069085724931840483598822424532847077942796944207418950199147490330675576920351918342880009276881217484852580685604632648694434140943576816831629478134950286480239398435287708257308624716245087470546095697429310822576919474579617090574837388198583325131595091760407046593573849742851597650385891078620685092199497143390174853711601732146621828718183473890910897041642914719649773948041763383790605956409333208763202951723125607379266602672868635765126925644376927312781928379544577722056077079096027518312608965871203294818295742374845475446061463864609562509150557931475834645657981012071156561894426140715531118669540747279120676723042636637819844318797359447574485124282769939755300336796643058076468583971322385933392062568336500054966660676258862110946277040957438786749412798909723793267112156573037548465830125593290278696292597966284611598875960483637203048467900175204842253741562169392684875880008554128727670848081035763102778221763402808285745913105578084654870629932548973310723495254232122493408267620429750594585568509278317686758807720706162001251981341850129853256922010105808792559450954753147108090328898381817068405860141289784193529330245049554341129439769171274740301028724348095241913457417132454503252301818015999162715164945429167764663981264297705302157421704634949975625391014591347227426360083700081456324822548728868864281559953467642696537878646924424273826184848780320539925285447166730586442215337534083906998647248414545238275314760037985262697212023825049854546017786387074452168560161973589698751633326266072189204104368250868701908862646071344502438002140001958856189204839049273832269650932304631476639112663410011073879658247820634894838624565714078154658513141673421712277915888463956210335201230345118019396575910790489646443834132390791564878936526689307089771031346249615806856736098090759795440750693232804891938565925052144717540555054629130101492068938873532587209145051947073317738526221328586803577558404976011911724004148443275916768774709530925420454216546747915279452400967855548259872668868228436413537860124132806346775903811696990494175822761051512950877906949449229798932845669327863123236854109926646142876629207399691019371847264311933079021284613967373791195933081124579978330486437057573806376406372997822445618597665881800137766628289804589688597774887262047431773988442355117585702197311856225769602967627493745891769288236256772858460619731749090434003087660477235344852022024675678119009092891701482308797457810851124673102823728296365053)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [730409932775886145557586298896876015950833211526761479,2535523666421118062492677786635,19148892524370049631392208384969742,2535588959040701918089651309586,730409933043609426138309201381318011350228274418437145,69061662046190184176186534332720804247767702457370,2535585328722621186348775066653,42186763145485003058679409178313307243900326483362325549403497079902194719,3404862067592547360,2535588959633159713592530455585,6277850113386362933186321041800134637211711203359104846889,229723061982438738307533866,206045836355585378224356339145839987755,5983569056230379959663797145119297163218966231345712221231,1862171343747461118648444225442476274469938,930964861493596565605001497168629137781083881967733811,170160575613172756316586207272130989112,309520136673901510871501881,1897363773435850376638514152379216858531489744311378237324589564410230854487264315,19797929663123696977594531801910334,2900529283439938626,3763566225299181200210796923972,3050483746679162979427009875015,30992789678531565786320299386195018,939937017948900953885133952412484074417658529942752335,25962752079892577376419072032885840,2416720115655295442445059116113,253896560878414829542329427,3763566225299181200211601443926,93546988761663204516946733670289172804531915738209,115168234701,2535565978825056846473212087504,89161502600542223572612776147447418554164571950289,10883956145880909586420671148082632729369136366,642521572183222312864880513917073539648766,206049730578229280672846980363557883164,280462239045056496044451881879451570195143888959239173766246309724969451277597,5983518169300059108404437539157181061903412960373037223200,1328607927963978220998617083497366405664039,267190907484909716280069416,3723878398533872699535383088426,6277850113386362933186988982123147936038196068083473206571,89161368779737478776668880686895909593661718809918,344689337990656489525633970714410842228370930156358060847244382854393367514439,3289473901077189770427389091539390622109072232906208372378610025811294,1822441183670110169463532768628,10883956145880909873623971843342589904777268598,5983518171493248418925028977705853628223416605725678259578,4522095628886199683,2535569614458574141591336668548,5068891271607975353050641928595473060342653556040412606788747930783109,11196302697590336795271929189808714518797110664,89161368747056411494227340150857531850226035215753,108808341820198209905675658,14005532277671593440627958146633212323527576974,154865366161579200798224777933210766737,262367748839148635733118354,2535486183817751905401205378452,34387469458659610217878,2535562358689038393856700075416,374782205260624452956704172,281703477538549664532286902,6277832145319456649981347334035045861843447013972032507320,730409932775886121631401066865399933224320262936088007,208709727993247201168622592194142784971,51428000976364453137541382558004885094967600195661267762826700,51428000934456988921275907688292687839507902953758871478226383,421298183655071653243092235782493698781248742473166443209147960785,730409932775886121631401066866610777775534535546392036,29046718226213709979128291342667241,730409932775886145557586298889621280225272772116237805,730409932775886121631401066865399932629825320913882610,2535523668783165995058103537139,15543159545207582592277086757173006840451555604786638300916514991999024244634741001727]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 890567802215667428894592798850526461865195065137829542621621589275767799501953684806885505533389272199416645146185567678828206754325729862995919511223276400559679307425336926935707961317411804740907252237807287115987347994191764968001253922620278822438484321543949980916635733876385896647614500030580542737325048238755619550640787899021864506820397371095247852273561751372109252037695201245133756022473637199304511046372398435978343947691845311102962228374423146093406966865139234998576425504915164906278565560153731052606389220487323306643816246720465001676073610401495639973679817923294606935046955957599847608987186650317308313572816396811261000185924295029682422946803926968500894124785397586064444040070550050787681619637660461720329022118464406214396312594907918631620117509425595752016718153919492598394523642519911007858760719319281428790055971702820666995352097124354443816975889881022844528411849264781062463690519833778252148571634981610810701715623674578968449322189552958090385606566940509284734387479494375473152882498879575106489039364487985960909984379642979193006558190732614310164332351958513644289726611522839819630581895875097614267739992449844121158082984214522021719225657383305919841995608236066494642493378858094381089756932343189865072770724519129666171702623683625609583261789483344333823794517511793481726721903404922313867715404674194927900087642672703399980616869927128511086047902196657778656375651790465911546102940669440970224464281028509233680256701739689075943758415746466549491902767406296149809870958877716901283439259342035058708462156385915791833512296151120674294188208327587193153791564405231424842504319806285131646705219861330071484175113138186423519744282794631178556219048091926120198167626829242492886964272317069722780639667309631326067566511199272569360523775088403613403964594047069770823104992959578623165646347571651370563466758784473798028463272317418920898831976151754496993529272869498362748708933685902777498177035681664107928740870481771908614494117460520071414301257525047304151720038772281382210529395529741175518483408485560871877280400809069238707828493077529528136351138238665585589748965588771912754423665465180541400554411396092053491499881804913728609302998505517648827669856211920539371005943458474853918749337800384683881478344746971022982955400391978270961309826855550340819931589427994320072645953969494564768913348707472357292365812740747515148707069038589043666439415662524154192083718235750596083496472105975606181842311375437564543788486986338716297124714295812749492450043947710647913040799169898089032511387098730051905511566705695209118284054346306139320785298769894981575636101126028794114176822612912589727423884856856561169866657987568161184622410322961281894499629544653519999393996720855632819194796286453171702593117872077131041524108826380166855734717296760127958547150587402580304638303592171221220032989489058867550720072240120866606176145336105639379862989701854868546402820445511186444620472570294758835660135765488845732783871198965621513863105550476244823209834907016647655807082335251051902574460274980958025075156080924157)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277832145319456649981347009506585052783059332204612963895,170160575613152197788638419115398024795,766336932649168817755726047072192369955451160551640717,15543204031986928118541572625697243525578441652721626215616189381069468926165776223930,280462238964166782412833526432948698969195244966054398534271220005300842942208,170160494612290982733039075445945356035,766336931801691485590505471709570988474281992609746705,29665697277200490483605,6277850113386362933186988982123147936037907729949007957910,2535562359130607268531559878552,2178960665562047218889392017306,1328607927963978220998617083506162498686901,2535586537648440792181858521014,32616077573839368638391,3109852876785516261938761748408,3050406367014830200567182577593,4278475537019274897607071059898,231611126074004375616779969214891716333933039309049375283446236847395688042474,46773449806562797548835063150554871227122862673899,85080409565421719069226891874026016749,766339125169337208315244905075136009617584217341710318,20771366469761225126838818269319151,2290135967883239085072156554858365048882650654454913690519085439584578751081369599]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 12933605418990307008666491565517180678676097281481138968617373209688781612508731048974122029305401442019296691351563513785375476566730636929808155510815860762297810815325897611713505173249927714367651787135523619557714641497794815903827848447669529764498348988419887239382964659265320342220909506631110619931908622505748809347685994840639901669519973637823874324054070730249850095071836389476447711367416316869172625573564685341180261217825689815973209146440417712715086365043940874165792055371996692733388189520056672537801192449179820812982771985123029404667674455054734931543870467398486506275074597045443212865462767626520981898844192695348735855882828885492843415625474991295102779471410277334008877331612527663965784601203727060506545539030278746905665508070596198689708488578625142911559553608357968496398229350700916181018991203498220233561192449292198283316898234174523543753728539198219936671316948118963701042696442258745605382475217033998881626712850891779377888188377041770989882234816285333359699030963248078619474213678276107825125127299643073108161230741159354456238835095244749404739579951958549308185594192740475106981042172546082533887483910207928878009735383110415458665682106055247960824931285864069017124066180970583402323686919310173259762661432927500010944378206832483340108941743783995992627876861619141753327882725335004636111364846229580463033422809086894462767103314018716062038853872945712522463929508992811868982227110834730258136463724268853534176883246350591131753875025331924907650751660396100911030765811658376290281856138755770115104145785150260989545136598720642318629953471243477496759216197977924594806380961096143274850146660576607831550218711302014954648791548044575124050711291430679390706292777521133255591310567246585095466202966741867385981192437904280916312708220115457425756276455238097332464828840092500954145443756019144959414973141860699933617211562833080650414083535297507589816130051333706359306100536560836184296674270569182623619997908811712275828316359170170337012806533975763816544494437078935773928952056856649290443619079955567407295009319173525554525012267184839331665610721080387021479820450389767465649347185712615835591626951075634435486773300108022645518795036149405180225635596647623614562372305934375917841220715604883066103142566285996695360797880178339897673323088931402419309170314155915576160287350827163620986289764431664490763268447411775545456707692062796081224191747553493222652138888919087695953679925472045899850747384389550950822622865609157356744900592275177554709867346452094885251769853501653025532737808127287204707458599665832113036264735083064201977807149862691655116369902938738478927307793675061841555163299293495134242669994390619566457440755067505311082717709889678272523159158734859228712260497788178346144850176313521444496835882477539484568801731489327819153002583102732649148)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [279557613266996958626972235700484014756182940730387629481172955487171978874880,6277832145319456649981347983072153166889795293064083689473,49016980842906084216049147008082791412117175182744451151712261,295012731618481803659202566,5983518169300059108404436890555879419961123218002329620492,49016980842906084216049147007433764210744685757458360646389774,3289473901077189770427388823892332625583030437807268258187067903594512,20771544757311301427809017472176149,9574297667064659878285155727265819,28272842531748594028619878779742327417473059377853024790154605133076254751,2357267555795653296298357346337,46493452897151321438105467145695159389212870957726781540780351587905064996,628631757877543614187414276887904146638286374929366720523421863978,696965418741909699177306970215297899221037,3119763651097492908273139470382,1747775317402302949560148850773945526767673,6130712573396331325026786635624611314406280676625039118395,295012731618618142562111548,25962752021863400093087530717990973,5983518169300059108404436890129978473699730196340476366917,730409932775886121631401037139120592942462709315555399,212691976354326668738158339175711461450,4313993013851167453788620288573549394623628041704393312107735842443345,30507051718885703715301507660009556,766336931801691486258445794705937621586047964508213333,730409932775891593398527023345561873973992151806005334,730409932775891593398527023368536334487105565447049304,8386483153284754479803759849975230108548640814388684017759,730411394679051228232411143915363855812722897548365923,2079918208715157811499677667430,730409932775886121631400977717999298116548796766638184,25151386377154547522457341328347241,730409932775891593400961100720505635516048514629914732,41634785238561183112843691569744337465982882825502061802725614783103389817,2079918208715662214657943163021,49016980842906084216049150996497123796517929846380703368761532,401547107065086641897874644963304437992532956919663606273430933737,5983575042541086467032182357787405462478997345021845197035,1328619228268290530752143922775737203052781,89161368747056411331958128369553723268695700951282,222464046450125795955003636,131787672507960654454935797,262365977663489378460881142,17768876518576696702124718902104314,3060342537476944929570284130555,25962752021863695313032711385403644,730409932775886121631401027241647269517264014722093310,1676988607523698393455331857067281700606211,730409932775886145557586298898085532192385377252561158,3289473901077189878181348076122232007273249467437230546410575162659154,1808407401750051889565692522092431261592517901523394057166225491483467480482861409,6277850113386362933186321041800151569404219408669221998947,51428000988337074550556139263929471220391871226324847053132148,3289473901077189878181348076122232007435548358347848615923539352899994,6277850113386362933186321041800151569404201378873254760860,3451274720502346980372429365229834246870438666891808242785981832253864,21371255178256455886653001771297968269817632431483716359791951850059582451456670585263,49016980842906085821708263100771572999733791653033068909711825,401547107065086655051434091322850035129339031386949361158817993195,14018458007012054162793519848246448535891627114366714264417071650946176574784749146158927467926007,10569349518389892288438420655818469916689653211502781157887]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 13963267985749643827809326063434998279841268403053873575971776840188829371011096906597261541402778210401945679258614855774965298866229504976546445500355906901714507595329769894027368364723284689324155628808754003620698068485293048395155341649429387475120052042445279652727695488370374494068654544878139084971719281710241472717792327212369568486474765714846003755282931433890332215302830400764097353211941624032043477657455758520549707880899965048518708207903336692378801642104796679569665839981857595573449376136260886086547861896304788028736562200930322951587795182348843544770890069075165734790719875274215230913390482912848243041752841120149925849823064300992693449808629883048269548585381553817303943713036391786095624499702400146433883428298593775165283527914434293729580422181385731384281442972016654304589983471986016340366232743650102192050287654887919134821113419774100887877085415177046994884210794359338634745734201206776291436721300682938177063723494274784876552109028278948566192270481962790857554531809555541261030366420996130940923732530902747522210779135795403449134767077235352671572344832218452245011953961564999651499001603377614300681449245188720608678367530987883512147986760399039341877730391119900742773664481628032145187643619742403816067772723914067711079043273533529291593221257537890181925222380964912657823789932955685390196575255412049294699368836906201363052040607723907608152107801758104887479884609587358436350011159423943204863877369594135615748416043830296981316161450626929283973316739140987207190512773992059480199081401226834008653972666239621971861319735228878392592802019131341228031341328013227563808902102456376974452569431333680485946243361211723078656233215120813462880000622664803959102321838285220652180579436390231775393805052534171373063251221935227996869865107351724023769090836167875274138590757964682696881370232102010253795950866599941407275881225302965233179573927986760517491460907701272265084750732573961554318567466757287216280397910301306636361764624084163712438058398958373982557885287326444223498786309187033550305026134720331938792740416108099670147666589633042750662834805807296428688158438379887869054516871559759048996630470202774679146978538439543673146267741714096620807859605907847756123846128784138612031167852263596848890897447973856250616791338064274002146087703086537882738389670522540494458961451239259283800732630193371577798267456621978458238601491234748302927419996053775612015436506114713934091147401163127894865508681221479914986883738265859439732952921665888740190418714469846322115024060983369531424206033026479207912471691428656331931501529566116913669652368107106584483749532619334222864111091189988671844127085577109654072699776566123143232360978799104994130799476409383439561029186902938978349845111097860711897922162047452463923271971358906604203622996573508855427630765855883016962476201383411901464301015897361671521197902238952679824795172299040827383757388561785581851681836179935478380)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [115098963622114290957009255160314224250896265269762,3289473901077189770427389091517609890547320052154034741830446455083808,49016980842906084216049149002330403523854968078780461537448836,696982703330798934585419080196375429764003,696982703006072368314323423970137694262180,5983518169300059108404436890555878211035141473784153658343,3289473901077189770427388823892332624284956223173561351054448116257769,6277850113386362933186321041800151569404291466263259927532,10883956145880909942948614044404749209428710386,691532202230152467729167702220253923628019,68463436490493846029255085895156421620,4327472987184742773686684591640661562801106356239730132027272961348606,6277832150069738499058555022912569858183309210525451047935]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1022162003576433327190782481786500152398037305625411431370855237924353138540272353516207780257302871860109169483748932056183868937057489259438032889747224421202012608812587717014175552005362660898400385221915502456855966410222495471680266602154115209819844751002818136184402312501541347679820692625712887601303644222649214257473286942236736763963635917750044443831904576391938779800732061964067156639106448898001812574007174220197035777975237586876630756209176596467837709671004051203437790076965836549468415981986948886534072036633608450487199720032509217379742780018308374346090675640717421085401097684994418806909327726695249444174703861251161352588775008197867799794907329697300698039433928912390793181829175321024690569192053675846924727141895596668539570980658428521195432783271309236096799922654591903918673304400432982819506759223133240512986050740129152081468355811336250100718663146799282892672416417833524797612200140113801674406937746090620254385555595474042155148079070876684094269001019550994088504166047833244306418506014880256348089296344127699362383237117568744673591447679782461519536715717200914823174694871814554969128726629554612155162160040356229084251895625014239360501182768894490042955647265256958935002878270652339714468098354692505154541518896829095665707442017416221280930002602043025772702137003302256689781204937553912563897108320559925546245472870380843440561105201675800746125449065529880386122588204077180206557748731246312124561396892692788102759075346340412013780170069783854062963967762127170142643306920343209514705929563905557787382301521222070990275243530963059835549085271886070832334530394190693079913451732244031071394692950672452971493207730703875022531082373934089099359927239244679494176202938118167872334785449276421850576153028037276425165796987468719818584104022703548806028553729535398654586937293704619372594467095072182421004715076420496806126857559448409600028574135006503854031344253163000071398763679249181528528011081739287427374358514002926008598381642036892660880121117872920392865777403837360579421833968659634571966393794566072597213988938016979161726718030162241828661468477847070338629154426370490025066230445528659172305149212108323761952794644437110627913336831135954282576719401922314005918196017015683716821862851268839517282119159148296287465666207077936357423667467224493179057669526048961983725187952138842920658014723448390648477510585010072955562387363266732163313754533627133943519111316056735264836619863653733286287896234508344056260158261457105258748146592658117654259898523133772838134555394884916660930854326046026949921086016255732107457664861100241183092340672842380979968413363757161471721227216148934177986511139838162845444425312458852543562225266046770928151393007242660936012768961731734976014255086240989)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [51428000934456988876560085074483335453574894039050922186658816,84415876716961412427884176114132702209,25475964284228668315065507451950110,229718043531108428878304325,103972638541730896039990354,2416744297419179578865778578515,2079954477524385418884112405591,730409932775886121631400799423194780535287022669943899,262364207046274271395108001,730409932775886122960710370546048931851201124183725218,49016980842906451420125047811563788157688938404617502872982844,1328607927963978220998616993275838129395176,4327472987184742773685953796111611368694946048711417998766778530813424,730409932775886121631401047052307591397937869770085874,31073919300012798323253779356964339,1709659700647402259153704159668426920416760,3387146614605051960187308070394,2832579700150223467455416325627,38873924899025532440710726364420335022070765895981843329003787153895740927]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 5301775928261119173288419271337679183410801753356164818534109224774223866745038812474721596557964351057534037142953533732914059767652263523254172991875990297261749549652815423611018592469119127745705784853528903788326465089390057069764462948236514734149062564663844023052931567067297693341970989667261723835393728135952309864819405854130291148815984083202085659736444206397733975963413265601980591998950294261077134895037541801618871923058495186821666182530434615093089644484400785357504453014418381204227925946020770727313528480049095484995192278180739800887514477084520647980722884420394873621401307951946313277758006057908209812225544358183277973659392874192758499604257307190534404563273462476293107332141373766410583034408777477404135387422462514894346553600753238159298669063965339288918277278447680685059793707492662099903300862344020524584196232551896782561488131447242187236373264565737279722200822866391541116023500058575189714921775434141666108996777261620049081249702378885552766249303045673558530796157905119728039146204956675041415044893772797213509319820604316153612070179121464684592275089794889570839949212205990816647419582585774997886315555988111294398767544174988728391121009360975540579718818063563009601380286074611963616645400847642116792514325385932562339901849978222700490558144739942209218156116606963465305597208353476404773918603670215456651033091003549678905683794330410971580192730480968562580638043719298422901482635506007073006538769825293781146755940355038601689646948935286364725768669988406341428956741687911642383022689979330144726703706296091902830898174296606463723733855848152557283831726370243154801567304719507261601864819452798732082522084617687671936092068849435838130449997929117879878498157828941050737321280892584423737033216093447745049493515421652674671830886503563589496371807919603087757326352094970513439281319709640281715088515033301430772242948189376301110380437829667115053605525264872923085320898336217842026286969400533683375869297766499026855749841196744704842908034934840159971782965548666809652987025452529749384354747892867215492700462169071195172085523889540800199189679411176397625115807519955770615049608402183915369273545226248501906079780298063345400447325448186149351389056053282240757611749042347811703465618232428890736655673901605969459718629181809748980210183089583567162368568786345147090611896332639734745017125589532092338863816568067055538221442275716754498029878383768317151065064510066139616690676673163715260848019743514448674928837797546776631858191407009251231550124784057718598821085331547244132977065172169649635442979540573781326998257211267420718416616135319176479041521581027151443887989512589126304014277822656039989002550075760371338244123572933397937895333738666972746615575873775856594161893646009073559775744903395685853583800507927618141904740058255602782897555887152286215786156981992896088)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [75109252228188723651690083224048457222,162184964318824298441115677722242340359,766336932381559875373358569373762865924572796525893130,162183666086173889083430041983551952400,103893620241,2416724951358573955940830991890,253896265712290735001064980,3070360906481564695563203171862,162183584956540310180495238436991424023,162183584956540310180495249432107701784,76536407876003711931794349085125331392323663444257618042705451,618758730533616377934484461792559962241001771754854534476878206515,730411029303674576574126283932167619535821006353356346,2416720115656250432082638689851,3289473901077214413088932256058768508262904044340322067082017699157601,9342823227051234366674114878555338299119055368796142196338,1328607927963978220998616939373382236788347,1328607927963978220998617047472967433213564,10883956145880909586420666425139609942583301757,8631745296089461936395841857660456592364856446947385300606,138853539502581658138936479778161789673741338171011,1328607927963978220998616867280603826771588,10883956145880909586420668196171085835884451461,10883956145880909586420668786611116937929709190,1328607927963978220998616975274635906930312,10883956145880909586420666425139623136722835082,10883956145880909586420665834807770786858686091,9024064154551129484135578696769411413574367643295539943052,9024064154551129484135578696769411413574367702670510020237,9024064154551129484135578696769411413573935297731312375438,2971284597203671494451135927951,9024064154551129484135578696769411412983639487372606723728,9024064154551129484135578696769408995132000258114257311377,8631745296089461936395841857660456591774416521400603793042,957898874409927592885298850029607781903745624331671188,957898874409927592885298850029607781849691433686947478,957898874409927592885298850029606896405975895628469912,8631745296089461936395841857660454173922777292142254380697,957898874409927592885298850029607781903745628626638491,162183584956540310180495223043828635292,1328607927963978220998616867245419454682781,10883956145880909586420668196279172226941343390,10883956145880909586420668196279277782205093535,10883956145880909586420668786611064161371575968,10883956145880909586420668786611130132069242529,138853539502581658138936479778161789638556966082213,421298183998377600102738809911866029760879895039198817356937582247,16949894958811237565788144504116079538553640619,16949894958811237565788144503917800208133412526,3050512758685062296700966065839,3289473901077189770427388823892314013227003836627076360921819860850354,1143474506311656321827129935423552200537826661977970356,49016980842906084216049150996253685357630123563846177674647223,76337109970737357964423310951756017800794659330779727648413371,138853539502581658138936479778161735615152646936253,3289473901077189770427389091523054409635445357814164951982020798338754,769330087154945174766986618248183009401964399040550595,7847107579166126840916368179917919551661304971122803889861,114738405511340448472306390675351933751452320552646,138853539513476677110515994982659041074439066113740,231611788749493454179506122116603620415314884961487726156286162812332149724878,63078301755334668463556623254827363002948371294127165319042778,730409933043609426138309201374062832254267528234030811,138853539502581658138936479778161789605571617248989,9318303304974539040705142549930693324281717270685412120290,10883956145880909586420661702160567152724039395,14005897079645253664139964477016235410660710116,49016980842906084216049133711664815905078072338985006056494823,62475699988737547020802180776733955788730169549544957548582641,7847107579166126840916368179442539695652992547150057330419,75734508204140236611095075167128071932210179557254739442685703,64283505288528911080786888130942827024295701778492139458418441,5082371244941550672954552193572306819577988617697143660328256646567690,401547107065086655051434091319524774530706869086582508509398456091,7847107579166126840916368179442546948912654238953159677725,49016980842906084216049150995929137035375820581852552180422431,3169355006294408417527798945568,42187652864864441283056043115450312568115012498830413535293388682741831462,766336931801691485590505471692638795101290994158425906,6277832146415984405731964045123656938412893927876756133683,51428000934456988921275907688292687847972744910346900705531702,3451274720502346980372429365229831587602784287498660755967865688839994,10883956145880909586420669376960959497047529276,89161368747057079272637661144368682504583503566653,89161368747057079272637680487181796338650298865470,89161368747056414252813313247741727362522863785791,89161368747057079272459397778711587744998029678400,28042365964653166319425,89161368747056411331958135626502373504872373704514,1125515574192134186768243056191880959766577571389396804,1125515574192134186768243056191880959478276826493507397,1125515574192134186768243056191878893442940571023726407,1143474506311656321827129935423552200249596285826258760,112546510030625405611270152779527679414361899554633,112546510030625405611270152779084903482608868546379,112546510030625405611270152779527679383573426231117,302259497017435767850227534,1125515574192134186768243056191880221878729855753672528,1125515574192134186768243056191880959766507202645219153,112546510030625405611270152779527679414359751808851,1143474506311656321827129935423551019657975568414955349,939939942290405457826411970801562875923444482832160599,939939942290405457826411970801562875923462075018205017,939939942290405457826411970797935212966841861721118555,939939942290405457826411970801562875923462078776366940,1143474506311656321827129935423551462541962924029531998,1143474506311656321827129935423549101070491113055213407,730416875310191219119814751153858547687913406390490976,1143474506311656321827129935423551461677252002754484066,89161368747057079272281130783029776772963295450979,229723061982396948007311204,89161368747057079272637658726367793981468898645861,1125515574192134186768243056191877860407258044779353958,1125515574192134186768243056191878746103175161970579304,766336931801691485590505471709570987681553898313504617,8729825010704878823330776067507027194160111111533174347626,8729825010704878823330776067507027194160111078543262111595,8337506152243211275591039228398072372950599915189314672493,8729825010704878823330776067507023566939389944931424294766,3109936311410168766678024247152,939939942290405457826411970801562875923451083660089201,9367343155705088588407848430989739627248543829501953333107,939939942290405457826411970801562875923455482511906676,374782205314667648484759413,5983518169300059108404437377462447207140066266069865486200,413466503845205005954570105,730409932775886121631400987611848352858112026576050042,89161368747057079272281130783029776772963295451003,372364058473490014717532028,730409932775886145557586298918636680703887740578453373,9220223585243866423112048126480175413834168740068815951743,730409932775886121631400987564694637902799095963998080,5983560076764320198571676902429947935688754021913414489985,3109933884407737360422433904515,89161368747057079272281130782292033016244600723332,9220223588897620516439305421989375405039307209747473520518,49016980842906084216049150995280010842321075218499742062237577,3545741970973353268924210730890,19392152682966056951115399513921419,49016980842906084216049147008244902092620787516234160812218253,730411394679051228232411143915356772064824816045021070,5983518169300059217298119566132172864398238001551457015695,3070237592653150582284733634448,20284063674113648869788077484562321,49016980842906084216049150330827885934991939792624780886038418,559520566470052960416905571194572477328286524742723260202710062995,18904463642770898426850956665149332,125620402954761767886160056092097697686,628631757877543614189019936000008907815797641747027824661549176727,19311151821751001351771730061252504,61873098222140425667473944990321078625098949899788278349682586,421298183655071652877493818997782662523498470294465683969027233691,3451274723113842044509262546355264577328254311331871787528655658178460,34125685213256464676144071740781740082541862406756002796899833159479089053,1143474506311656321827129935423549100494010563636909983,1143474506311656323159684256311162678184809346427148194,5983518169300059108404436890575685251663707558183076517800,93546988761663204516946733670289172804531915741097,4583592480522673851735290439247717799841784548108801320310980202747822,875220383127471,884016476149680,58145434444992562616241,58735730255351268267954,59326026065709973919667,58736342854866250913716,59326638665224956565429,107115239350,107117270967,3951620676003615913322891597753,108191340474,3991254102435333423181805803452,3832797777406804747994717902782,864225266849728,57998473091917868849090,475121130313705348586362820,106042021829,58293620997097221674950,4090301396164705704361229637576,4129915477421837873158001612746,4169529558678970041954773587916,11151701211846303909005287475152424135021189069,11151701211846303909005287475152415338928166862,730409932775886145557586298867853383609920223705978832,11151701211846303909005287917892492015629653969,303471374027863018579810258,5983518169300059108404437377462466552314363341571483391956,5983518169300059108404437377432736642950482089505373181911,7871627507819981062650101732490966529001509827923856480219,5983518169300059108404436890526165225304623287623132010460,5983518169300059108404436646711344206456098657976862857183,75532365912317862407122175760858887134954665225952731063015393,63078301755334668374130416557792296609529538556311526848747492,5983518169300059108404437377462436323560990717641350862823,158860514947273399491817967976935479272,401547107065086641897874595946023707764236442414833483197614807018,34346541096353762717341983929623452085948650825052464902975481996660070381,17768846782622408682987321597777902,152372429647892510132320564480787407570374342105071,93546988745323668648584000006215608125395527686129,3545741969645007531853166630898,5983521165744727900612382647524962903491751398169113417717,49016980842906085866309753498076188386173454340699186466281467,5675695759688529899185551935125337603433928355765233319816668361152511]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1432554320454471161724178511032499894930145520684915816611207529518387249288628211325151514261507584514257266514210553726070388158858747719324550404218402458126434647809640495852274987764148849016816092474716820106559978635723722245237974504881531124856358596693683347292808415500815524423719672307887679218972884097873093975345856549453004621184351126821790427742700644907316973347245208981388614488134492066413873099979279026275451993081013518570828838035048151568413061875352266306390092931808642210153555376174357631003067693188919929684802238955404077816631209676685554707079900489599446770507006485029118603150804125996326789277302292156749142107079205810771333519830073901399277757258454898010215855247349306323384097057855838655082145194055454243702814353930292530116509527475321839813894304081289638216532601382198078195439351441765133417801640693907328618463944541378437032020473326859807216362506554554515730260646859936938467366656247066794173365749942845213749717278523594232163328521863045911842866696613545094764760288140223674299223922055570694391210282241303061143824324879231764913882162158264179372018715853318528255835473672106327249579591643016393176823177292389579921013590691112855221512813674580335560334280081796577042808490016067700141173495092864045328862418696728863383182305768323907060840307651415060084968503288741327941550800552144907501093609316471903226986363886797214287334972670224247931717600353406834675087047572244864182508813807536984697582872444956419727222278839495144731053703038894561178712647663838152271170549275285819873965428300037194858943986987732228493332571823294831386028340180490978744996950550639448337274616029261133331459532182365186427327799533999636830091732534620724432404185704395996563589367620010677696810554993630282614861406029495814818495882311535624825831300913593783130611973151910168225792547954507950939284134927721161542660987438909392664051446677095347846908810976140467772969939878198450704358751775896157452781117072063615809738874390947311493032607882683766325110738610713570447482707660654146038612689941048547053996460989071809770770228628128308978872655526272419327167300100444680643262418106726681234670124361000939757586314956284548891298257468649788886847868542856416567908438136470417995036617112800989632070415264543575354103256408504940061257533697810513263857326451325023625553886246247631574791801803392076462036195416933934423974544612050870997887304591824926815621115148966253528158116185847090442708510895850658076805801927789986526890485022325111961051322223882618598482160434408767307199002565518019266085056901160369380836800896440351077105599835504675462470405458085140023900219738649312012503214247058106446258513344754963495370403005774231710763797893541527483431406904069518676638900423953698411860389370145969639109655690828126664797329073708062180751831012073266861853156612310581429898125636327057662451854725357066583391484270391205433680433720218029522251902872124051958000310127207341510730092238020972787651278480748587487880929718772693259950305620973823014371007076355117083403873235303040557396124657157163871124131330196534179963762360880782228444729162631863621521078542458494460989952438314467248716181172800237453144219099100112585642890582694044373501649992288822803868120748757944325041183948931832057786730407544688841530673961161508642278495515231190398012074714859441926142786672419630910398373226592504668539464478498489138623962485918292073099475518791758116505144326875744979408009064915233085561436188992937127182106025739296649058493684036145967368074608665059341621819051601877813286)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [626986253320222408145259307705346633309454820442812544358403692544,626986253320222408512463383602162592568218954224327167149201053725,891368817851641871514445895714,1146467661664910011003611081882366261997081218289391669,343792443449162064804458048978612504234023575402977232588912139691819583166539,138853539502581658138936479778161447349592123136099,5983518169300059108404437377383180354424655622674515384568,510168285867796013493707920537770438234074130234523688067281082643,10883956145880909952852134358741931363320879428,138853539502581658138936479778161519336815269403047,10883956145880909586420670852430174851995425211,9318303298397380144964307511372771876713741443086433540549,10883956145880909586420670852430179256215951861,1140481350958402632650648788886149695401246298582440439,84571098097298663309504159546831144404934678359132784737278461,77743180759463974455522527782554158740602423761786681233594879]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2762521782952865741554035831296961750276734698161420547392162420344758183374153453619084908922867819008663026922031206757162051158230982943561534957548266433191118031160932153224991870875817901428321344152482522827670456235938169772328087486194125806691445427520906142191879483851669147410638469062345008204158915329030037478670380364547258850743651878495835739367406679450719750069048700484455867173657010712374078448721148435967087343694676337450346929240286926228501092917000938559762997467404107477657309789541399156225078366181588422043645175974232526076938776218132802288523592926228957509734777803606179153819158374684899540624225255009038320256736712040752188534956312718025004186701626284191024101257896859850169292031670592365466842841065231160391141409011623740275521594309693708299644504485168328028937735286914971003805396102968976762034482554981550176145795699941669155055883686222529477800153392010192101645809021047353358664992716860961714358993378051625889884749297765202851086645065765606839282788850029685659878286045571178928796250971159779574456868884261993622138281092784918670171998266557590066101180314647916089521323655658187531908927247954240089734775770113576095318120083632676473867061792185163259339483289207633439587468126470421006264584548795158690071012826420502401723057237058223976241721995141021257727357019016412243388209471569113564705020055365585290311283555757367191200579803355074768049399660844197339613374867547408974450253285603378391506451378401556818958389116604423941476652827881022282846671575776303540915557684013551087807073876731588768628132181397105705662266780073901152621005164856926947547606056219023712226805174918771765940746678240049265274374064883076488219596375724979025492950783026286105690939118772086879117996864653406107257236226074825468162088724743562198947475278137710559070600006905786074848093896053589839066568754673083816880106485602984956936574904497985878111125596147994312441883197182598149057910318180234002081714488496182797636400620262602006401017038866867622803319541998476629761024073515276395352809779619594966643371938418986334060970141221014400455747977607287879987048860998727636273182929136849129843976676619483382656236371230801345571851501217091723775105710955892772830457814777882694269644274243560305490878338863136744283051577485936338893437571545570709245579044150810775188081468465765570229686368705190015656869129458291604142305529260055077361037807691624701543541741014442560219552251621125430700630660638092420194156793026994402803015781468520210242050529280047592860770363054492515490642605123781930320833240201254471152301862565225950540160491418262830268826811231127414995351147937214214409953647614510996332915396004828906671383186685101587029271607596896695012932960159525955649339306132079741530598307796171224104845716982717806662295959093015004873076244315812956174733142097271379347179860394877)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1328607927963978220998617047415792828570324,526624536644541268157964268834913361543875974284887636134209673951,516750304097080837662327797267997568406248391018248717764404337460,84571098097298663309504159546100611186638005401112378010917693,3451274720502346983367411595530188380415672785690122409372577356995447,10883956145880909952852134358201426840268987293,5983518169300059108404436890446892333715732931255781448703]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 22512738259421286074256991333821884162349166699065088268477926694168811928285289589196040027393390143916874455080017777137860672201198114834742746392956990438794735117326274832870050234922602417605368520144292921985785172769906201641708923700861898799994742889191298185709095287947123017952611880345992135718529901144289589983981574263173464092226423337678364596793588561364768735537106713941277468883466979079709584370476759569954974783745942101542945040064618811732273912140287311103373523477989929545095101528663808692650468824449294250675058907664259295543985630428914166636273958102459338646491935437433237873977075540987298053859387199087778311317821780067138777630371325197206750274086168687404398961794711530307420440659751901692717104781793502878247629392651320453611478841861899835907982327699441603881359258780314817090527090171594562830749169092214986820351580839973704041547849801659915902500587676668105392797711834337127995684647886276340162348090689727701530801928361092910182356513085253591624236302851300048678175099604875948561923930286521608657610124314487646810651522760795151927086392206505392503749157701529084075869309914816220582095575915858111750185760324141039107964249781610955991269063869217804485231016156894163389443064984401848716573200769952896426514399816722632265495301273728592075905436837972800216931228391279174967652186543658183342688471927578255971151535326637507722473437104475640041385788059827195146647701250441393758254588667262905747421375868720843087047671559888716628861531145266725126992459998041979964262292402141703172428835662709012913983757136655574509422475431766553419024399813806128567796890941094191729871236246762594810896079305240893437250147573101712574352488044642264105440870323627367577079479841235283861808406324950244111037303970085325148742098683081678398409298313959555451758104402304761399590872016993956129489370542640498455782218719738260796201907657161050376857020717086602429798951646609637234341115986552164519664218392129038736586131612409817166608178620608464226727875523905377785791699849457336862934386687950943604172184195510063902127227947252923667101202843574590986691432026848914705123157493087229432194372936616819595252604618940973331471013664801565912346157773360903183666766486460341099817603139447006427322558587955298180799021707628325435840366718527739509556478441161808985932891130329494690149207850584370258731853537804593919254669706637905146160750310767202025376469276237594281684312316424982382326567720660618251006745312873897023800093560996269226008624689215627472008760201485980321669789617697347902041214185132993672277122006822150505528058023808093050217091160243244992406803843650143080881932092431603238419342038052631701888267838316834284377215849969906851012390821839332112261475105)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1328607927963978220998616506911269776677957,9342823227051234366674114878495888163456408220070797270099,9220223583781963258005447116323888821374731760102273866894,692806435613070649831458075003651103519915303942130398294713457854,5983518169300059309852264831248678327380201610605893672134,63079871105600688191202123689941109424590868044219808811474119,83769198425435187988804885628833577932064231589173266565979336,10883956145880909586420669966986472514250497330,49016980842906084216049109785317473150787892378192331297152330,5983518169300059108404432346840511859227001601830610165069,3070196483124697587720091852151,41966851006977791113825445431959534208255155500362402639240474286294457722,89161368747056411331958099350168423745005575626148,8386743512126955567168937251035402503063416794354562227652,2416724951358573953738854784453,8386743512126866358741631415814143570966868680619649064394,5983518169300059309852264831010951523449243380281393438204,2519885565443788573087625308066635795069449261440469358927148837601350863605554687]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 8710237895346422935369359438558382721871305591588885050468861118995504834833649620392345233541116118655674376398974834295741521915522507295609674844537252974599377567828036083791148634384082156255929462731327365312965515090360313951055809442948512329751809496996893245429394229563441108396992345892502114311860827582570710036396507236275490504786451957436238307294839154291616428678714483878936504003159367721601995524748249697022078137050880894733267544224335195704645458227103566343697447404077141867802970520820027505809222326556117013491195837663659063725808696941901943488285862909808948890809425947358267762259578448600187386124982955160511721253260945563894369784733333563343611406236297191211523496727680430861566021269567088534347797167657447766125573731455997438250220233566786221663572719057242138186383203700932781253479288857149344951196437503416362419753411203910829755940553581324625557210554180004962461201293288390242377243034017854992825464474945686470562465828243411077355265962698269369019572818529916145565643454187070689977982001047752681182444884159039318929420627787501898234799379338918520930017320874484920670885046763099272200265842214898216180016867978871530373079123865940564434036527951784690912704699687896953067712060494682004965562162188109787082745625557024551183042951360965825567461140662524797473990046967958806448116781899896498189146625734407715381245460411249192614390405049651460256202823217773588247048183056504175386047923758714125222430734965393987308539440712692001021059564038430897482789356069872713604393875023555417737349021234351788867463879300023265942027822685432702046054434276173593532292416630392716862324514612125303963787987558270600044888736086121723089495078120184108767204801156659203048132145573980946263769056064473137372863761589766269824270826958660507289994795145067422080536645656064486561079398970789538281764510251104992957994021895046017550369482733081235949586897881298315394543167058903276394831141918941289409373642339223106166032944086271321508591825036124576214308780643391780260591647477695114401588473429036966070254300056198533376863914412596786001367799222896305617246507617548650105908122446078074750690317489141397443653818612164746475179212976291997745706406622921325893237356311864389191571446582546464856143286733869520333431003024387797529737162987515926127048356829658098234097529036215294747946243862172426716014451245806653770250510774639881179409612593936427299990974399682078593886375828071928632038556879496299425132914546107233101718841454457329814753742323391779218982720109812708791343825554356570277807724608609224407884769279560362050959274404155980744630045443539129548971619810002528881157052196704604136366691006942065260821853046065008937188558756592299419499879576111756913139990691604971013779491939944979702)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [34156786144698122583704509561265763,730409932775886145557586298896870997391506693006712462,730409932775886145557586298896873358574748127829319317,1328607927963978220998616506900274660401109,89161368747056411331958128369553236884340165468146,1125515574192134186768243056191877859812776295017635837,20284727257122812798570567796940799]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 819299707618495179410846198961159517699386518673416217141111190478884574630311415170727046686794703431939484191764674730551704604271510527556133570613705152084373325975827872213360145649028949255981145384287203920753042230469056849113686913197190716214427528306260344121847240976713192854272488560371648101363347482373074639528285025632261362780711980031015083954339540143108697955334531045072568287951279220111547855399538770601252861233793773053262390386036691922193744963241501389059187947281956839361171340317668944102291570802032612221484457946115335063053116383251377059941606048243226468332271404518295917048262944213440586096554822777800944999609363437045291605535260552131793612409334096735829619778841954558179498468613165382497031308439734690037243393390265687701834793646961612479473798190226950971950118814241291850498974444256173572281737609204502440766056409966437687298736151789273690321878215733583988768697936814690288933205533499930404151054425992485830188237551889906271548316751788881595388213115348459779013895360833653416523255774655407690001246075433408136056004157317545025853852055256436155721066422763684289388592556015871679385309121937560145665482305493120760653722640178084591591645678111456060213746477224360392669361397603853150574484483776194145669214971248905127089257711109088874447286637162877083418457082575794010795720563342086599751764776192984692240370393000685421452279239963344423485684788262923471803368520260192585087715425972511305456183008845870239111083622533607489364289851142893509597045073949011445070962101846502115448265136693485789359111380681442994186172275658854353485911127415870802617277757806170041953074101616007728638935120082307150797236282692908595162173002473993971094692779166770263492175343908373612108762148671567607383554884043988827097151139730670866645090410008572935701522367801842130695890941153873149223147078632541050697072018386546948014856429887839861281753306019580147142868879410656847304303986293892231697527284348539239143821876614171672269169051124538364068833501161400110494088098404816164087246029565554370582152316192955507360369432392276228240717862050461946113760284263318801815095700288290380267139986193534113623535594772874724628245849236283288899135977696398618973797499789758839612683676161941138487879904941346286091445728006434206800362400251780794267469604231792588414715023307737489263955440622535906129489310702892133617111565399619956207792517074819863867724375726547217345251690979897972418247718560390636965026983857218844470907548958379841809746830228381936064048412078259023173972592618050572699507199169121285565895761728176352592405775879810395969387137566263592608683475912191341852378135818284715950049033605967369042331919617792043816448221436596070824420)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [162183584956540310180495179063363526937,93546988745323667756157933924064650942767074009371,152372429647892510132320564480787407605558714196254,766336931801691485590505471709570987771630290786476327,730409932775886121631401047053523749025769939379577128,5983518169300103933144659560746317758065785115201764221227,626986253320222408145259307705346471030370950600883068382275854644,9367343155705088588407848430989739625772858346800717652277,626986253320222408145259307705346714449000382141236126238152483151,1236262322262520686298045478083043576889742507266433360,3951620676298763822900827873617,89161368747056414252635046242023842684712409522517,5983518169300059304407746960573081611868196243127766245718,42186763145485003058571655219328680835736912037089910848348700957607879004,939939942290405457826411970801562875923455479827554654,5149751360532837287436451315712072972826697362495785174555581368656226,939939942290405457826411970801562875923420293576122724,5983557086166996337987280080376457578612757065198002397541,89161368747056414252635046252058871460810405601639,11419310149575643036640372793464923210786955625,730409932775995039241072795217721000346009632171254124,921134988644287470510956700013,5983518169300059108404437377462465342945857904567368180192,280467981217096045766995228222194151905889911772091639193393928156243567731170,5675470320542274763419304550429923800012117311411256103918964193518053,46383024924333665841331986783593112315479484277382858997182300571613159918,343792443449162064804458048978612504234023575402977232588912139698417190199791,187008351363514913654094483802848987249401697600461089880540442740727877389950622836351487]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1935025443501951625076010489116704020258448074723555012225454811166283725165507116783629399256617757222966218834577788905163522476569565136409612467626699170502009328570403449851580746865626862075393460883636583252578694550891467456683016103303902248487674396085278940749186958450483735239048686838494906850001413138774090749300117099298662718349856419197925358494838292298198203595535016886814775061027362921945538354254628979213335745671246392798847325903908158252309128525801512618074480998953210904555195503666199108862912672531904793699109085968483183554034894550358449373090930096029550441919523338825552637789466701024880175898203554254440373653678796441335211679316709421638277634713987721561909495146942514958106536217715816105757581102715092333407777351389716108271137793804967707614771454117651866606763328464221648053355585464791313600957257089644406358134579562454494590253412973979756870375958976786146793725430632659566069453109482294192518408178673774683202865898522531518145538986335100720407193501217063891419022881024644036886602983787373762157603366900902546194729777714344837441631191933775580142645087671093964488028082471140119629545505587417718035834660228584951833549722978455196556132678549019091504877337003880035205370116998376683024268121051651278286912343001096646017182652296728562912027060322216869230306309727668225658701705953919466483963767998575753303370667650202954920613133669593604348492729049647384533950913974719462968675555281126110129980859877969149480661690333440558701051137991085799669985411532908725569099432794420589376794052470390050755808814984166508089735502375619237430057976186575097057589098549131909061840901364320866674791943164637087429266562521629195729697328909169950745756058388561529814888828999470938015813538749052894086494389239659025880530323834128468595195789332669914560445546917475737163470975252937516886380339886870193842388854670174335700883237944038407488584221292890189200860490778865572841986358220735029704774227691432755996524299833095971907710009428116230456850632163042603046846764614138533028235180583615637869720911596130535899040117856309001622083427991922843217430076849245119217172795828909303844470371130129464003759479548844252453400067837929363967531073553182030948821538482340468489745493612394356356246349761440454791959954409229269511332843467270188567982490373088999799196007422945602955603364020432104077848342823572832258054938105722175784066000386096008769521425335087652404375938473099523770492143643454571389279384810606794016085785261537178987576296313132716063207648076969972995558248554527336035412320507178345070494953286783913654521222830060779163433799712311531133149100808534578659084522584811698968154275533360287538499150509840410039140242837151019439141919614147002901191254191066681232968531889256578051812515148074218760789776749363672386317956)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [89161368747056411331958134416395800126743183778367,120899813877867913964773952,9244743512435817479739180668758272002925097715293773259346,421298183655071653243092235782493698781248742768386414778631742036,89161368747056411331958104185428926302557716767426,75532365912317862407122175760858887134962930232010877803848390,3289473901077189878181348076122228018047472170269228889015660214903504,730409932775886121631400997515368667735629376581952224,626986253320222408145259307705346471416615497298355181660922602260,10883956145880909586420669967256688491892728734,921981010170883322767525091614626317858610969142256546,10883956145880909586420669967256699487009006499,373653815263039989709724761082574773637622627595955581659019557656341817222058,9342823227051234366674114878555338306941267504976572081095,866429391463369,9220223583781963258005447116383313572251768375201883907059,1764278573073778002188119491982387505066187807827376188386741813711359955709612335526866478079]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 10612635568807203158239843490659184363966515324830602434115455993956813757289046875786964553904018713070438321995716762831336035506040192092330526374961132891908480678617473756285575118983733476610517281284295567192487525221746447260229330667006352732439580216378982731092927294739304344576318343041031708177954013399986793328522538935365100082720132138234399510631963880402692772732760559612192415973396261105827686217007719008007800598350680994307231427577306397390335963576945899762077454759713944933197006599851935824607162370463472152380746121239750030329350262925518716359785045209432226159981680351636768123664538361184102956117973787538069154671526411634235208997585372805766167849133239643810002729319599953083551802289011688264535039802147298192811845526736720016238683293056260590227000362781698038227179090532182303033070888226473539816073986246846762341345996583835704366990891622604463698206620251473264978616297250411984489787134871680075176343984300085178053111765302774015858499248443597993061933495830196647642590653871313907190633264921480307341736654372290614170671755722202097501697882850214841487516159131157469346251499136184178087358178887366912604973002374930218690645734557321252608269682599586363508556538924233270560468337181437062989425136141669601848651312586210523279692403972052830455573696826615926973615163543638911744515859269448542798811030100423649933526431455380448126632175464256856104834326678372233091353539492378872853695987791417763314905363704525540525115366276204718349859126238096511344507051531062760761678670318592118507391037796559707512585622298263000767365473840885479537141411077129754343224215965752217097877470031236545616494928080633525970114919917146367983564141545012728002149953219524484124442143581757239561412687576461138235959060622495986392036063188187280789127079369494828548830471078677065751603012118027576944064823347152747451472328498576476593705997863035909550570152930786440392879726410887095293098534207885923820020590867694878829830604303956078930633337724015021325375480600080400348015849032859069327341926657386667072904611373607971974022976059888038440337333711795354819038578983204279872223870709686827599328843617208396868927804531896602730952101850183219569079952682068791848666975253605919364158599162299197187336135809754665001397068635628298320320875878773408372012578061443653817552696941580762214128953700520641791547215873484622007047263320294515269780580549775137132969249260786157063704192096617762540208035086775579415881367875548072232954149933561324638244458200577332515673607800069332402559549294882221642818724829645278547069557831608925488523826356658726104383522599793005892531384891498563592661571067424066998996868193894794237752722288325413325750108453633863042676272139711084602799587447749895729693221871043019056508388921958817093)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [139949665828587140230929005253820152885694142768404,1328607927963978220998616939362387120514355,49016980842906084216049150995929137035376263303710321209664868,1328607927963978220998616939256834004247945,11419310149575643036640372793464923210786956700,1328607927963978220998616939335998841447934,1328607927963978220998616795128451788858879]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 27870246954955232331576847929854780105217350694607330628556153360065584462731721886101162416159872394100462604394041248640580781144885615990191632333132362346287441302256308312309562567314143362168519867171879091773922912258515209878410496285304141596554858877539600540275416769734885774814773094317976429153275807820491165318096124201820221624611556841659891326679826189889366360887425655388706884887650852469641281736842626647209214120079071162637088918448909415090035259288517934547336863034585279546857752941916853332930418887454828905649676503107854418826923224037611913361478604806789615831253581060440308351803871838192695773453724755079239818780996010352831450939619114336832835184323616870694795314659505961792881879582788726445282908615467607904923747344041375824923598540335307604795555116681891076281617976031695435150364187982127665898248009601111161081408583512847509631214532391125441064240048835831142319618969073090613234538116569830356367793522172608961021914262222077004173658679641497687876508375418360636965586188637599576692127114976355724573550039517593666206961450732331126628764617334087076775738508305676846044281368790451806191954256924203402656846909268322488879301320792366870695684446648720755044601215357432374853397071093436917288796511649003369294490925126900275203881728237341222030344648969729517825951015152418030116812613400064309283998366971092414514190500931512845473103514596757928523225890869820373660435865508630026735861952398832559865812807678222248115210901225270241600618457354072739080930341713851929561857538000583681007739716877101133649628883834804229874410958382170780018874115400837542785231425902531372367603407772891023448754229380006767446155457513797298303117947304043993791006828026198808403081324820918818365998927575062699991770028637715440128043055387191460759285382703873326623746474153029113260906778253669639982166703895557694075515345895027102401742996919188848919783025270537432356740713403906152016828641957830428264702531201595124970483637782291151958011111652865814536779084077824247227165720328343986368577352644106225831141529987084034225339739290444756854684953861515407925960050871467366146425288610053929041175226803042371618690084546862113889073563801437310243082425309728489049755437610725940435457625217357552487678029597946255343019497675165577520846138068442156625951850440356246784087529711554090025667503363316465398313255003723519434076756931518912902757431648972692021648450102906193812533678789638332762172236908680130283342225620930920540146876234366419023991523589250928867917185457515563665291372211820104840190239169845956013634390581277863097636783360495460690082471784072499435334857454427391159585190312557890870763649708082008873864674873302532400375836094079431834374734202503622922134654713229109332372100266375959340)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [162183584956540310180495231839921661486,10883956145880909586420670704063573334739019466,49017299628924657212586334474805059380342443797895818949584636,268409573888082134455543549,5149975154174853888004634547107442611139360862003508500704643475466012,10883956145880909586420666867194868996064044903,10883956145880909586420660373922936251598399375,692806435613070649831458075004317421775055346082470254781391595415,10883956145880909586420661554532575767713179544,1393951447820025694639940287568012966389657,76536407876003711931946796251742561858677923369765309908936689,730409932775886121631401047042635004105271734866700287]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 55851796455650896133895347412161294028108184874494479359566231877083021654810722399257006193443131974017136775987728017525557856630820413880931231690147620964455319328805688737418952034171440675548552811973498076581452154505980190891911886144372946666027901088335595908284612787038147045703722385678082976688501594803900619525409186509680654660061012595188506104167523570217329360675704480734809061536353370208231983920194743612865994098199385894513033020377510491344251356002178526908733929128475660787916418876411925111774415618480364222611207592230374183290138479920500372416994554485479220475168158121618901341657698734219653144712548323685906827838822482371248828108915216294756078389390415294508879433360538079084438631860721764729036367583823164318409120619526602258858195709200830880731927679351634445720130871497633551343181115733490068164082596060870478732367391396784761111766602726851091543765261338503350606046310765128067859998026645016481994171586043843697016301212995659905601830077767370919323583479865370590103657102651273142183023684334906270748865149279308572810478008293239025662481784666416833867683636335483280192686939627173598166483874847633931369557495528893399050629480612861980623306073532905457975744446889397636520302051693131392538396311141200995605838746065475859535991865298892818607181367669518740300578508940787872311177189291034135625312280465221238547908248730501246768903026888299482339470780464067607056417542120650163840226045059573217001579749151582710895799479903352324026887805241522966015839279482886381714650289825395296068259888695637836445977074962841585979764422758159805886587209330988757422165057432535108028102118909184552054319200415303152776032953741725910762952493591008279250606751912055815895571992009080075402987939233729022207946608687693705142133328554097076515085640353716770566901015832112769352137496926548280846385276488720787371630987443340686782424578067568541239240935124617747460106687450340230657270977405179614924588303328553187030321676242977948768431717795208793260950352634908503138073337435752580852593132897812243519504928718460089455651684373257876333956856113202672649554317484168012560132055478378327351423427454227756242645917294578344051251902342770505549051407550107705150173396356284499728832127371199990703662130153083601540613483165738755776611819918908900997669368279641328912013052795570423623230660015481581802978861258457847198236090142016967882685583839100267579839959825263006011067525743495261223012655517620639973132636934257953243165929486256969570311579569108710362847637821744719832094927281188287961902398959929699981912904988676573881779925947256789238719867333106185333856886867802987311406017051773661593593331300796876806296283705161903778621546806288452864126780324315123901384669040344562510983903591413389928344279584)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [10883956145880909586420670704153660720449218751,1328607927963978220998615768301139678619862,89161368747056411331958117489663438090858084067562,89161368747056411331958135626208108298622915733870,401547107065086641897874644958650435908502959539908820256630401417,3289473901077189770427389091523054409391967258903263394230236527618442,5149751363144332351573284496837501309605303546161826400896802402232718,5983518169300059108404437377432697956881532563607048317327,10883956145880909586420670704261749316703381907,10883956145880909586420670704261753714749893012,10883956145880909586420670704153662925646490010,10883956145880909586420670704153667323693001119,526610475642414858147650278321531412479897998956187132859392092591,5983518169300059309852264831298221320230895617937433848288,1328607927963988174085037868962119724984803,220754954911182333788141196611160022777433307476641463339882773883161127315953,5983557083608966944882500421273504593985073838527722973685,70000167592998521560418854573981574983334094551901411816159546419967530958307582723282273181314738687]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 332740129203968926896560353124584345469783989357609189731204251036851898995061299967776825298277224961863075075877962609917871173322968562867475334702040892757869385803302090841149357277306523205491515937922076462120714319178137949515083117819816956915713196265843787578030994644635258298081009072205684402117649348441222238336584899454002818543388459353947826144623145307997635639178510980087438567788252455387614341547430978314487134532373825597288112135918993785054918918289209397366251902254946800139876828505092996008774799090550359109178224823199359527756534797786671485721309501020875791616708496193672821398541306202067900243557966426644223306845403759965697756609914052568933584463261973664922421848743954378355013894794451680937641761356487726018468697100712056116917250833595407498747252105101563258359938494450776684417021077364639711920312357550032541768923466142857846476037822997354317427360727672740102311933664821958456939431825523651336981071542144751006905529251661882518374821389900719564521340066527993392956052091050524072233866571709483571706788504800427359970000810769214746825013025721121920356534295467883633586892485332761052311454107058251596745117525915769788364108141891168189516560704281358225957356182914327595773820237113357902069151805036565288533540832048982289387654445007080378396828953705363239783666787473561830059366283591454902358295203021901369063488096912512793419147184352211885187237959832163120670937822725243865870183051108497486674978828741535250297437718851731344653481756062089473478212007959724366460145208262388865017172824176986669005729512454673929381518960635933102535328941061691358611516782661454560715617810796216828226499212421382045653388210204187716905756296853738731035196477431953343936037109764900005451316868469120045583595080883313268385648436105555404735040767137087756352045103092816564029677395847873316387776485609169333239608128813456674371573730676387562640533900873634539895152737343816499723404916078220287788463576758664714242210774323098667177853145908987729161347874897532212724057625402031027457994479013466200918716653438454279026676570044358313517384333456230643844765901709946113536237205598428432684410618803919901845135982539361039425751919373997200235316475304121447730287870685790531152027539477682940277582972248009622928501241811445403589314189005875521905329215067740898782893149430042056823735908099564581901399533978265496086617251363362125549986020234936561894479586554819678528277686601800255563658124933475096638156568477312716619891598535505996174302734721328492446987159897078398228274978892895744292598975267812726625761582858039206664662723594817248890148569435372343886685065543780710969874110548068775759585269746822954788290211219026559251535942088678499952929782640124791145475308436948859740451129000223476054745408657336017575206)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [730409932775886145557586298896875867331942152328342221,730415048433144555492627330039281310582527771169155864,162183584956540310180495088903410051993,162183584956540315640749549231063067546,10883956145880909586420661406922589980555373478,1328607927963978220998616795128451788860327,49016980842906085821708263101014932226183680092761012650798005,7699988007243001510513966865113415836970732271127562709951,730409932775886121631401047043845258072445272888077307,25561328093375170242846216779897693929264807123234488211081498680983371733642697599999]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 55329134330244610954815911466885904989589426394322783509470031673771089190814693786657876507250890365495838533577341938869779281890847438834284895586296208729166288585045413591135066552246648239721691584866433772896938064881317140504779093440253356711383659570946068721329978089101083534281125423874743544681109433006945625164344946689319995746893907917849357758387036546225047989465476421940473443541439286130545782309535800469738977324758407976715096929502715923212752970007260223215386399388232056357436433532732235279731723756335923799989377118830988437957825086958722766503026046791635648800480420306632975443887899924587059040751387393298199044501696487671248418595920900910126117948855802730176108185207575991122136476537750362605542396771660283817835456706084006078768716239786830700144476897413406629674838831913982514902723721833887634612535603041054809818811790886825121751300223744092015695418084339245992448964820646451871323453561634136243752145206841960787543900613828537167887199176686087528598022153771308158199727683873954581084235885825781969385793739262079354111557843401373802377732543747059537127478507235832825885851567751699636008987015166173587098803594748035876325354187421983086905685753114564858022345499646467639750588546712430543331841947990438191506227561739842822850936073450024816704548202839571037429587799434441201030371674217593959364831894589724492096181139406711651631357379043815780929732974623515263912564073844596904691921456000785934664086836262106046255456767664178625692180999129655698565106211837212559430039714376909076950535827121624541949061037021182970987835207595840984134472519709862784930543083809856059990240709865890713697487959449418185484973389133476928245301520213091411162498322700701930446129965110100739892182458360885512341245904180841026760820360702600973014862242704849553871207657189276012698024719992355909629348532756808537845468006480869037931105647392839780104574120900593897817736333276387737605259295817430274117212428945388357697154700378058938290073318701160675057569342896837060580778108401267361197637603582501437633119081417758295761722500790567719761132479320686629832966995407018139031263659890471300648394295107438842881790380769150256232282633301769480451387913532622838762958533536439003049825396208282759407396886852000562244830624386887928109258271566907259335379207396277188797002725948045699701870231246935216852924238168266140942782588790295819809433781124710005002047758612325663093981415341882929367692237900136835141121463393532133769383656493141779731921683052630362200424511575430303847887859794562947551680961410797684901885136358995176053558851459359428888826176985798095286289842969062994169750946307442324739890770091975087616275399066410820034830358717795921905507194994663820254276413493696087281019372835980207577234680595261082815976647685)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1328607927963978220998616777206412256111849,162183584956540310180495084505363541477,162183584956540310180495082303924366824,162183584956540310180495214247735619052,26947370197624339482061603439593302820194389599038049835985497325176778239]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1085330168907340716137854459379805801922440876000265561410503261818884279504413991483839991819249855443075565245730031716656674612586773159238327942799876619047249477696307671313434723477776049970852132580628550852726245522946933959452004174805770843819742689011516056498210039053481000187577440291800563213217285442734965901505333153790073074666140381575318470953761020302200594656921645433268907922597241785696658553514754577388612819488088952470361151545099997608069259677830553137389624227390815017484308954821241068854445884771109197762813415976584778789275898551317214204345357885648665326535734502233809142050752793361809712503945062828086603680205637631801817943874287602314669479812003387490343675681403319043056089028258452658330856062697610439536252685442295909706179271945004352656678399947409246839455950774774003617697262678210197967375585374978610380874657161363035415261655573098958369825248347504892860104871541349090413600227060344167405618739143494783349444712606372946423409721075179516987154596188137876943009380428095398641845726938955012595250329645075173658231275474751123540245334013343978302334956184478891062655119949101436450370386176631730229278484712419399213373434832790820773263578189672192526834199394768176663540655445982942172905147818082131581125475645683458314176690521459955940628891075812174655823876268208323512530360755536889405440770986335503792732847433151167847197518090083989755544099911139848164672301306581759110148481096167454657837775268781263411358842423695022792382360611057554357062905017305769985613509464127104756915507691337901082634806293622755506136388522607551386503174296378878166845611604507689236882802855693189005242686548944593918902168529184908887841206639812222465711658132381286704402221945880637742790185226747773894124737407649021978595210242328617341170780599365502253994452630556339180975906597004599618792423186392192806740625538178012515341980101071001059435156249551118420582147229082572141706635827263659805749121274369154400669848198798300961887510604189430021663730971012064158961203794567800620777701455966537514436439361044410734704628024504068180625668258972281742252147338448307867319998636433015060617103433089122186480432214415166637582237616281644261861687767625698720576812344024375878571689009121803270011715921607921068841826065450736119930767240819443727774631184289545424228321631652511664803074334037707517637125995261065517742401774866930582312852220556368150691152785015336326760784185566255032524355143704513599676499807360681584618638860872875536868659458638802012457941969771355346329886430777348694020042374394614090115889150578967165494364568677624368145079352969712510076833103690932019778380958970381642113623633503518749220123112708936298100326301827452401054027972744066291601277)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [19797800898015174582579966101057067]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 44 s47 28160 (Replay.Compact.unpack 44 28160 48138522939237999541542571579264841301160308337247608806312901978399143584186289735385394218586856985852335856714237179250820001214617303504781133581823581042969687987409024838882206743838275604880774083679081697440689494974832351567964159820805029)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553880597987963749176561256200269398964262508561651319167552189366272 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28203
  rw [show get s48 28203 = 28269553880597987963749176561256200269398964262508561651319167552189366272 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have bit4 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (28269553880597987963749176561256200269398964262508561651319167552189366272 : Nat).testBit i → i=28 ∨ i=53 ∨ i=147 ∨ i=148 ∨ i=189 ∨ i=210 ∨ i=219 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553880597987963749176561256200269398964262508561651319167552189366272 : Nat) < 2^k := lt_of_lt_of_le (show (28269553880597987963749176561256200269398964262508561651319167552189366272 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553880597987963749176561256200269398964262508561651319167552189366272 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=147 ∨ i.val=148 ∨ i.val=189 ∨ i.val=210 ∨ i.val=219 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
