import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [19596349442,11006676995,41075380229,45370347526,53960282119,45370609672,53960544265,53961068554,178125447532556,107760998453261,354081671974926,389266044063759,459634788241424,389266043998225,459634788175890,389270339096595,459639083274260,459643378241557,50583172648982,59379265671191,59379802542104,182526178594841,54981756096538,72574479077403,125351037210652,195719781388317,195719781322782,406860377853983,354083819655200,406860377788449,477229121966114,406862525403171,477231269580836,477237712031781,85771840229414,94567933251623,94568470122536,217713772433449,376077810765866,499223113076779,393671070552108,499224186818605,90170423676974,107763146657839,230908448968752,230912744001585,406864673345586,406866820894771,512419937161268,512422084644917,160547758837814,195732667863095,178140481753144,195732667797561,230917039886394,230921334984763,442057099481148,477242008506429,512426380595262,459649822396479,477242008440896,512426380529729,477244156055618,512428528144451,512430675628100,24430219333,28725579846,55572860999,63089053768,63089119305,204530908565579,239718501879884,459650896138317,486040249208910,521224621297743,486039175204944,521223547293777,521227842523218,486039173369939,521223545458772,244112790098005,244117085327446,208928416174167,459651433074776,490438295785561,525622667874394,459651431239771,490437758652508,525622130741341,525626425970782,490437756817503,208932176760928,204533591281761,208931637792866,200133397287011,244120844341348,239722258862181,244120305373286,525630184984679,521231599505512,525629647851625,525629646016618,33021399147,31410196588,31409672301,31408623726,33021464687,31947067504,31946543217,31945494642,33020809331,33020285044,33019236469,26576785526,22281818231,3664450022650534889795930886264,66311000185,66309427322,60940718203,302267762492004626020765820,274910391472253,266113224183934,266113223659647,266113222611072,274909317206145,274909316681858,274909315633283,257312834621573,257308539654278,279308438048903,266113761120392,266113760596105,266113759547530,279307900653707,279307900129420,279307899080845,261711418069134,261707123101839,560817778692240,547623101763729,547623101239442,547623100190867,560817241297044,560817240772757,560817239724182,543220759761047,543220758712472,543216463745177,279309511921818,274910928015515,274910927491228,274910926442653,279308974526622,279308974002335,279308972953760,398071263989926,3723878398533908750322635641000,4089534573802983597,5122896731179576151309774553199792575519740050678284413877978744295603,411265403523257,2476177510334592010144664064187,3723878398533872721526152499389,114733320435039852059043641884423257161977528553675,2416686262338794028550406607052,2535607095586705459667439325389,2535602259293131206188419682510,166168915966501173866771889589042450646,2810433098683683031,25475914766627096899847910121705688,113022570713,35568925878272918294749,33345430318870166237020192918376672,421299991999875730985894114056278372704679270280566720515528003817,245927382807899233248558364260268839152,75975725298,225978171193104351222588035008044044541,103893209342,71143887103,124232813446966944188149453422171183266167672803593,567357127332109,43491332369,38960820608334628917523,3603249178610241813,3098819629918097687,3675280382221521177,3675315566593610011,39846372388271364215069,3711313577287061791,3711348761659150625,333675922930111125498958114,26566122046600770031907,31288488529470415245604,336094069753274360757031205,26861305980577678692646,31584104809011551473959,340930363327552033328271656,340930363831955191593767209,340930363831959589640278314,32173968282603196322091,32174472685761461817644,353021097515452191936155949,355439244338615427194229038,26861594246142497984815,33945288085635041661232,360275537912893099765469489,34535439789602838221106,34535655962384952004915,120960507810100,129756600832309,129757137703222,120959970414903,120959969890616,129756063437113,129756062912826,47815474015675051315516,47815762246051203027262,3819501138447864128,4107731514599575874,4107749107859362116,48110657954049469681990,48110946184425621393736,4143764709665116490,48701314078768254816589,4215848693592887631,191337842970960,200133935993169,186939257491794,200134472864083,191337304002900,408630210234900743977505109,226526510551382,235323140444503,226525971583320,427975384820241810414702937,508035851194714,503637265715547,516832481087836,508035312226653,516831405248862,4305826106662457696,35273327472379380404578,91354870229912780802361293317593670937584264089960,3070233959382329738058779529578,2476178711290643473422737117548,113023684973,101212262766,4100203702682201781191100502388,3644649027093734715112788857207,295012141214655439283818872,88860627321,128159419940173982030434683,3477198968454582652,204710523310033071402083087434147271048,34236813906060778475600836996603111959618351765582388588789346514036953497,16949922200012541985745685757482419993385275810,6130727549405125717801348211167768331105673045855912497662,106041807359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7326508623809991366800831710763343393957791048336923460135265675932337349510400080230204315146467257892607407863572363804472400431610421399528578437652715433624202911472834307188050959349030838178338541610930778320294558890737367540724343467122373851118095850045849073664851892055675536249165119971114591486386595659097588854599403593608185616071360953303796503407831328354263213851401753709301646125351550606995878571953501950761987923561888043133680577313857920446137482188933347987159432388056333539891149404897304873442643230844631574366033580117754624259167990931164703483276460765037026212597465415668141876318119163794015065080659874053900569513655217972049675448514351278233827578341853724092603322917564100055667053618287315995566548725470544206979507363986499346148368204745394273709471960007086084170017860435788824453428386191081637464708901612584798006504993050915879559357740187182473848511036999749998702675546419407288137521864150639259210189472311314871318171504721247078946361669711365131258456458535727868880439468883674273387443386749207986963626304359319827652140054269102529149391739005235281522820971417265220117320692867042379303382288958927580098013786340311053711499180560988535247774901924795845562268109703195950364381834135495909041896160009456574756817083322703499287041890701546684687080911000659681309481392479589759999141921083172007042840118077469077875826692451997321648693148958671772171516985739151314845178793236267942711875674586586812141627428542591330755119081936583447963926558814080369764604636276660973603026717489217018282003045133804402984723296806658512985171570084742887617927340773515362562657543833235206921441280235469778617013245961738536273907499701716886571262858740928223767140729376709735218784226831431116619778109926190417893010827016463100548945132597035782001370011810579591833921096986311743165200231434946947608272819331875405782482056985534923097214607744002933321880407612882072974778234183043008371003092902212021421648857650658872950256889111514957541012546109404168532036323821555439630376583710992841175534288916337249624672556611500707782629740009492335296567411879328580337450572157805449378234709107469514349733641778667033479176045585750237735544266801292786559689109765838471706702937228001242407046233583395782024473194000357243834111006034050529597509414496539858161545170003638627454227115228703907691189828945142090127361303462097043241283267727246062953814031742888106948126031474289825968021165703669453822198299941513028916147956261911797848305365702725589454882028122593905633171942644295172469691115054350618674723455318149348226814190685752181160163489813962908526767387949282709908022763207493126162835249273922182356815786254950091992993014014440869044661832167343437363101472620063939457555106771155440040228926226240953513061405630825017006599917493622951469187062139094397354464634614701883824407307538121295099630234434085030441837883288149381257234883856585523308739480582201108696223105738248363719024949680772494473197156630887594374777454379787962456996197809432701638085990029310502924393242864390552989849748382944224207412576017533801062607089972210204156748245463553594325187747116660704167917118089276309897754202588910216256708763639481867859436693682968865786908495666150706150113518151291548371120064230628557844043675961732392378890251644356461939137949301689911448409445332495896690606135900220107710077390815808395046663257690922633268773106831303021533661237468025830434480969586595874519760082667832180170932952474526521965862557447442406525441476967721191598120979922132388753576040828442570927289314036479643527329680267960949722261792582421053941753257971703775987089353424204571591887495597909682244009000250540951542453816308102522033595297151372534231782942348569978339330)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128152926073697919178445314,113271640446199185986434165831369732838181170942472,166173703169815550359631871565010473547,104429883980,398962198239209832510427760,309513495017344022600520306,18986563944664614440790683787530875,1274166737589801136121081652483996483392124,102821106302,691532202960220174630412454347890863542993,115169989330,91546620627,3119741889989765757008772010710,664306290536714091588688754921885205435099,110876398300,206039913664162661956565979142877582064,1687928825927061061317168802061840272659188,2846466294286095093,93547211905244750562306893920694090453382069818132,113021522712,5263591170488516853157416240474555842886439709,922001469320031520211084369125945466791672164144550688,3369077396250104724,2476109802223759500195001865109,2476178711290643473427031724950,36749967911727208600472,6130727549405125717817963967001018002689030400372110955424,1393964742534486806386672547391819438625711,27610342307010958288797491233723243037932075684579182598774120672266982344,19311171596153290128352630305919947,110339462099,102823269332,691536856232048342935885582100866900300760,3370403113648798619237975004116606816316067205899131331176296770868219,35569376273417611514877,87048562582899218348250111]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 284440839198015007509200533547408234956663343890487562077883816652319015760848015543906574149188224048681241936563865698363756480166046483156998165916747456845626121131385966437967683773025626711713328594606702332516538124640459199858420690174467132433933503627276964840103415012066367356640597662434980783812242129588539152422751558169661200843061007657178843321346579415693502684698256423977207852370386221510174306588179266991823081976699261602022233626603397793064832937737587414691089924706726329819681985543380599554260134569930174275532444607800007873929355939089521566431970041448921272246400687807448350590710167412203904983540256525130623015440251445358932529487320964693008742925426928100377257971843810978901597020228501385852022001224515711965939598924461487147222288578863906697423836892656703412672366574177062629938740548077805394276334428853263534438541594086457979440682093961352755708412189933875288111191330239883541868035491540174149546911229701218433297240362419034537136794755570298080423432019563841839594402084807784178486891952621556083272356005575630736519753185661581718509318966274693203948032934704353676679528658225980152193451332179942949832603206728536835714636842649497243791977986971958871021644933009367183044579809688835874451836065321393424219507983524290930694986956203979022156470603690145521272293508895259141745969474053661990529573335000286212505063610985257114214820898868047159986722117213165339327584709699579086229733030693609445313402966566566013450346169388196617119194651126158338336944394303778650659122534531943113526994003596944435617951407344174561547250920882347689969624691940570542668551759258010937784742865491971377273551088821392705091963585030308406160052114244435527613958996130573742878682636386780826033621473284164094099181245490715587711838390961010178766952962693889306438127783871726905138683982472818903626666782507095686884204226989273397685371705748366881968019536515653104434210436824660255433665546598089203323120893720303752511793777991064602359934529680362963597658779204158189867185862951056184701981515199181613863225161953686018295853109592862155982872184681797811598019193172825113673032107555713485672435974682591956838098219313230909516900959667359597183831245532241513257980031042865094011349375665890918416984989951744395616514861625543932532261982186696101646621856511890936445984293343637172589520507864353769282896408297033363118783602032509072598082954566536091851464320568446055685717238055162051659377587512506392799499938745457958139109105940163715287833432448557797704406929902648491853422333921363981248503374388780109392889724979252076459639953945520155234079765149857111784573854212132304356613821370301330399611743804445233861711861977066258937273298114948324290545647431429773486154029223774060761686277288656080868845)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535607095586705494856106382337,3070233959825051595829419381766,4341894499788002337,4159632083584116938448679408803,30992779772593399954107639445525700,4341991270772511949,50222920084726789880364760817672547473722444041864846067275008,115170055425,3793190947490656690368984847619,6130727549405125717817963967020854060194192857635678229795,27747505066844585657975383476114724,58441194949686898070859,25151356648453666738968737533629772,62274979942585278302968849042187051891128154177012572136052054,6130727549405125717817963967001018002688742169995959244236,46408119009614821452725243974273801693513428997597,37549733239718936338359373830377922389995726380963858663484494042530518501,5581115448743361122588985037475362960658882522592076231289968866039272,323890236318648246263393642919093983576755674207705005848895111029983307306495]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 60924413057107808528353772426135974801481352971524451129951465408431141488162188748204788203026099906300938340671076054646941394961019616983714581203565066114392459166298317451637071504740964072757619248686408532587722074295527886157236821873185622374963452574835108877077217678463744984476985454523984040414793075847002641349174127068498027846574335223522439408647212531257200297527147387845538217006338061145531908038049881377868057173661351445327928179917815098797808828656580934023777872844355400623747509905021599744304595221287383954225998680702297522185278687713918872735891500137418918821727078585891336196722708447126669370000895549831075349951040966482061614242490785451773199319824625382057415795421185979297759835759792793942486861657299321151910828173936728238135172623741002273175973536096160683791706883403883521820829396797930735625024930132927249248278134494341370168741317100714198491209629845985879267429641071290724497940087479885756510049353981849582942550764143558019524044672311123734995502614182313243713381961558786898212847415340323304668682491407467639099713643746013775596513363245733928171072824285343508773354658427824615226257485883072639984279446496909761328616601579115314960658998033994142447763808171418431012874914115791314705172559463180552585182347017883387533176052194002699864517412401019503701031815037858376632290581865173429118231096201541600063166347128573688275174833646515834846024591396123081589683455571184963176389358995094089453320521061119066350230943853145295985187160111491846476087134694648206342648522132606700623806853724680767522693336843472063378407754004124452887344724379980363993607980060908913584290053599395137914890133868676650219201099057686868128444140927160059565323608978099991211092230101580782189329248806978649675285609251091367493669787431935120116826352446702450715605482258429541456290571638035351296761182926720885868272518216580385763546902793677435155287987439897343282990013363604277672280869613305517013814231522895090656511430120655503157276091710023502420931429227514520694850371064200489918112225374503010670083841586554957853940999397308125694265977093526492764574759529741229810006120147160466186830031405261631199139629013132925488288220884539691091330308092861175691433872094018112471564163447067731644833596931037869081474974601008916429215066601307067166361444231821760475342986879828928332061272968216947213625322258114980978375951679345361157559308921629561635709158106587556813189505885632640905295652314972752937591384606194199676804112619334654333069684963890414411295734766537598988806708396993041098212071453384774715454014232393315727731677727938681374678338543423462579937059047519274492421369971207758888171735417895513374421077154456037773294)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [748379827808242885475825679565553955406268026739922517,20771554662043051476821303970764378,110337103452,83493557853,3080135061992547499192058254942,1312257091709846698813241215263408400275048,2085414517618134671891289597911927579285110,110874170999,84567299704,2535607095586705494845100037754,1146423081359709051173494930149916368470526892401301216,33207904797208590685922,50222920084726790014169247295383915752101495964519001921066785,678014171755499629683932486713066645998602629731713846127071598378,111947913003,2842457828299892150154004600621,295009779743183624014010158,107115026230,88861415223,71516835515872060120070853367570884987911761210169575351588673,15879524546096338133801538844875281154643728195,2535607095586705459660727424836,20771663609228988786815055427180360,29045579300823467150449069700650825,3451289536271204243572832840300498965330669464000661266383619711735672,5442024358653394100152521085695971476661770108,4269913877743048573,416362875922349855454909162001525632952402775445443147368035424128,374188999774176999474284675531371280894844624387872653,29045668442177702254745893687465870,82361852543539118446003226416039828318505995145984012345841563,27610342307010958190717785022832827788877706476416318783249806083578828729,19797890047835876091973598767093692,30830530399284500837764649860339645,150546087677541559666927946414428920231252763252684,309521907705524744099862477,1043083780899688577359507950246505353996835084803792682808923477309514637496305263921440102362,82361852543539118445986892862427623272259753164827287471691743,138857821207491653297610945759115239817645195696101,30831639595977995007670974980954087,6277862086008757278757015932996159328337219633783962114030,284083833627300533230646110210343962808502708268003978304559997998064963557373,29045668442177702254745904426227711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 128387700441106780613874000646973830044490106693117975329659356604074705458564433232524856025865564259373480918489146876071004587930303059254089829136704638304462679772417039845484783343167469253667369756519768264602427175585945813084024111573324269596307428085602302013876518241353136968869749823796024338431123243952666905903762012666849445281625379002686249877405813325548174102072960750806781883882576062301029231956651324613571945171621827615907884518592711446788640203598965876900701135821860147273537749707109068189638497805148401344306202125943619902945722529008320716269585547547348159904164965284774793990608071507776308155324985891525565637568742854795762812404698114534790455703534184563341860162174631847140339299967310538568787199666900388352304568789599807945271984877100728435239391666794574001650819208675447240114198626205173651694567749698439046782336228394771938619989154502883148112047987132224234705911047976355454941356540048460950795883800041360773565344145062900129501306983348498010212230419831159246939849053153461039686730769317725435160958477693478036151615677643205251646070567319061928149252686721500287441528719621458154414479666554898098775113047120163239686199891670138667907499875115399182280711193379786696190467050287495998031235153702289300704826461014965869560995287799377999253670005026519422771072533481739239821251840472899893439281090534086723668323540330422396866957011675148966268378510443088469827119981870262821858966962778751045863496767235361777502975222147677396347160826040949403264294965668620840250183015000058555909798725912460089720740835580937311226734295401691423102694841686119312308220175149465100049118732233590944136732713788735076525649627233786727516613925091495704549114923556618933155247000012416022082038281002485479451908917625405207756379095295672877751326667169627099130719404073805335451784904943255518476212579130959939409596547750303294476941662541916316517528588867034555354722823732864111396488564638785542266322152423816241851008185256953352010598589440521292358982766155691762565495667497249275567419702797264592304228108299111344532588733125400967176796526425467169955891246265603391343839857474489955997196053777489292870034739662375289013817596729154779272330434097615316666783037250123992376133681684151541644422075675169931375217380233650450135731122578095696801329991221072091457285555383064051779854145977898397771122060495680856699626759180009775831930953043931654470263965205253172190604024727571060567105391678960111108886495766782861458262137197645881752286908325482023380148772201443105282568923424067942428985377275847064699688143663270873797819484796694709113495474874816246033935964162419117770764715836453326312042859995422692273392020593870032114920813045551932813711578825070095164692043929550219878606859731601966498507668823833300178268)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50222920084726789389737488713101010430121963471366011242584343,309521907705489559727773976,149815024779071211435846041416216009612302814353697,3114396147111921940792670436825948290855067671608665119062,2535607095586705433272448358743,1897362867484990956512398257221661564624067688442630283804808070283047816379570542,27585225980556892053241351174527343,27585315141253940271372244104419696,1043087760456943937303127819327115405699375774668132492810365912772108652966004589177408657797,416362875922349855454596918897651295831000634312792195805275134377,315254081760199900740840555929861205885529939216734247063527102026517291309174924615021958701144992317066107797543423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 563946750982024691442977636522205427843844014237509653864460786567065702643519289212822413710009411616240162655470916612939541415932123280967069110626910355302693622694152187556734225739079874453673943251557854060030229708617645483597542715188146125050312204152449517784569652513579098077011269070121675484194508507534241420135165547880576968815820117819432860974375416905163076982671059426524786591110047459459003492509462335612950795580746600048403918308798897033125746111648887545150565407325676602447989639359387909271883803851941157863391393434322705530389778882433539665643085935163765150463728955810072565327224940202822924748661816940972194619070522206572806174431733394058520915529016638025974023178206070820893442217132272639853917053478457379763714401398514995995073045053601411578056201149236037682600911220807625961986018802689926808623695387315748414876840322349994896203420003001218142208151662679881858525331428787185397267697417824449779225856987054877084251940382245178370366355199058935602366666917058128653943293888259029031764216576635963563857811967321667841014524943869905718511473418184643245522588194962570251226622420082320421951225874971896666557788039116449350186985352573951789219577027797626732307458159757654145018561154732335277752636600935367333428598013901800748943478386471873456639724658796338354410464718765720442598082278823450112838500958453733907466791116557935254803394135604295102626680257369432928469808606402366164859720751171115323799731266586760105469259674239926087795696870277803832795359832123972929987874182436421474426212736568929632357316801779069104164854771569059108385167260869547704802406129294869012765122358114227208595041234458397729248397047734273765794374254696487945025388984688140288120186486981351937666536154931109534111930718312526549012670458845745860794863355219264024683603541471026830191741156796564262018302370287854913192635249190411679734184335327779536294841531973517869748445649772979560219944901402873848714198852349106906813921199712709965523896819664729416622271274991134382391263772082620886059747106393680132849893991201000776152209577611749485693956340191442050267093216892402389399960850880742928932467574826194126128801604966056647435639153260370833431733977334104811066933481132937050337512065651144327108561074845086023038031162862474365061855338258389094037406378785236360221207554895510358504784088116246213776971973850655718024760079357389126738492511142885210339311469507044291715476478109814217567237428901250922508891410704540020248278938885164863106958805248715928842819757351273047433829849838722334558212767901673996174848809633013444172331630960037390547273712974851721840813318799384354953280797873292597)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6130727549405125657922950476932735368668441407746616236594,110338153011,2476178711733365331191766358639,466216286788208,20284856000474951382436481540528813,6130727549405125657927604154171355641960248001124999273188,112487013093,4139814160852034674340381530857,295009779742948307317201652,50222920084726789389704810307276376862416320623432045557685055,37930991825216450239304,309521907705524744099863369,642530209001119204771914347996292357757770,766340221563234055188189668959126545922501645197450075,15543204036512707211983905681082318853015945974609066114826325893765681286850347670383,411426161334081858680461806035213020318660905637574169788102450062,3464764572890191295473391900488057753852346681090764237218813964164004,49016907292107260570770605174293440592748108483255322180459439,27610342307010958019054330798411440778967929159814028945303317117056031720,3370403113648798586310343115040459079463591114740892737830796724771837,2282719846970155877957523349569157357947871699247996942190497067458409650811706367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10419353698114934955584383390374675009520639110348206794561989569848232540833410469698386052144269031585005537193774093321729393124209002392305839465280373425610719863457609024572741158385927245218977930950398544405780714444161942595537231233386473494418693971379128973704459754632271873404677011313898246116454864126024519068840321381194011091584103918326776296621457461295074203491513572923429867005698580559440168827308596864113481570353399859939591373340915586933052533801747332730799519755970837487958618578619175678157495959047336662907664650864347551080745651852235784231356043540699451945583749707032214107058161138126000478583242177815989141858820956177327584770182723669134970118612727584149439037413660772722197594689831403869511488860686948883327685357408347256996641750188299473460311356918890719303314010233227736182823171772996425828187535909573559130936762813727965337009363566429198081726912961556645033450176244745367149224658915551003506114119287803430398616080078012671132216114124527899156313045347854820479178210879315598194451791343519954441513965986911374321675296352236106266905126937585906085376309968614940485015065609597943754418344175048012485731753828282190386435933015297450413401657821217576634424749662162636439711402961181013670305434860927635226333942627426247262300138824273469020007789019296602798304736418870301234880201755946934065639815502394925989842696730560481926947959523982120060624183179084016156051876714717867636507165958413818281344875270441767611907022959997642672028339592382407299795848557025613464315488687879255829593203082485678428996785283586421171426893790947000739245875428086650040493158533018300635971312656811443126398094047593810284004579537685606703055916620397535562477909760705198925727897291273246813268984602633127526783123731735028612967741801552531229693611607143063835056982455767480054483192723327221482786207775843508723929063236029053985717288669933817988875193476838650481335893619437207003061913380388087950303451827985999696165155625008782945374874169084177762826564281722263334097860507290241308195660146425542465027391587529166186330538711335121756381270539577585989409126238756999021826232791165483120457641350118079241313593912182468568857317210741238759382050185432344673726960587662108918650031522403765094617216152539237792438043890595571598127630432524532779923297106822916945158546232307042422429082711180478970788643215809975107076161023411068627830903525804617063171029717033533393204004994562618012715212116389723522767653582045943477253028180704133157843332541724069192279642926137654731906155900937585001087885775903531964361018113276107510799458322092588478204892941321689614384937649936393038379645236051820494541695689985791649680406417775728132711152617993125495293)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4630248025539222683,2476109802223759500194464996509,748379827808242878164422665641199800981762883156876496,110339333329,102823140562,15603934672380520507326192968046317820630229251729888803861135597123045159769864477926,696978715322273219143025261026268733775082,84415795587345972134682132478004567277,4558164052885904679,85080409585238431989793608843868183853,1875131692633906504265533623063017516806464262902322956782184423145754959493373249,69180148877038951367466640019664909288535768282563194302635593179477274938406843941530461578049527149,105503628654,5397422868257550026254447765783847490593234288,2535573241531181136992577494385,4449804951267810677,748379096923478178738849478009438115269309835096268151,212794558696989165735157141,27941639611630238656189061557032911339266702654419326812693986709123538404,111950077413,295012731618618159744032231,2446464530358304831350636846570,3654553756333927461526158712299,227992954677027361703127686388278690170980784077265862583915967381941097766399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 100007989352421851763652866440731393788384739075636326875822191326912012705319744397898575753883264309988830234664300176374483533020862064964755167432958624231407456775512580434808855101900312828534967395582033852774017067519668685211598512981659550458597635177612349315093107608652331703593764211059595125716688057809899526663011741812795316630665421622427664660656227208599066538363705385272295752703824000471127566192221328986608744250768936916461754342546063927503694289944175256255978076600422672967187880975042200282859680561020153805216509644291506688691350144205224283043130136284393994305096227490222143426956476544341366984720325238910968443305524650210948796506145115328452991342399099715365155125153066695362710627611422726273628211936483577190571660081745273517105493566089357041236419631728341882799106942281427914099296800409262093871011288880947372424051015186338089920956242679773649212978338850383876686756085970412937857837308359446679800184939821891024750125677898476978416435849723399827214233007557927309145045987390792130420393742846088834519698800619760987422201067560635176633634873342825847592776615875352277183033409117257895142236383045293478818162944972051634643887300187838415710120790796196077664040870941137030169265366233813781085171721849294476453168958352714665096014533075367398043688535973071156021911609511360191740214835963156449978434373615819341870606324679888003173264283410611690015347799738806720381335366952076160240641354396216658720567401397022073451612558240357673500222127243772947670525210113829223245050112345271447843583812167216908373537553500978412133438746477591813486479144217243326088061530031684053455441181148159167409998784703549731788045855470653997836489958694313855976417810172516179876082544626413437876084565281100551113363958840701770824418531987567784588360820594110782563580875424301549520002876472583169145274971986185053230426711614590709356342117699039725040706003754867918539041015546674243511248811247615135926803474637110055766348141406635640068397105118450403290442618881030860376777312614259164875086787771531242410986568115240953897262999715208364988433386642765433081723405584192182350723135771061571074581685208023976199283981410142894470839630478881967893903526395480739184251439310800974612416879956949811176056539674223468803476002452862838649476375787755779532052745691256883891413864023498321107724260212979554092509806386138055441296560864372674237627439802671079034541053526800611769976355716730493675667917552535673506429926800191270040938654749121483146526101535347736633748713978672550680909984302427952895176432542564042740001742453934731409007288426079436921636883532883326580557875181243406408734154370700798745843320556074797657343276331065012270837664248322800561376753939191442583534120365008)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30506011840789780536677430304972296,232516414487141046178340215099342939254444200491997107233579794257758546468381,111413075649,102286270146,3773396000105323967912179670723,2535609513438236562946138283819,3370399822036444653169826535512307744613535073602037396088651183988595,27941639611630238827834548444718970853754531988328761273241279093383012277,27610315342122554451596762318570745486696875616549843327959823155679633385,739398531168879818160919604227389314997070988464824315,170161873905285392956892909601750261757,299840907724673525893308414,299845630145203989919604735]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6182994253854304783274783935972919848812565750106180037694224159414556514523176222056047603550587838813666468945610063401543001831496560982097832231021183964884886351507517446430288726285896805527353744106444983092290418973833306307069456345978339270538522170264489850875779708343439621663305583908462393658607674920896095674517371900908877594985426497606765279575207283069936115882881207278440601119868424668114569868181583486213614553485652406606719758618694094094892958992570568306340762480786845806140924632425178931487035173425214804599575025018749557517939195759556499526650078876381841824147189397277436130074078251862730592728199783035807758495053523178191208548220847909463719957198275916068931516408843097140034795773016240140860273802386302708890014670141697915168528521336474093394364825210825103181248226826365541617249988591215216208997906774730772730322570320739280190721386946323520542857336667040843378543384047915280829713621202336890132507130660658811042150913268762461733745192117156570828656010082579749375132065803935919563719125717893526271708614782794821228687069074093077690398560367598949917089713688410262526858445887825405473088040627845538362404722170357006830855506974274947757783711923642039191686953435082281065394105821680572144976506849843734030287238000867124842294795589183516977024220334706449875054501419050048621759026208225377202900936510487176038959224950742405459121324059698736271180292446162730717232956441720348256452230301885178282736726070753762810103769630753685311189316072982342847767684984642508740072476031024923834467374576083599553865908157970866185208267153217666970662724778432035926044246094703422144509372539891295995383362188014176750024175777200828780286113402655979701421986386719811319522473605357622291040879011564064393534780457081607986995234321468987413033493363340889048879225826103782130602439749407040668083975449400256010472170654288527434465931986238103068251256667076963066421815161606526102838150569293867047477644611566932001685717185002791164711050444825041205740074473674182065059152569506729015839467547535491595191557368919091303152576204138223444508176039429040359550066869674172287520048462630383973523652120044462986582879650387193324609450538038177220799200870313470178959153556615698439356095806717063086437899755026901043857787493615910724865165490936312159974003498035948187152504667990000272180925712502420537454234450805738861658091442999447058125304398087699742522879496900237109857731870015430814627726246914789944738872215135683134036975525334739299657153671799530252371372802053800078499706146145131649292454189043431338906970782217566433143183768526401606897736470656741082749606543755514527728799244468933131319194566695239668763599038137005961758766890690082332836463658979038056)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1350384668839728596578599640523438330650630,4449958882895700079,188766035016331081294621411345426948213,411425759525933183008384143092792413930548364169503344365336436991,696982703330828670541331043375582245822723,1344880329867116340494132872001960914952459,170161873994432793887581054965124145420,287752387290192760381088050,4139814153767620153341457408307,543186127364441,3724022260706406862396331925854,3783443383625320935495558734177,4558164021478564232,11285522023894389021482076348290857480721506703,81092076481532481588218929402447569304,101210366381,48848779914178937921968,102822879701,30992789678531565876372490522698198,30993968198658629157706376568087006,1010230405321830141081739141603,3410844679154081867208385792651076070762998100954760049322755534266870,1377618559227823320107143890090360482374136,3855347386736615929,109623908289174511384998474860440458196598195134975]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4351996127038558920870840590478799535174434450865635293353616188808755602935632681791697284442529205069742608917772481830951567458441366489813697497605256458021881834015105303349381225506725122166782676911636686060866847105045873359790463692481158280889805124506840424379574546626810191745950730807814050973639754987433618175488438301440830582902883685127079104215059788116885347488305058608383597317815317086861297908045600919321185064254096190171029935817638554244746585150510532594957593552189081202602134686993261966380668003997029504301077077959045797851317845304180571630093893896179343878875417449193422334341213139771930970793679091307810244594436007983920581358716482441959143697289783608947570946312549289094768596079314439338307716432532879782073283007524573709564143673199336075887293265005792772128909971805217673024315733454455806764698391922502041804411995721461404874946031007563658605667875515923079396951132644718069632147991277348381353271195347078158400496898852826608772895706739802354269670626488775587245469488928713528426198192385089769079050684953189573527882483337887681335089790277623395174920651874326111812998846885314301108840871988271059094169467357724440367375288041624440581645413284891759217385259508136589982349493351963157549323937113502164654116225040957003133717048524791183142427261708655168828063085463189872120216873811851252947442493516190761030000271644342658238197789455107312464906593739694459112116758150587030444253283729734492890270969012021039623992066012925129616611105919482233006888106953877196992454288494428839645384727987120130499212308147828310277809728709039414014239652473135193823368637130206728839153312126882038157269071353129912856875157237707185671760890745434814725196380199474046334343506414893525065271249497676715872042559676975516029761600974776355685274378906891912303725153855289788494650306573690693362146548900327586701359247100874858225210621454589091509578845959193527749814872478408153770613646703431205611118873920617823858748265126708194716582963055066643958965706827075211113112854737610403290359445631689378197913934576887078586920038886796579675896947892718330567957234637258178558501610878999353222034328031548181712177232722034557746855089127908376155636728223392444286964931062787426568078042267874039196378274115190946863920170954012556783336121184610434489080332392892245246731006830980024401176938576938427545923959901513360710250393315936314646311743987197417911823173375384938713211525387748138899368210578965597074679638370203848515673282011290667625069075977153863331594503779299589290717907980233623266350039728577779837694724053760977707265463210651497684255789118316061745834480444986575814764308952167524784265342445023828639593283691658432114999860609541928338964206722051753398076512915838966305369)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [227301668694507496554766926,3070233965875637697401241182811,139590177222473227047883006925876923121614013047499,164169799882636229055569761697606836962,85080734143412216745472401551610258150,748379096923478178738849478009438115269309835096269639,1227283951035359272517190797162100816701713299801711480,50222871035880515503953142467381658679117614563907213586768881,50222871035880515503953141136206502038930475176195658742146042,24989077542822864908519858592719867,273177205956762038473935505603845432319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38022751111735831228570581612955004275375715768221885023349840930182812502316781429417093050870643761459011394664921950896230242479944261390035130944825512716787847009985524922732888595381960331975687588294015086940786683590754608364477342735639570662252119047253060629880739786992885798431434252864370902202373813505946836908556043352577211203549831715456400752189127140258434325918395856318089268638738931623772302522007864428138372187646479193596969549367234175948258981408929620401207141342331528958643652326956816287167631293321070469667428905939627612052368531931008917644496507808457452245391224831708616279188015405381792801566155299039152959558661636933688156608046606838642609645112225739747462316324735302636793885887988845855984504615093626025949248525371237300233153909574313617091720329496109005196836980208489786718859733007437215007548017213500582277710246459277956444942538488086590359546471327975950247899281823124065708357146162253434780571283413170645403462189102907923268170402344243313661380454310303983890239504351277470397108977677047868700139377169264922367184029644735713586383929539291725833341806258559068540735224972457590549046654313047665073438129924883182248449833683516110462207890761516249484591276550514026921780171034327246593315273498887320223507748244430027200254778603233426244184524688918976496704325079525411987789315390671718444216151756081520552573003657813785684100423456193242365463115739125467857316279029802901426683627134177839607905600641399171319618718701184699407440725334996427390487377363487821379381852555306327245724344424702075498382966315791166029406317987065092474487062264536962244425412125021549869297650754242204484250522313726634607927437892000373081478805086152770766695363292248446589540405166880837083876895016082744260100634989396274210714971792553589762271362517406815605021984639883697034942848383037606228492965767556973464702442499142386945733480716706809590211257138673309080823712955593316800548053284641265210493047058597682116811554971067698107838294915711071461472413370469453206129728057063854935430042676637987525057747843196314039258767730466547945990461073661701072833712966273917652721553201910157551993166984159016321823980310113136047728105100356605451007597783287176324167276734374176990096408559958279266770198387412637884296203236740280174185009680469744092397746545674495328460607256581486061290698536735437066631119071684418253162141733941313218993773650531314255084475199510060156545282212122080095750958437524985561085740733005733857788711476255512815861761912891057969903111539681197197324501167752679210081054429864611216163175400520880834474300505605608043040157953858902438531013472999108060859519480750472726029406811783366685643457860141311596541)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [36452946262794277954568,253902587483411487698116891463044801550,2505892906980899719448264320015,6130721561997133240228654923853332768423031372430871798842,298612794858968338530018364,206050378981439962524507080602678174783,748379096923478178738849478009438115269309835096269889,166173540653000044130056848254574339238,1361293645029406072074368856277245886014633,96378528939,3080137487223749159026731197612,10750260563047781441628968149718595423750825139,691532202473600847616202951691865775645877,110874043574,3733769820882015423174544139447,113021461688,2535592580064145896618587563195,411425759525954138019618435249135405595555138709423071330529879286,20771574470294229302011635870475511,3783443383625320961880615789821,25475914766626949073676149126505727,1393961419220890522387756268072867463963906,3387146614605051960202877412611,85080896392781895029846871741784106301,696978715322273234860389243648972665890110,696982703249669319146011483929693956580671,5122896731782472166031304343177898869408981261820745347428983741261128,268413411801764574463239504,411425759525954138019618435249136217070223202172268237502025213428,2816284364543967790241053094772703546263828553412535787882464339319774637203039743]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4315173808527091897260892419429350105025175823119311758969597198743443979653335617697186718538423154271097381151658611545987780898840498599977642913047862725328580738568906562618456281281147111126533758538267662450598066692935379601495911240061719852935340571071899961973704356922845172958892112442433911725295773335593436959673885613078940491418893516557550913114489917188171794272607393610361489242786581246927508392192477590883848033183705496405929581466726244936079015002651161643695335632701987806695555958483536311485394131634162107489082125266625757756690871441543757515021063939292060260927107177742173180045286714458990696026979388791490613038664762616117478281664627066643051540193745880478938790298620957215658731730473762750543615375342158404658622189796658564214128338770597299341201266963237672035619323973034321745214584699452435786974648660616485570004896436675977066694493742482665166911959806455756560364330177482730307106805183213848510042348656594592451171434960514050212303945929193617061918623646108556662746992723366617271810747589260018639074206320047971359516390382577480414069998875188804804044247716574533443448144178130721801797878956228667695163133894363300640962991924063731408051667377362395052527442515671767416706217665212537572126437482462303964680855080318385235032490738456847010039826117856212676614591457948185098194786631515183143732016175714580022179632231694524698126421888867215720657733935118024498316244728482652088120639326140612821987260317419937654238998852434136839331258054457980083486419819131185942492217258682723908502249653715630329086402064114429759465966779785813754049810109505238175125327877140555629844009893045569488879015865225991251371159573318647137401166566138046699530996977637369283396003971345881342025125119522894844044024075933849401823747423328701233167572022008098737808447409369756955063276600906070326654241915355977243882911627711267040715316933992014003320196796393991766148887573252467645479404084017970134725523553076839680305349013371924748318026668814729756944856664428025289206889767130274828269161134184850604612743679998027770921799061453427380401985816303621796878561748490243556553611181324391355079559711284411182362951916528043116999166553328883440987659618118601567100894695776336335980378271106231720370363935309411200453161274496041342818256062528939450188957286680385823799877227800484434913596208823409678710719875294230122334520106048376084993333276858629106911870105149412040445521513787006781361004508157121115535387494452484721560092268929286089118347630254160099140339039078694628825280961525484788906326375950321414052922066246342516497913578800065282943671295546852838095608538180700826664246066130532204506800322339886517091284401899580090474419717051645349780586911280734775712945593784471938574079395095537150632533293)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3525793483219698923553518921282,3477198972749948485,30830530399284500837703066202318406,28883389355890008686047255474611783,2535573237251032055952574424663,3369077396250109528,2476109802223759500195001869913,166173540405409616502141517418445842013,2535592586410600569467410294525,170160738040834823332775934248253662976,30993968323178136404222324878845697,50222871035883073488722953521622974315863368110408043815413719,308311358446291260796282841,28162535939584654334621967315117207078417037905086236009128763393137387510,302259497341747723753039863,302259497341747719458072568,112486950905,615300976266199766489793618488917308647423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 313343161900891469111702200352768883628766333927002960904148663724015728844488082201430671706174828749662699377065230906825752579944232186536582443091536661144347600154940957419280087304497781596816397910140821894772023899526107853161853105844809162577060959305568687789338665227963080334295837451343506587926200535727784846765627908488404592186197362175559086656809696924426325806868595838134949649697761351501715410629868088585766291837180832998345165257868774847349898334268719459513694841673873064189588504100653787068967714476460213208430471999545830983030625078904656202391632843911120695647246109378806340010943694855244788171740862900538629134804596837361812989567274463755126563021233863644953478496905587946242317995159796916450368464998945409358562422649453259632130558518408677628832433143394906851790500094551210294470551220427318912069860324862840745099635583681353313286854320373098849899849878726817908167156357573398783000523145974139071581584556500748941903133783782603009348890900325257757197888196870704043331516829378965726642312947408970475095623935504816808072444399409864074514266878207233708361796822636869722389425269245016163310426662899699476879735453829638850022735078980034637632181677699361304118257150791233744520741747547613829718911167455329285789826395651900732506406202961629776362997026301684451278363903706829895477537610588241931441268240305518693828743338915467560330917235342365192944166214563459976818537688174685187020740848400712111988236610044600630443064556729079999936513282942811545997946563235396768405500872770332456448441003510656563043303528452743169169788661465546795733816205400642108484490424758832054030860650041273070500755448545442851934184549406457596463103600616682119942594673363410327240418410759838358686940641309784932773267681930025493479188182051879307282960907650510819453615974206189112761787337827647314886863961404404760310352128032674692988081125977450803302991225006720175637113137652529736521481866272351608059775728446062875780209133552893647469537449627139089767356914771609558102410997003409218448683029107821365979664711766936397909868490836773207873753139581275768547132368680983106912766005613257701407059895343646765422344454774340622999736872244087857658203318519698553989035218191825410087994654758380500666798378559175072943733255746276617209791535443047112220615656597953914235219128262855529699426600101066797740231668889985082976368648229447498398259368856787896955615588333420150393782375738618297795952375769322491788988407172393987695329605535526179030299165520480819846956238989006697763150095011108443092304105125868335797166568329089623671472671320223611234099189648484328695953135559084326555357433172098924237790202868011189077070289580515465940214236024820594703225505080993173112488006366618217016672403586810578313857425344868174661716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93181390088923672619565805196524728480099152078874,33945288092232380033058,3724005335744968292979558852643,3050424501049698376993330571300,582750290126924,3837508939079100706,20040258774735867804634979870615843,3109856503267827205040684050727,5575817922198589693134867595385537426811922731,84567370030,6130721561997133240228654923853317045008678752767779973528,93181881097402421894002256979595332544586339822007,30830530399284500837764638853999033,1897368297227281353800411865300801996280131024849889336062059421410637730532731379,208403754498318452971027523634373245296961102547477569845865608258464218875860699608459775]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2290379822300433189629680728326241008568581899795400581203088726065204314395991178811240544213520596790913666116129835643676214972817935612391619677845296064085464380375491403823191241003545796231653478718339191687784870528591997886428065997104799944790775595004879918296445710727608321583759795482957397425309429417335222456500050526245020428918964077425468674151965579781925389293508142161945601608929271976530889596744398506364601294337280268675042001523921847650868237074017186989237429643036086257419946044225088900471654317719033642144144403497838818186242891470114386190044934469962617186021877016788334565859980081985790791571501060393462388395093820526621614789382458118109853639253159325736231471497732759394489552675426551786938633892257983270745273817060277871462163290113013924866546457401830589974787454647016158325648592923741767641112896735038306796194226435868196796239020632354226520927429949030150367299541307397741696461513914214425372874314723571429192313060866112845025697541182059624069467240607733040391720812659696562529305874404985700886734627738399320331045034543045329429551531087434451798867897327562558273262093116987218551938906396068825097973908806414306830503491776052731225770900672902865342838932686353052080886965560459731729501985932776331123367837729101458415421438806427210285224119337587378203945884430737512034637196486481622653048462252692210344092713218227490016769855981415576431101394581093067995660706909417319165288663937792976237892122400616429147098569201177037367182156259159032246072057390186294446327948530459705207285200169000743150870329094635603296389209812895778649372050975796540677854240023355360319352386298054258840006780092007326376226153489396103462514621888435554134824188512189790121227235915541805672974093620554111499625048814478650404424317102742377475154045178468394211355528257129799226803109858545294266680050892800838233435070839770120226745036543020735115982988762247681178710797474672212781249161150260730941668366582324923868919538296945633197609602869354426576207405207744755625382574083768606207833527449558416805272185763264288606579855742121872556049291364628006717146074276546678285441274843349513769140026708398064351078945407638995290431530919814883596981405201845270468023098760360287793613812585222871836731290485225996096844548864069144278525789223008871561449044767692624413969184011892765725526487101660647501712412768841162326722867948136156301317615885936458565878301266630727259435909461964263150808256310062886720135636525739490040092580284998953472403446698150457987755443078451435411749102758905045849099105817832064223259685782082838702525128312723711964062231041138514439491602815411375614039461381872611187210064638625523703745462737816060162134434230324886510393802353074507992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30830530399284500837729454481386045,696982703330828670541331331641151360608833,4630230433353574978,25475914766627096899847914417203827,3477198975970781876,30993433484724132335349618262878906,85080409585238428742427960376222755520,23204037341696174111842369117301442,3070237594866759871129879522031,3545602941995052142389607213808,25475914766626949163754738743683826,60064508428173338618707,38223563444901229505364,15968030544851175838658721770475794797763439448,6130721561997133240228654924051409219337790289560605207389,17039130625320153806761368978505144822160927588,2505892906980899739239473621861,6130721561998159118075229142248021124901459656123140975467,25151406184192814905302504451320685,411425759526002028505270494275959103940152371190207391301543308259,272501313364277985388503495721095998439,164178399693707779015753462259167243254,2614665982214546984629847993335,2079969996664017794889009357991028959718397,2476109802223759500195001871359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 63734607245356981182937273763141347394815307612931373904967283402640857164003318533167590305278452867053511044569777422578645687021444379088571810872533240494658432178396325774062973133240344776888431875935980317075928560744802124808669827239093525329563503242064074434953782874979127287631101371005266291205309191038244664591646002460389375156052726226782948050561716337653757889870759358912336219704752717224139534449224587767799528962231221039121915822070107063780919233188939313234097675878525263983481645891948141392486902238373357957995441922890895115455455072879555101920716110422683199089531859774925160080308405365759760614374815206400643581687887032713279005374814238506303186294607600196238194101352955686649405453475813574850540154679620454789965753022451365235248326532962728854008141472025827291340590309879877334733117337460842480298756397738337851942376056539335065462913292818555065220698127450551488001213910679806362247776814544127082483764459633302752871681679910917890305229111389371535989538200345708530784454096372373506551980161751230970273921475050763796167373108094137362313320395578733499157878527367256257652952386536653198620463041622743268539997612987925019856858206159132408378327030770938109894287003318365397134342749594401943094089969863804792589321117159364721329584522441857219787467587014607258429536697220796255237838276015856191050901531944007325591919203750194729166820487144150535656585391075919463157950566347569738874018238961109472391119560193361638663262805876051691578892835495544258587404522339093830545315276070213539626697097335915953271965163318473906770836205291215158361380470346092367078268934038138305885636756180750587254427700327577632306597303861912558312893053884661286640616077930333239340354656896640998536028686618608785661052129645733363205982289923999327412281277928006647046983302352918689056548758075967943137252712112579539030129357631747413088467592326782912143596689038240028367704939194415216354019646414960651311424378984418307973469110216929678353454320915462794479629556805164234574285565057923261664114897726269052641981383036250962023570534508930729970151711545183106861489668819009495663665583214669875266705551715318761411899639017631246119056910073591018824221644939357326461725618176896361865781849890569102973224302121166093299373069152234697756509019478179976919266985724500832497713458097591696075503351054315847417474542763900726330085928553734975922895032556157122431783686816732854877553979737440408369351583655549518750871582839699721196214314820035681957179035666557411932734090796958732346737348564627112397984300244985058244216698811358392603211493777202532358970227082602110795923989769270736115595928394198944093324196173216116493172728879235769251214018921178085316489109262361625077504706347817599753597469986844)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3070233965875691740596769238132,748379096923478178738849478009438115269305436512627937,36601673306234560228579,19311131982071885530319834742992102,30505942512520507714423794463157480,3119751561396466806824578526441,1125519960302917653041189294106558966558969309045730554,20528215235384368305688152761937150,18554916987880809282425836801972385876824108291,3733781919733707576651456392452,696982703330828670541331331641142769626374,18555559510109817453162122857941545811464334611,10972658171874111911096998339177421021108940100,2436553755751270367225032518982,27941639606688502239353321869597924865341221198786020626842331389512560033,3369077396250111394,921985396192463806251208749225414397803166146776444326,226094366044209965587738024,4035491371831504310,27941639606688502239353321869597924865341221198786020626914388983550487995,168831915732862107413519435670656069054,168831915732862107265855296737073475007,228897911658013603511382486447273841633440440056182003566389675147452485119474,416362473966997782701654031993948964419363049313806139027526495731,11330118071775941227980867657650159262299696628,229719520261562581226335736,1383071053683586575675502640647921906953725,27304460232294816525823]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6659821478620445798466079327530964546257216653267219283274096344152497961784933410343933083026607079213039948995859967849815985473153351340717111681950568915145427453737687977120843312262740565094424865542223903241882785063008142863466025917949593046864806480385029223758191889020812288819321360571297135078607456365442956967951122554584424732868949378271490837832705657007373486838843639298797437317806680521784271948280983672909967928712912513451563298942262832433936809102425374425203362791356788887347973309164697910416656097235718025272248804130741044527683293095805592758783689245348957038139592572455981157962943165145477334238576149440355272545001763288390225451910155670348681534918752095691431490993403681036232599017734751910665309336554345626155607733575116675158531622781873963835582526846424585141390946765530034727164323881030069288426518342690116268199007322504973636356416664863081874793954565360605253860326878014655813548775435589966078504618684847881508686950336765771094879495771006419487771106876398107373756383173520333065104159287223630307114748355483622040874642995370975865616274374294563486150079654456967025389491497705713494795878506771759199088447846397692572946368811530073465630174762229281652580843181105666197361526857836015734957462578973433935325590836617354724789507802087773491079878330058985914046740531261875076816403407569316417206895415161879008537632721426145216241027061287797476101686521121611531527946165895596083978069300799638780756445745306132002751572659236919636234741135555563593507670889067678540003422930653900713158045364195989583734720512143464812957668421416596032278594723512217645795814810275964145215370968730577414196850131794556436256407466579498478501216379238153344811245423814431764375700066682866689133609353445628640138705946682792319489155237109912590521319570683887476591565108143691752047510579640597853984802745901576995921618017806490199190036548641286047827444581341002833451502611454373391967890663494089102646600687392807081429016841911703725016805916182117860051576818029342812950993673543266697583074579217319762197599769771450208056222818229635350620782445970017527178543362421225698419577060832439270112040902149825495469447130939318912791787228328769245533691319268887820693786853474027976797120708102657328522818364790382297529009782318418445420378581664736690527891451442236235786652246278320512850334567482896578493846646209361051106337305224421934203420628552418035757036123749945538850819762654215468651011386455552882032050169403385429630329389261662300290856565712996606663857522333464305222908044783306771990142024405314763637586656494751266462361578278393853532849843111148029405702533896351442227303254305729904085443485898838690176630841634397020860739237690146726021142408994921920503353853)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11330118071775941227933719255681405331889827328,279288135557353130259754497,454574852247070194982989538,268409573888082166668013283,4035695889584271076,472702687369727457498836749,137757814835016980372136194797914899116792204504871,939964052963605136430976316860694142766222832213176109,30992789678531565876414271964294959,1372180688714140568184555177949721728790343,760352814552043708433832279557846980528051478980013916,304684728561435145441521501,2476109802223759458408728178527,302259497341767516307402592,104432250721,164844069486232948137899918196735094629,36601799413621734387559,25151356629110853625134670737813352,2232416505401050035355406680532455640772461,50222797398269590772140998710693083277724306182404108304428910,848832104050543,302259201437125628093247348,866424290094965,4161710929593577334,10304672454430535894237585413517176,63079919992796474721823203810170675734704615344048158765657997,5527205429641729786326110440885432759246707936262938289106640814124973,116242886609,6130718548377545304655407857429123819656871175340489158630,2232337407897719323949993558984027379052525,50621687325201198080533710013118995420897662645118853300269050,278654754497791493053420215615085007888955142776449300704398088377607659106299,63078522488563138083553064708284479830145423293096444900749311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 397173045813390027023422147056846076801434503391887512441317934471901064377914528812045712249756970761433206455143915186432489225964277046019735666655375485899714635307651220782692297468918063442533349723488083653375538650742180645451154603782924197747742288473611298572779434911844347107631653795691742995588513323328919167865576041825032429809493931517930210600937635511922359777908765072958408940442376962129491046113449907237096026609252941788856457030478072953666681324475888641193887121012656041121153714948136670499220949354600722510316137718580395267892872560634869765582378603844120835476698133708777280765429373383067348879511982936084727327099733982127049927570143549531758976728455281070044938960693930362803368557939274260185973368459089927219370105385484098750974272584447915291040346755948645513413641150462771230077955500370219030447608052378470061982299141256465468185089909847865935309755219437311843127885453589220639527712303568384046380003941571373499361109428324386857194759216783375442500267734963459965540154399448916051049606601065768010627649365078966402037253020794913058944719300847090719147762433264785399794554949436073760269100665302256062321163340570286923795689183459297821994346755836660055540962122399644711574679407756564119197284095025716220345452574601633069447376100787570206643968369198041479856577595617740478925978481431441682178943894508139006305445201858306926196235180273999878673337249325898312591245011429802655756343491314306461468176542960213174080910787484498481964969330592247319171853204643428737531949529090760814899895320092179043326426001192583907675230690725194006623964012225540187727175763663046065408665469704700083129750919364335256579490898105698896214251508258962391693033718639659197178626670475690767224799510417374898448462523283057489386577232009852753904293670750517074095326148323307854549911953025593218060053118943970397506443443649868800581312815328951471419016390982227620857387440234228614479964397454396184517800151741603284898927851330342440792341184238923529387401586549163723332046776321286946253559682397103718282247540559965763142980783866773089944200156593748275588632613057515513056899354778690614159129653402452702111434804023312092342938529714029345318836723867420059708201691065899401441307341595787282210310212686542800607106644181969045140429633131655727182196210530225133503849277641951670425582633504904924718861608388946416490031961500655831320234850515891109637357810650534006169227384996433048615955493158533991089102060833502211843308251539066706474103800802455494340217626392946447066421859574454982142952346524780003453137305981053818320545787355961212921271932518198095608677060341143192618761300267474783854982273190900589350452071733354453660028102332938754720922197554075632089765789012447548062937609908218205657721745528373152366673829707429877)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [111949295673,3109852876785516261938224771134,4558137662456606898,376077810217189,2505862676308218966950254981351,107114901736,313124479180596406437621994,62271742871950299058108189781223083846737282875797347672600813,4053725705950605550,2535573237251032055952305598704,33208048929988852330738,3793203039553154298817187164403,696982703330798953934873850656067734221044,309517775130387494726545653,6130712573030955904788409652198994547006800010600877830390,295010370147111160102138103,25475914766627096899854511486972154,319173093982479522598760700,37635375470912281030910,11419370049242648361624268570009117486297690373,23528615266908756793070460555342087,30507269711186178832010646824694027,374784861645812063100154124,4594091650541498638,2416730996874286876257057124623,101210304784,3855347388884234513,88860832018,1119225955967157794397414502676,19797810808792142836257160755458325,113558532374,4594166460014342423,96378269977,24502240312974299003035039470792986,27747505077725803496247984981848347,20771693327046291197664256910569758,275159607235239617200023450577058017570,20771693327046291377819240342892839,416362875848781080526856918260858719494443922298533573011134918957,102284243306,5709671416650001301268791019521783254786421100,3370398176531985417664710370122062293447161404429129110468200211329427,618759936399289431019426074769266939566081392435012990982666826154,508035311677867,3451284598953940571368012397023484076108940328103397906847671273304574,75532218798741385622488534517732780702697129143587615617823231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15974198389155413937425578459071855970270095649592346223863463439804662620517777604277786638824381722754186517129401462698023192844778085963469958298100546890760642449020452591438285510667389090593424721476217976981844005911475783208705132941979009826390358147621573047955041413594751474405032800426949654588181308428446914719974046525067652939595573001398989106129929083425145191450412031606687712480873966989959983058508073417075339553889073373260076613328314109665402951956736720056196683938673616295891650943157442955833267063517415169851217791168000702971665134210903694371045692916483215163938071720562243912726700431663162512721781238851413298692689317076745005930804260638212195904915718119164175672779177255924583146524491507491904249678046052348886157588281503303323267226448114974181620801910152853971403311224897985767869540775051981275357856001594061303332253998228368557641636627848631680387031484936457956690268508713669682891056308486004481957629448989774163035099821736577993646724126705335805073023110866599943559297675831982563253771030865105922631271195909097989364581389102851748103016516570521590061658157217312067613144940753549247995245311467154310495295745269890732598673937814307953151280941304923969689974476791323371468428541088218902939568594289038001679049166504767774964394434202236762513651889474760335402129040944016912224293547198484401492394281743267559363004495870140959423968649266861613917292917767123949546861218906404380916260744156359070656019231421344363330907515046122760046990847227979248877336782255005217526552513444953943505168394347389226158293075184920983306055923723609597399700212592840297342832540881338681281658832169945661625216754367823818855324591988340355164497144321534579542945387596577174136229275908402881609311224063111497930186654199823481226668933366125766901602831544003053872032303699358501948315509847956931813344635219289261644152904613288629933740927264345011174687176555101652214525678304872752776663956263131878598948509415912592241631177245684884781215050608695842317305066067393353589715431747678317232056365044945557697100723956067185950746199912679053038068296971032043571881101688958546649248088563632020736272680637428073193135609576469085763620796680334603758933624651163264647600283256450752103103788935799436911996441320621228977075255638658733401144666381833579265496924923142687918945876596091834706361959643001289340595281076035269238094480824023038940043860885612355975079768404143393051796967653374203374600625995264416730116632349026325433894472161222267630477578013346476212368459756490606303617165530980252239533107371226736552733030985015836120921926863865285143022142055575939687572191404657457713706576475713632422950563906682833393574009104652578041871532411483344944540608713993079989938787409091872622651955071217186984941381041132811274002457671500162118196104568744531620128361805219268239299861)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [206051029316068027907389840568590774840,20771693327046290999479480192479801,170161873994442465294372205366151098994,112547045433650366974024505520680468481831805039286,25476934987603656580894705579700973,748377999637567859471241412614692840146882205748474606,208709485307637860243006882885171327730,114097173235,3783414369257986177419018449663,3783433726238289540885537305344,149812393067934484545755346517851862398563823563541,3783299521305122776650426037015,2535602259293131190792034726680,466224338875161,3783299521305122741461758980891,3050387024349290319090063160092,149812526954052176143200887778259051266939618243363,1050918900630157589952570119499414152590129,3477198938120860466,2535602259293131100600671023924,33588789527185871495945218524885815,70525928975928363672140148672924151980977410192187,1119215073272697198016157266749,309513495017335260598809406,295012731510465797989479231,20771653708129330714904572409164611,36749823792141086241605,27586543309564863304951944952034121,4486097662754632522,253898207106916911752442084339136312143,1050918900630157589958030427802826217796443,559533422906281074343697044854603511355219476821824226552963838822,2535573237251068093545417585516,2535573237251068093537361277806,20771663609228988786815053816312703,2476109802223020797675859325832,3060328028448395935792596398987,631635859755516942799583328910709858907020,3370394883313232860733367720379395235402247017834575744024249240040347,1049894059179024959331641766812,8544966785520229514181910624359833534797196173154024533549498191795489866679493767324407761908735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 42472620746801057169315069501414705678150291072914089917539939317848692893125867913774555192895127998591955799629211759784505743915692411359409174052728495901624101084626876144939465009498944068706223889148431609630097308825550317141271708659055933971465485943707005957344964550089611729170908255709295790897691250570796125877542082890483778279936385589818380773172718094859011033338501860375645445472927177089073084222352646691056133606968740619456679967483172945783773124692041734301103305518796424653410263403745659749961734750878424688332242855773807105809377308301909027658395690745936777725311044215281334267853069085452761140124066672418119439156962640413628698744695318537767769775726673418088759635727644888194637898126492699307021124999328052997723781256276376612191795195998987609244247842591435238060342626102353913799399536413182810279158845759815586662987779866923480198658011781706132108327979212516919716990633062676145289859153914358109980104238343875796798917038226573166440633375958297152303575979117792369655611780355050585269390044059239442892379978283681595106122124545570931449279136044624822556835573567392167115935717921227806206365363384002822438085480817674481222737331109922474698055067650269426436154025186958050101225287851966407162311307586479308440499397245416186681381109432451589880410265832017893307303341805715745950900770353877497164220102608890221990574216956362892986192947267781545822028560701818233315756461687752381483891716386976625168512943083457626648932185023746861887055544814571050027897842881469580451981448723204014982534011642083524993171250259322400638255101616950011482905055130573466210271375155951075442198628960203344608725741050551393087123262768709718630890215240112648255803798541136564672720714949858977614039706870546724600056402541922163424203708134687645319936240812169178457159087870127032283264263273204367034371092962653011022318780472715576302544942319820576844506318517866538985237327678995836723803074595116456687158171356216420388671459868948824131798409645500787720205950074664667516459379417358157733386303891174840314376110559551326991332653838099440110416606021998886963899101913271994341041106795633115399256184956807260669925666318721274771810149635613626746352524241122756568311603727956759624735814778492313240261407318827221565102670447166222309849631459180852284875948720559429539511350194213240128936138652236605522933709300988789140615949077047831856262914024552599459758964793749974529363716742733039111743457197320546019687599517755732879259631741754838719936969435411140423246243067663060390399330774404011380059132721455637049884880315065172683959556219056814794601751666521773909754027577220273776381844088813561245394081287002722771895745720265348931771978016352953789437715323536299263353908177789917915669889323011754720968234606638268673642611891309993811889891254393305879431021093622544729245306705798964430950349938429)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [29856974723800339285940660092449854,9024255683240382517058891347349312962761341824216674841681,167502525477800362327216208234809537619,760351352425696921284074260388270780348730514559382621,2535602259293131100622416819299,241813648722548677512279373,418008380406102286569011903778300857489873359641997940910603023791,84413118002228051727808036518541374901,63078596096251278471014674327624919759555134318949564375086524,229802537382161477327034401460832488414543559339481318171161317279768356763097,189993019534807995438289931318160119099981816085654631952959624076164249720692882227508715,23192507263812236310843860742331588312729628147315171582895708558605074803732171929085,112547045433650366974024534545525463819388699719167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 331246299477838547343802529463047403737509672158416431726882649863624486271211112586339660629336340563174602329699824880299518335372853286076601215043056853835161000492280761808293794343919312567314662222693236376030954755482058080022383387363451570226938975106495566784975834525876237312014037472300947884587575371929056343487603023057268478041143707819670224202492594292003547014409298000401421562423286077014984810951286736138371074867347730642118724497368847357476898900039286673602374921407962354375191814725475007745294496798925236327461073438652307793938516576152856421755427282779346835252380126832520836553458316048050905751533832368188964207543700108264745833250145735496923916447800092080510449419595625342950867207635123940296263313755236465673829166751746048625394406952233562454332599030771316060449347119664956530346493622704204294201819286973216262449204789047355636270977136379573379221627475039128605786810291866980579288142121465236339894665128437662366250873395520585021774255180508033240868289892486182983793583701103186512866136693049627160124896163371324114169452967162671963917470680861524253735834605969725425756902051757901425393302967237842231286486206635904327102578744077878828196951178572831564992841080044944875724484404932338548118526987837581063308718814239617582640657398809175134040076827938887885614445792966154470812066194373456425222563923903279038883764182917494574159162088370157357664580391480671765816838473579399390630456168487155674629964242699457575416351634145133756095480454967433695363946691543511342973018960891991201300748174762130094310136331666333364065738807905208392920743968815480892433490388525989438345356110421611626936611696372213436523142844031061014249015740678772894852188095703575218525382271082779915350582136637920408383820394479994627836306467270752618607813762446512448048397629248208452257776239504918369986091490581392998168291115859401728305833576753993821699954306012695523067719671778993910567776064671944309396493761800013026692586458173199498334483286417876487710012285014503973448251189450359604648939506739685117564133817080902268484394395862410327192668023367091168505274776643352832018404026294227139857241813224842762250607399531077281875956033188757474619758624439596780014976898011720934043049949619062891028771518550647901166378114704337472396725957695336731263159642577038688998678579286111110902850571497615777979407695236794738014941344299942497813705370200618441251026086154677628258795850280336468322338656218635690867589654627326230078542652378526219559271548034677931386540314009058827969004095939934437742450514384928254330949168133240119368342311763852468156941196724892637318011383453917611692314250071414279379483008586385869177310843201148557457698248288387636)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1050918905497955712757753959881197102020231,226183924165553794758517758004350212188486752183606041299767322046088420439930,28052107998035804446746523836302028878540943623193109863345391690067654632,34125644742068864180339568830694081733656062963088019549518838190635464703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 61704187072123454230473273988664712471885753904507202582867349365532505135070709859437931140883229477704996251656791317703518102533564922323377653682578721795410809196694679493374041817499120224140132617459151245522798574633160507335339023080681586104059952456218931570896811481988901931598027756364624517255026963235628810264860922891397480503217899605885565517330654101972461211428149812201025196066322346038313212826605605883368891126622954730009690084198275129473595554706795040638663194749468613882971817030383045475074660531625858787078331610704140722335021137354189865950755541231010661102900458387159190714725351690999834185218558537100116988051027581678329566339180882014410024663861920944983410575144783776190023394855148169288563374963658961492810231195018972083569515556890795258247175197393374769738530154655085467970618162717604351235978912658245961113502204712877587600375352813356543437953908212257700473456069399957972958258328445819981519233382475123790847208505096044999347299458167267464938469545713316782247514190374630797039111046224832226051070226205049961279658001121698660746718804580709924233644670376101456017757208703760344546172693498500258427209924464858042615403217174827768456392583504549886312789375681077065331177762386986564409879370675616763946562029393341724787213203678445681742776018089666115505134663130123736266227292222991925775706095641881656081439106289994140276308314859010131601162029947021601522359288040871759509121699590858872234423189974755044543098281957008878656968398909549134603147711214905632463362769184105816187740027516206577902485651374045800713296952106481338269325032058854385621959432315994364856144042838868836255877756003405839430669859586067069343959246334491918717043739003315718491167379867957419225739806135279356301157819738603280880562190158535726031176101253230663010588727932347374539596411915126863123569974233706134583039020500191241924812217581796693956653839204938444006712686726484139188151952241994543358876388322664592982866663408047463500953814282561629737987912970025080130000317104478267652663330224482600323233174074073280975095931501966450381750069542642628483443990415181123368501948148093565549107811995747756765160886457621965038400483115703721689137995753077191104522276008960054970634905394483826594384987032403479389997858674499149762195641771954398465889608872608948827473176556199871608798115642199554234651231173311680009070897629132338243396551970578980228414653000333602538701166950531112307634202248989850574805069742474025733604824188898557104823255208405991011083730475061665904506909247227568751579551099208448967798327393863837561509143257686321529041441872940115477086822212985395481217251378355422190116942201184791977462)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [297430878405763610013022301,7552904364146983457522066698006055738119214441270349314153,8600633083084024581014113005090923,25151356629110853607109273890437228,4288366958481865786329352321134,6228810256810520389214335032380046426051859352566564829295,3855202235630467258,170161874024157863711621393336489621692,265991427100934532141824225,3070196483124643542324197964179,20771653682738346421855246325660052,102284048810,115170392514,112546733174202968273068356330497451298165739141577,108808341820198209905572308,588049140975613677539383123599038117722587,308310620360366529175763420,1393966072005901219524126948950781400529373,459410703171527897864092127,1388518230740618571661052367214966217619944,3050406367162404153156858984938,3050559900741495211062046669291,4594197249559837164,6130718568841779986536155129328402111067507086424714689005,71786506460144258936858119873542568431,3134635095102962160,20771653708129330138457019615295986,24502270023535241852161637049776627,24339961226686310250395827816446452,631635859755516942799583274856517872204280,113023105529,642528218566996242961017271830360450480637,1241427178920018265281845170991186253789695]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6293391950078768531648981015900543680948363254307740846081297676806646934819955729648623925164645244012414493031157128160474240435814186068257319743090356565546363502632678160462012381352281264266244241407439717517960500931737627344920137478812797618089672799953863660676942096110576029936251758460190053465843757882633289493183262447115586190368978198404340460068648891720054171122685195395747524604819544302771220039939656984024336371872882151906285879985997699869232295155420542921956663696065861377241952390459013306238176583423292492952566547915062252995958882410340487732919794957788857378591923124157313123829764096033304171463283127699288930306311826510340599878994752782811640742370313646071775063375790775278311444851892865487811402590468515332532163201543265109847093052764660626125608859528641124913877801638939881504483395640025956665128191826752930618986509358067229633362904514327816310425435657869755418878102235622849340628298053388151315740735834405987321996858276917773580040965979355261330915267948828854610873600499305045211977391576997732942057318122870317084934139094131614970556792634627495264580114103598842436877695781250737622929930867409259563499432038210436063916437175396395874666323417891035964809540261048535933600885295345327122713393430862385046629021404551541610328096518893879030606011772935550034319744606221679584139213018073526912852127309030386099385625660658866995766988080905053269679919040569350395151886736779305669748257099993302917061201832368403847794082933168935603778714875626370765944478050624946464464992121711670581330415716453378024944763747473505045986638617096987929186762315659252283049065351378599491916162883108877172953901764912848964430530119219725179711283730580192083867199939962697345047136489598634750965306693657224703675269261043583264400167370572886301016297729369959277112108613501591109927165712604503496410411751168994765939195205332915058391932881134711110202748063401284166250035847448132460307129768018700375121817825436656110271884783395071515686971979537626350488955304007845302833765649788117479917344705687981649577509352596563355153284173546638930725008407507546626705999738573590297930741510813967555130818123511574700151557860401964259367104291432159140508626640721804580545304405248454534862827552085403510056616039721859625824028298233688988842142708697351608139060362888832620289468383558931856615687588221298950791248062890166780927575610228297877598674959955120163590219789953173419415326696474766696167600274203464346238565098623287289952738892577626210896094906697300893590410140756387456460177059149740875936753554959293607903819403725804865796039466758999214890881906773021036859906283023549810544872228386695156192933944589875698808417899386572845086554094109513185422931024193014683019278377691542040928629518894428533001410325474820020978564600350125285450781307509170532182390473353216820)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [225988962712706653615750856540246948392,12668217197626220155342313316212396410123205161,102285621812,2535573237251068093547833899573,2535602259293131190784246823478,20771653708129329976184471011899960,588077058089870051169119714449497123011135,23205196053572945155724280219908672,642515589602803595958675721652855070472772,3387117599499919468162947463749,3387152659234150033340698180166,41764725707538480773705,111947725386,91354736283882795345610523999635522742206334417497,127330109599728720605534942922236027691950359078790834996980650035142598356246926673754733,2535602259293131225981238655598,2282725275166091083270186904813634772410745826135565651513034773305448504717392529,14005918903577455218296457596034950816995392147,18421466452886518600320529814019326395179514517,70000468035447104700504818743837492462065064070459399030685963299188600541094603358501549023402310298,70000501422469742340628007265467381992951901130832885628608090028099194990764987875015800240567401115,15178923971920642574850561747108645052761578702672471395644144403010070389393848187601,45499763207579667691010490321304944600100770755353014260946397432705891037,93179338507475033817117320135530559680874843912936,15178923971919206903742668661955696249142405002886440073887320936200292420360369781521,1889953079945855035730096935422737448243282146769501095582379897873697388551387923,4575940928966802196,15300370422270282352302254541218360278511241748730757860773622033280256492540600957719,16771489008522972374407111809215103958408510232,1852894180543290130400346197631202788949939585317423961365723140172491368369896221,110338685726,20771653708129331003238309365988127,3763624253295746788246847109924,308312391536045576582019880,231612340970122176647422521252529266528696469655234020991865317299923942030226,93547390327539896314125813884443561730573563870105,93547390327543219789882322582107824232862001806238,15543226269498134839542838707482866657458306059969102505744409243023879490830836612030,307100218765186205999905727,29518267666326742809537,3855428741468240834,2476175084217478150450126306248,3451282953449383319010024131833627948367640595573101849953429324643284,70000367906981720180230093023997606835210807370882671294203990094736605279324882921135064675050241017,1252390652402926761874162320222203948743679]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6757492479185697988832690503489545146137257134420032766392161841539004841721807929503494867658083245842774694644095946050644680079889401696581832807671245878149736559573010732286834887164838702166872323759515938566524936665639533613268543632976546581985629650316115786713883469617228355608164078165029036526474872498721965123068257555557360833668781109851306197565358271404527357935651936651556037685495806306021920232447112660685917584702442543405265489783047497354112273530593823026312396045057095375695972359743352901250390495891029253222521853552808204784579154716309744982461526432710226612531489224166212974409198907911283834230314387592520926291353314590064938124223558264804912995429168361581718111329965497508657318220055469547955051925510435049502128328265594087449994171275624060426344004482303373663607621712607565211334597345238397085872841442380837896875826539254756908660754410276752460000630681966082133378154842188904012575078702193961284186705356065388063023720496347845963262162676192942818950134495968833690271703297567834480805416135356654965523231967951926045966904066335850402684838446911248329814388634476254698885822069372505447117227107546557833563389828868163470139661629684630725989427871478781423952826916965705192627217003706196429371884258628808813571767915199279497587538337965415235128600779800357661683627995971827356376491140574717780634182875948292020007569486260733241018935980776051230654550214856484741559733935814940516026313067634282430377950429732818588648058601089109968190691142273180759096540994743106195943579123235527358608161474275657425366179221749980506948522489288686115594023850487432672090234715345378457133261643913252178107940849322516287369696476678104868480502739431692418723307870144536623081132956064983407993671510866324077159137107480357613076160086194257770583455925892771617036079594451711499243821239990613638207638721930481820827454545683984027413074485278837954437360847484986915257212700440043647156420235175937937787492667136265936565570340909529646033595584544561572266850972004744297176289975658701722213110355518038561098323565150920816115919143498918793752994979428541856029152949613526329775048884154320637424308041064558192926106268188643379866301645805667770699710799509405867362359570341370886995374501003085258858578993196948843363550466381976898079316608255266494912261160437456338862167804276129696066194521073990615433124258924102632357027466555174340087647169165920695140701463832424152405341186511194623648044683416708698169083938560466818126746013682090644041371693907174863524612542613682213298213505935541332357773274416011599759648136611355002735471752398483939752303418845261936424840731734569020569445526870524654108821380492004147587727770594736539785476937934236667169494007877814223911285011828129554520159701734728678796006366192028564611001940148610101300594935617536616711414719422835572484999508)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3763624267462900293251893181499,411425156286624488701639213698723860277432539438096301634172140775,156175039473763891415212417343453267362540663495108060643951643858538689353273280849427709,25476618036262660111165412687461630,3370403113045559277614940154571199671815290185184880860139818121608633,24892298075823470114744607821250288144861390507983038805521836418118524967465885023684,25013737119098895694592336579100066030699328381985183568578040322979257229090403302866,2525695109101813856376252480980,20771653708129330138457019615198677,170161874024157863711621393336489622999,30020214460022180287273054785584602,295005647204103770776092123,70000468035447105125522939846762967331353530767050653190117701093136933359646273814428167803526626810,93547390278531258649063806767797216843071328075263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 105113586817263161413763864700861742006615316134356683332068967088423209710434323135080962412414960203716685492108119596970482409393779137261191296159279990108357638683854648280215594783135234565269053780752873774428423320958955055622282077775162663724700716274976895852104680922383778004570678271393902042700108362396988067197910582829677685553680937526080581827098296840907683218024791373994280204548034911213342360848165544440877605063928538000533517767500799918399471872781590624393620153467153176949383204073630108053765343194907863771707248286351594487176730626514585957869611168327650697011593654780507246522775427278022076878755226587035226869936088233896675712680533007925179870171486576375810926765850822874314775412800915189513771125450573497798508017507516617214167815052661036911731903998822772963387321796127520078787863669820435801019715375922676675190157261389771043273330139543125647851073682258107685724714805445535870538741183808552851112082285718349444704353673221028487345818650202105818603929155464726025904536017270304142821554144029250357576675255109352278342178591282530490765512612856380519228286745417036444417132841415647221309165301660764152895158106968085461414344289367546438099170667920342229784494770568554916613668908067500725946503140680512346302305893047285699439355010679034627065324644156957298049112176480073103003149468424092437846139332892603824770155010267122071194999883576733970450053848727257976292673270203948554118808390102538419047506030083079692140939904225081108160755974855982517710489176901421148154222011732945937103975579862990433079780621963582524445772317499097166639303208998879343975306638256439815135909822426709276884637507988289335072071938393218207160833166436799043861142238149010323471735643439175217693253671561125359278465810065297859357368047183084527917504514866807484823754765677202000514415929750951187788395184041414125940615671004368260496508649186253143299733942050159570293113267165759824405381805801226812212757386337841285437017603850734076721201799075391075110409208793950221722491826549272580377309767859737156835526905353599275476706395843969978785389007398184237288162416998880555340770842799790949478906838420772903588706324134440359228118327765127945443396650179401138353699417529638944165078253971154383583592090829084367688866622060151216218953439499600543158443542336270833277435331416545317760176881972055549901445068274204005779216586536236053442785927778478505445912701259526149509536257111658016006068396950138699932844272760194422644715234969642675865347638996399079518232547628782159876354643416669289840767857354868623175196033263052883045497257187420516671246535988410312064052469329053315849343832118423680123253187078573240761124893595372510653185153708378909581195799953667831186594252461396)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1875131692302272187144457574343915860423495796656781706870293905030501973181251135,127329927467109380732246307715372852678991840053415009792337406014718486733725032776646243,1393966071762472684154863359450442943643238,3119751561396466806824579055207,573444380959072038534979749695256395968103723364620216484089878191787684718773486465892279582919079935621,419653080979381084966508743516734577749908777176125604358249168535,20771713123201273769947311000174235,1233273551681777023901272782107659046585003934486380194,1227286875599762311500907668148751079717304770826780333,4053716906638196398,2525695111463248951900774842033,190100293683600364851111315795809746611,170161873994442466327281771707249934140,14050798091643780062464313153227076346394001217,1393956765705960696545838959361300714241860,27610274859417827880393686918340366024184748822052957844792164099092791291,11419370057219314430353018077368489973923168255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1929669025288105079528145505162025998875670589094085723073166129237303122936294696197695406681503569896819109081387036701524158583433707126346556490799062450564823867315606790679357593982656545692926348038806287389481585528277776528904776024408636524832740542713095455407307500442456193434437866390197890206780254692198012202129606665874416262065858393255789128323300985262771924816906902333501560781906108622157658344962244938129311400802788374387888113592127991403510842845742112804373168591148638873442035050941659114332667510379336546199467596905010821464379703535415164322363068639282255061970172542731282702901976442954419842149124063864939188043833075973641417365420555940554229803423590311156194168542228006750451819560240165606944268140265797353009369739835202770877924690939681515368474681487042168718747027964541523296728404307551452894097090210814934365151258241906973271838739515282551373452989202370607989311021358011930477106158697572406302634483220446495740208893559142926195425093542139476511741759961176858573999304586490167025357831180528943481897945541262508991484581485831331069857782022306792779826558679624182013977064692657393492870717932964017166606083686366303184953115860111626120784236945067864450995466752518495857002546643923995206116918254539712824189134756872754064924912305508916970178285885951509744228162480168563595473199301882074479714602380378998615312749630147524544093457974329603882112218389585467672987572423432716772786036750827489403786401363970373084364856433131005820484505682705250336797886016150721249376853902198130611177492638065350142842701066154703956141733183670606570307864260353818037789322861665197097204534578580589488857808642074540497629206421124449423823683019609403275606390582907935347645368204228828066869614966699268127702224341255304956871825926038886705181132832631643956374753464192205367333314641848940902949216595716011209867834404608255372902690873529597630522188087006205498421822954878115657437285742557978774716359434641932425249576401967417559372289650492079061826569076348393626539398617497004217084872257928925054678656216142246273496366165968268730746161616854746884422388052202478742708966559982466554407853457484433009240905575854013501062472303808547350207891168299744966917712002203520166707779659454002875745862353847987784650950411484765087491737175349546422222364460518813626943034008809031199400704088366840603901719444791568334181222151288742104732001504674479023145566094451696606184409864399640004500590849838591769770732986485325152641722878698737103107515654256194362966939793152747211235228526590330431717882280879343998586339337493803521788901285718815135472724805705137321053061792615381015642549420999968679586265003919352423215883406771632361409972264690442916870112528)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [50222797398269590772146443228563838031264050680533884488564975,1393966072005901219525602454219119937831152,3555504044162548045752246092020,1252323525821113308850080198654436314693878,78432646458880715076033638846721900928,904026463938826826590348542637734713287564044704891269,84413118002231678505266880406065496488,3370394880300027817430139189728814613416821320509963424368546010284534,510155831632047422398369784422823610349593740313549176607068897791]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 21757968233316885911119673686855543672190364544361643937759512809478755988895097689397644969754759852880394015012297218723675527532545004766860735844209914180987654791801454665010184486507573646494510556938849177002225296053080636780977810462340335682655364503428920074623981068935746302411373814196355477187953057127804365274390086538448465870403386397380120633456671266329296063499104203217255388617837018450574961775019108532323543692053171524402452460221354861499868713325066965995446946160160635546729654389396688886675947033327849088302077597013282346471536365391879205632434888860278934828638435066624108758981491962903047462799955129687730161213390759089301039568174786139055565497471074780516758173162431228221242662206929830143791003271467447927687064887619197459592309652589314234853323626530918301957604983167841879491405823532024174138977118015140621494748558709828610101625471819634330232596087672861825348185801263168298100959401146875277073049032473156912249187094790087590388827746139240258198272613817536751442363273247574062529851094552669953934151348570682619413008995328462559802915238357766143664175615574761668195186690834239220789887818666755677852865856277553208025171763012378985468544662557228476748612492994723730125567396667430094511502020993772344506821613288336552986539398909448229013337036860410690128526343499311750467842620038723686474158056413550797645273415088332226928274273907779828462550760616996053726587416537288854770991765014618465536815636221868789962418525186430666773280062762267068260539723443443158408614914325864140585423329417440559115050677826021690690651011323891390525018290639637489696732715717923505173398083213058955927549384572558878604278149915966221353864722643882824646250253757349826571781878461436795857854996711931235350189425952689598221470737295030262287162657832774777789871543890125994095178466564657538480589562238555529707817602773384946026452032355933776464168565997787452588057172449899487675691625549408385252731150542582018048414410891556911060422346837706169458362404623973902659011283852802811989035320070403013661735967590013369827071541498174069491770930014212969196865579162808017457736510912645628206042242048172031226756968770186434188119936461527788711921878568953933193176748290691936991980180696275001560819290662348345335977779925962962309307957451935572671523272375976599648732675796999745158360158937090350456051655248177338426722556599600453651240555679453196463521809033565152257689819654519961927813449941486551020919054024835251824680131342944741739783627197649167539950816792008217907803052723518242815697195386032616800011765813717935472959379133241067915681795088351355095407211164869400868799117868955239997616196725146397001052925495221967079817900511691014544)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [33207742636835680076321,411425156286624489432390037808693190114290371210231530370429796998,305892768721132872779907719,6130712573030955904788409652218732671337304421468770583177,27585315141253940307407638193160842,3440877671008912013,102820987534,696982703006131824495057818981187177661074,4449958879138988695,25151356648453666738968736727515800,25151356648453666720943343101756057,3070399609965988300788579680932,628632963767736588618925280890158468909044787309097498895269413559,2476109802223759500195002761998,13827823316731744074412860492562149935741387542,374543201122439297109809773646075942442919568254467378652002321647432277607224,3783299521304672359502078395213,6130721561997400892742468164252440887585735718180310664135,113277929338022908812024056171721091163050648093642,57850286539813209785291,36454639629449381004237,3050464403865959064571037172686,2416750342048872217323494327247,309520579395704286870815697,4558164037853529042,27747505077726246326192145067983827,6130721561997133240228654924081119782200578000293501518806,30830530399284500837729454212957143,11374757680445211025171743442098109906674500573,1039014185888330962630290704776739577440308500256903786469416710212696801396144339778740601826,3370399822036591778730253378020516613504835722468134177715189867791359]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1784241910590770176401932944201887792458142074560415404995604236710103085728773113534021243239580249551815417316649399493378444981970360713069560851329719536291709002889143973605898125230140030765830239624382984679423216752594085297384340487922428719401349293706492563072157279265956810867146700234420114793274130674270734965447478901838314580079654116067287754809897130854778488518248769047461427727515618222821896140308876737346530595052515985363104325096145544917849260855169752334869582940120759024881343175696087496151783236977649622611370902482112088554680589533827629763592814844332921676722155009063654987528107480641445007183821898379054397528805270675933875905806592616577521735120388264508774032428193520515067749438939709717979028126527579538746608744197734292093813070108613557050885465361822952337541411748494131091232032779707430298403825149690782901694009322016210211044352939528910363922202921164587508671203072831787751931318393062096271379648523783562815636313548971764825761084883769439347502735475828903722777829099056296429392415067758106388615155929975721204532382481155512406984250213812602120991417532667927735093716030359859599363424502981469591774990725356511955241401327164217775196807909516924087784801174111713492431530862719177235176726188779510386236916091254454851509266999781799358313329018455153020837907160503766012244084385102130191867381165037619435959875968283989634116056246109383838028966000787806399659632693565040971295065147905379870112190970875937270573497181628724270941688304061396506798789112962742745391427275892426602086655965411325783163975092882618448914794093940259563001293589826416046816174687402886011754503298504540273982922161863055437608036252354292854643977955831603003285627900671189617151254397686181098326656120630841069373566652788870979528280809154491604943321081921694123303981650993230574153253281205027185699470051434820768382639120432917617136719407398540867646311873348519875682413084988747929034307006024672298834032328097046491696549836769585563264762862958185967632651602858345738509152670622552442589109928657792184706159141675833407498965729125149525526133724026128227874594577247890868798294664334004275201348931366217317826787720888689224151450824454493580674110758620283918199679210204088662234073975308738832720032817119687904254617810731501299523309689553412365322824675156157397507228548694823594228910670401705557231858106790570366289706000310905573962389799733974221576841651985158483360542369084723377690964334885742564594213082975585894616534403999013784691490009602331907991650354556093201855989198183295836802264191161255333922526137628487603631403200990297473962969896449945094891786692603128627919025628897326475549890920518635965839892964533339440184111987800000066917814283700098935359302984389281524626906028960803197317609362817979894660784414248273244)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [18377159001688674459557992914692995190957556776,2505892906980899660073293759529,34236032279903232830311593759794262399612419425347303175984368073955689585,2476113429001218344082526880904,927969514378579537573715201395691803839730260907836666,4341991255739352343,2476178711290643473427032622386,2080011867345974157466462842796447872042377,91354736403667507198853763850723848869470174627213,2812770241374834219821772391822,3387146614605051960194824258960,91354870229920758198775033580888965385214299391377,30507190368170103677868103079576981,2535592586705766489045004109212,4053725705953756573,56965455423790133953950,3783299521305176830842949813663,20284826295958785691728794496058786,6277859095045924177114209018814294416101177098086825772451,3070273862641348312204681233829,411425759525933183008160994062736270419858527282803961780950975912,158196387578636864997517566537238758829,20771574470293639006201277164832174,370924808829119518436631651119018149265957349701541675487054827051592328070595,419654487663278793314114396328625304957180941909924446201591776730,302259201436973890924398043,83570145842181679585315450663196524257572748719100260104357341,3109852876785534289526578071007,78660093408,113023043041,2535592580064145889987690710503,113022518760,19554580369218378979874963997869547,696982703574168051256699809261694903010796,5527200492525407091089746476971212091922576801902674206939423069357550,2535592580064073812629827601904,3070233963514508496958359455217,3763492480381408725488492266994,6130721561997133240228654923853332768423031379028478707187,70000301149236215794492454508490429812454752974106551160787478174559737227205676395924524266673391103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1397817929695764334861775320396044632753655005054392844220586581184785877082044278940170367847171253813469975514432141476828093693325833488990729939653076241215739132522353422125591005440164741880770278231152605873538879494730682270690513109785768733476459774536150217943970153644552112257283514238985334496178216709355613369150575783493587517341598905430413573012182871344881341528557435313824352963298757334980942458545446643843739703000204509456084919272205186923046478497937744101241745405370695671957209133424468083902515827306144749641159652471336126176661423220738566241925055805812619442771220178509465870826499474626863399563450558589964543142931614677459094878625640574797499147163050365911854149177181783198022472320013113678445211070719433846729357154351421558953243791831073733552892773081689618186656728931624187817897804443867632760752988154150818644912657822185979261218507333039125539359143101583283304075960210192287294180809089526471809617263400994280157115372064527274982602835345467737628419613436572596078179250236301581703152064654203133401569462741799629594213911061074523133206545869112887923058136066854506608769608965152693582351415961632051646928013602370490141899073197366311095511527474410906709732342469471226108687035643510588177513981033655493409906028456252572706529197852285236108461533856783159176745746786368093605827560568299986783454394970592409801002108441959148060849944306550450707010071896622386045721248639250304736781127624924378771974665012851351679071315159555179481841029262281039233261054474084035652515397134777156641593787919628252449729078729219459435724339790383432802763753908108867887935734320452075571295997042806518330390079469246249501664946288518684436008423419175129705344307361369090933696800523798956561121622720043743792597740214043386974623351420535997295108025948967668863191085946385242553910901870561577883927658907111929903623129109874740311603690771223317373764943455486838059215528349886498464108493611175287902809196138640378612507124143634907281764245952128860392455919459395876956793779460780929745610678430089612558853567714257669121289677257638560480571632776646319027784033968696961994082684141530476052902822892722349569730175565754454225847219160541281412422693119848221971936267871487012074124079458490575537032060560729944165030488122837671065666358271935445678137812847825509068808121274525633514197744095592111196585130485138694110384539607343999970532814627627932508839858134707969862554825758586782747508641782927053650444628472894474787965759794006354045851563193298644426119084701330182331258555319387400231826633074682823488212263857566459081434665044965421761738307925553049876594689654166141803466508173320244755911866553639808095991622575582271077510806760582259357090361652332512743369837675818147147046880814505704734644772788600542305402800945124395109038709819129788503417263460242715474619820004189045228507017)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [139587233524107021248987513175987562751662451410667,9006469462597277129992961671120623,302259201437125628093253360,115708249997,35569520432581857265554,4630195248981493651,302267467199971058545215380,120899075936034176599934870,120899075990083970003453847,3793195778471064201276532017048,5709682305685904842409565089494804263347341210,11151717557362886946476155401931774215228934046,4594091676043069343,2535592586705838553247386486693,101554786866472840134739880,126291913823762466639277278804068452267,3369077396246775724,30992789678531565876379086517946286,302259497341694940752463792,149815381770707347295723908393977657302444658116547,3369068598006269892,4136021249159167494338310000994199721470731806118102816076468949108028527029184268729892300518280043088713900757384775668,13685223368699873479405233477877783311692542731026433384586055112612631380293506454510373568333823]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1122136140025626627707110414957078323615389253951555056217318785568033517760162331146491956147259475206391774181389960660241604792814054412656324973769695870292658348238923823797444158871895185597693258963450405892502563391071687429571285290661620631423710439035315988561780354971649574825865282059659790407481218886869812445945732864594219760648995444894062418923800139218839915334715721656783970852814349575253472392173394104176065340271360926084451815482402946849286548014693191481041931623850107404425192514805651226312262127217305079620364823375871579684396506235187677065407544594194717791406838232128573829490446195476968367189237754061589736666054974905197589047207115605623208265393774874936920007732211756835193718115557621356186115968477808691957603495585317256206464146025840535592752618171259814678197517435689861290572452163524711472979797626332467132658817633108633770834917764555889738415658077056030371298527242279017654215437171886629178366661835725661466263827621605852072185587693345452839858892622983669799593421506148943349843910455838966908708352427766338105644213888732890805262562782514563305249608586750493920160180038811370711246517750230765975462017981257531610132634310556596266179502869808247137220578539608674694555980448475138869508407708390657762335955775396072310272199689665098732646167934001697414565609685021757371680045735685057321414135859123920486083148279398771469589731813333668722592197811368372280142955055489239337495827894998035525123622824935430208543365227405293291037553865876986192281396362423891006211729340858849328716538529868897694264708166336527095253069120378754652700009063174326238194953962804581779035033823324825221522836220918010793832615910151578416762931677229233196152596014315540596938402755394494169150175849810721348553880796120852652328945964020809144549231693722501272599307713690361863135296739348387153223755678611880379990353607740276467890073346145363408555467490869050354926970617005310100551051374980670248289810821345104440357458209057088263840601987324552564381921986338630952861371721619955760487893660774387018853183145061930199175693705629313496491593232616362812251631935032236889334073392085263357577965998767786474562249043268357254225021544125096663236599951256845358084935417597652451435295268135506099218581353817772712832497170250039492540337110102586390370332947621090088198437359546562977432073640327534544891607643984654752629839445505586944770772502680615461620304750487331114279692814101426880156980833747304085315104760151967234588012428763036074331055162976470763171439973175905747797953970669355303286023207211579255756875664807818814104776165660614265179401338690416298175787352585218018911088402773949150722500592179572175870240553451478833653104567784757552003391000399038083082550926887253931104717220934875001578731334022734543871264)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [5527212011659910106129162915083739735141521085020870422261656681367580,295010370038993982719674401,2387020432536822460557791512611,2525669716936785051348640909349,2525689059749898885415436732455,2387020432536786422964679526440,6130712573031223660763350992770526544871360394370368587829,6277850115214355060683968794978750247682267148989635414070,6130727548308464212043997616515780264973346602664102381623,51428148143835997281554830952533719060975469147652034832025656,6277865081356496760241977641218016924460182406261389314105,6277865081356496847354263572978263571084081908794051446842,51428270746472422173547910579855470979995586266043105970669627,6277865081356496847356922678205011125969003933210513164348,6130712574492814506522889947845980420265704102846971693117,6277850115214355136908548700260463749608678582398970677310,6277850115214355136908548213264750979351083020765995124799,50222797458140738014263888946197228392916616597360697394513984,50222797458140738014307450407048746378678211204633506682161218,91354736327444257008563555288482854492529143498819,6130712574492814506522889947746916200837167593499379025988,748378000217490700414733895745093881386099832967055429,28052067548241570928169026650901869615813547056236700715868676403951749190,411425156777085927907259271508797488303653103797882863789905987655,51428148143835996657090393962965846679827373536049673006663752,51428148143835996969344396179263001402101603974864383327782985,419653885036983286977523798475364302333969954267054767037264611405,2525699940082239386073912920143,1355845140690974540594698501302446861043796,370924146180580507687728032937660818684030746079522280369835014323799017375840,1911606726310196729210108201080,2476113429001218337484919359651,309517775202462680950524068,309517479982376745077557413,3675253993133492390,85080896392779479539679114294409545964,421299389594304489730497169718638355654039302816484246920929921261,6277823170601760645209607330547088672778678560923004684538,11419337386788289864054925549025337444060121339,421300393955102083542276726372325198587585739675322907130527926528,273244834624853291473389829,2386975699329657326732950685960,309520579305700488205846795,930964861716930720564104907504117656496488217524848917,160191365525838453668683377124073621784,11419293828651806142326854143336187789579143453,2386996253282308170458212518175,169496124072522344049376725302693579047,309520579431865049446631721,11419293828651806142326854143300150196467157290,3723874771756449871246980303148,11419370053896082270756466032342572712672020784,85080409565427763549958279939491350835,2525669716936785051346493425972,229719520333741153487636791,4161768112786196792,1897368297227240908943897467368511671411370522965984992512986627127631206168381754,50222920075746227828180177601067836045701671368697900149950781,50222797458140737791256436960079482713545944063981403095353662,411425156629951390207367672660513767964543660691393803776100387136,50222797458140737434400943017330806838205636426972303910947137,2525689059749862854419394513219,23192462795127724024754856032184464613394750414602440229439116229726118415257132779891,3783299521305122776637540649336,1143455870782992583738817482610386849935029213247293819,3909597323738237334,418008380357002566154506115262371933296216645841433670764700813720,150546087851787397230952756506437988884651192109496,2525669716936749020352598690233,1911606726310358863199840782778,28272923439567195004273828810418195548890822755947932954647501087027415536,2786701297424966100075174572355498531985546804890285563736413485752737208729258486,91354736283882795345610524001406410186477128043006,51428148143835997281592943907100466751325677557965719112174079]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 12500735677746695717499364288205243004266755291559308998923565251315813588256942992948197991951798872246620436775040575988611111915338677865812083456720614823389137077897780709789254576542687911355486607151819689409951334167901606278919722042629725119339363856525117004758659709583567708515503007268961407046373324235609090114932302983832265934314654870982608933798130496984644798321817093254896651669108366331933502277959057980767835251128619510737937511398306390501620317260236635479844335212653441879783425640408079174574982375943593833709830487322402015391201384582573889833331660473814464509868667882774630732094312322012563975112822366633115844431398160675940295625251452058611905158196563341727029111956101421627669539976095168723013065481481632826894049897747750658004650770680542168930928233515574091191334618814637238440654774836982192025891313127678143472401867356850617773795085370908269080020674754660035619366974671594438883900201930128080890620003066079133814667876248677815179781437826201356049229240173508408346688458539776543718875983144336399033188287309355372361000772027151513557688680779297408688698536608120322716675714302352034350522192315532042550356219144285349075619051508497990839555504315265723541864961090284552146636171418565346632305769535129933029241838244120418755499752366604165583877499999570102308757133017323731038894614840024037429619835973021215678785136979946469377937344488883532988100863014444105125443178951569937413119857021669503641078131940785101512527316057444905291747465353338100770241457632112309459270490263663975674779456974744576460136630332825153103066449008513457339771712270061254686179889750683895364908431935178712020032000643376417168147352358032366015530379323911386348372483597904548689817525209658911086235694519050046664505457462997568016813336700626948145887920324511825384374006779044856746486875796668351786049770730250650760275304780267562337176860199585251465688321828555199893912822133302708552022002600962276502100035563770933281419165119766647395760626272674743679241945532249734064740304115937389115988141691037585646699572853114709035879497439357785539957572047298476881927427257390704502213095064512956812084006306434993336788422060349397778540539107734713973606690992537923475147975858112566592815094005719499674214552721677787496558531371475709265719504863667275199672735583766450185252579562417901668853359858007204386019076000451715809125131908978922085002369550174467318518698372036950895694582971296844973173328839214927000625501412240966950269495127050963536885924448259483023318316951839025885105060817845547850295601738019454975651721893943035451349891461610831949971877014601485316356774809642507227638604619499315156588469258640429165320149945557898097266919057451988191881833954025332674930354438162381085255819434017004687109199874806696896832366576390609760554936081153167047112127949349834353465499206389124331488248325832176027811257212590891878263194622374806093949997482335314178438104375281890676098263388520449661867157539023775855139228419080730413354661980151519962301017406709456721009418891197343378595741730084000)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [51428148128865835385909952046625726852010542093328352263457282,3909388382436477444,3909566512446982662,3909388385120832009,3909460959330716171,3981454775251782157,3909566503320177167,6130712573031223633532785459586654413401507707718825855504,6277850113386318364376991344471715387212715510910183721489,6130712578146568599846822388375006789750721964113672194578,51428148128865835385942633777305578287500246523013484401838611,310712679785004512639502872,37928667783088624912922,149813597041370567638409088542665610436594525358619,3441027209422129693,4629977526081440288,4017487967631133219,6277850113386496781227615493225769414257487782384653486628,4629977527157017127,4305718348078336554,4305896475406322220,4305718350764526127,4017487970317322802,4017487970315487797,4629977519638989368,4629977526082488891,4629977527156230718,309513052259448694551628351,309513052259448690256661056,309513052187373504032688705,6277850113387210405073968473166298557242212529952844859970,6130712580338999472693800914434588065869918765072040774212,393664356239941,3441027209423047238,3440890868369672777,3440890868370197067,3441027207812041294,3080783218087512656,2535528505666171383164832270930,285334240503047353600985683,39192742484,499224186276437,499217473882711,3080783218087447129,3080783214866221660,3008725635860744798,22433961288877906840160,295010370147111172987046497,51428148128868027816815480755831637868776365719814442770418274,6277850113387210426857358490682268174523436549607234652771,6130712574492814506519565904201792935283351052111341865572,309517775202462693835426405,6277850113386942796135575412268723168375178000184660118118,6277850113386942796131585943389709218152337102848933939815,4629964325499456106,4629973128035977837,4629964329795471984,3909460959331109490,3909566512447375988,2900529283440003703,3909388385120897658,3441027204590291581,3440890865148447360,3080589700819733122,3188689286016158341,3441027209422654088,3188794843964328587,4305718350762691212,35272498801250775026317,287752387290181791840160398,287752387290181798282611343,229721881805248148834568848,4305931677227502225,4305958048055642770,4305958048057477780,4305958048057805462,4305958044297546392,4305896475404487322,4305896471648225948,20771554662042018423106774143879837,4305896475406650015,288967806904016967266978466,4305953672291437219,4305953663701502628,194659490793035626886122151,309517775202445088764480168,309520136601859309996362409,309517479982482315373726378,30845982844473566055084,223676071791196132978903727,281709233787393999862155954,50222797458140737434400949665255657616155902329013990986533555,50222797458140737791256436960890996975138925107867675392658100,2900654627765570230,2900637035579525816,2900458905568955067,3333052994590624444,2900529283439938239,2900637044170574529,2900654636356618947,3981536151189998276,3441156977833560773,4017696894975232710,3441156982128528071,3188794843964263113,3188920188289829579,3188867411731696333,3188920201175386831,3188867424617253585,3441139385647516370,29517979400753062628052,4269924866682538709,2792359320372529880,4017564951967124185,32173914217384145504987,267204780931709796948560606,4197796888599218912,4197796888599284450,4197796888599612132,3909566512447048422,3765464540254849767,3621327334833539816,4197796886451735274,3693384928871467756,269622632606906276981492463,269622632606972250365348594,286549955228785302863792885,3711282790689393398,2594383459725003512,267204780931709796950395643,285334240503034159461452540,285334240503047360043436797,309521907561374371651930878,2535586532924921348221964864258,309520136673969680592423683,309520136673916904034290436,309519841453954130643536645,295012731618552189046377222,267204780931709793727335177,286549955228785299640732428,3675377153470548749,6130712574492814506519565092667707376712266476632212687630,227304030166014491901709071,3333000207026637585,3333035391398726419,4197832090420267796,3675377153470024469,262366420385347147490052888,262366420385294368247565083,3909335605878344478,3981659301863246623,4629964329794423585,4269685155697150755,4197618765568101158,4197618765568035625,4629973125887445804,4629946733313411887,4629977523935005490,4629977523933956917,4629977526083013432,748377999637567859472377405846084513610808218309282618,4197618762883681085,748378000485039747781826215365989035306989747883920193,265991427100947728428845890,295010370147080373776567107,230923574501343532229315400,4630120480041356105,2900654627765504843,2900637035579460429,2756530648965335887,3981454775249947473,3981632903649839955,3981393199377566549,3981454772028722008,3981632892912421722,499217473948507,3621331733416987484,499205662722910,3729418124473879392,4197601170697636707,4630221644776754020,3981632903652068198,4017696907860134759,3981632896133647209,3981641709677202282,3981632903651674988,4017666091199187822,4017666099254086512,4017666099254414194,4017564948745898867,4017666091201022837,4017666088514833271,4017630919443565432,4629977527155182459,4629973121592478589,4629973128034929536,4629973128036502403,2756535047548783493,3765464516363570055,3765460118317058953,3765464525222464394,3765460127175953291,3765460127175429004,30846685441210545359757,252695900209068110098516878,252695900209068110097992591,4197726519855041425,4197726519855106963,4197726519855434645,4197726517707557783,4305962474826910616,4305953669606755225,309512757039468324679863194,309513052259431098070616987,229723652944902799149255580,3711405951026449309,4269658764196858784,4269929247278517154,516831403264931,4269929250499742629,4269929250501970855,4269929247280352169,2612397857966017451,3729299388222622636,4269863279802076078,4269863273359625136,4269863276580850610,4269801711714323379,4269863279804304309,4269863276582685623,30506952683683298844723240940555193,2476109802223020645934395444156,1881896164923706841170562730944,32911261507815740492738,25476301080086993326602535302843331,20771663609231055453000540010466244,20771663609227956093685394266278853,208704292347160039917571865428624853959,19310735835213356224248912769665994,27610274885750320686396157782487583854126075469091727300248950417395272654,11419255707056040893447286419326240565765131216,2535603467922793871792566586323,27303793582970590907350,206045836355585375862758753350890539992,411425156777047013963682346318238204825856430096890193852807957465,6277850113386318331696591840103773735999715126857631976411,51428148128860719773247588658309881781553689070955669432749022,6277850113386318331695260664620287155194913884899703966691,421299389471627016383380910270272258676963066994393286660627024871,253898044223660273413921256963615181801,2535530924108700968303055031275,282921554708838234358565869,6277850113387210405073968473166298557242212529952844860399,3451284598552034420802687848585857418156658359242240838105615767882740,32026574447600938798070,421299389471627016382444246291534468137098677459286355467380116473,32026574447600938470395,282921259560937452515380221,50222797467119107367934012369423156101852714392767893742013439]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 17701529648811320041033669194571298569311684360731270420246741520426290479313268280582704388199855501809618246108288861723622817133036801137278895130288502538477851749137308406271577456726920154244524749549562290215977280110380183332604437474374260165432239044839753476569745450358441292558917224084927288101875696119612915865653787927522563663978870882382868448274511746982230285496473024149226197665841028615619736153613637889270684218993824007467977285035922913843434058450134216729307003254575315818807837340549211800083051321137570651226545840093945661404157048476096751560275928885384934252113299986371659485849261980391169515311142449949216542058647944389754147429716245822352737672950285847279778142789143421403601059169032287113918081259589171828825934670427125640077048049895344113569515469828256147713503479808374085894690353508382752033173797421464768338867357564944269202001542290546145751740726900320071076049328990238104539970436147295066752973756526658610900569048790327200045461194617843981308929161725150990515259119843197719335352889268418579244064656354293032795213811258030319806638049443519495729001356709912772373169228830985217646721011341272165252011026854531029372971733521754670208180274736101048665817747099658616747981250353983310245772780612519235652469245652911502991036143549285016616485491171591829578747909708105338819959825567039936354564716465502927235929000487122380825013865426161634972033622564609983430559912965480612186215986253587613909318059020082376029007214711314822548483253977534644335457368103575543647771955583825413836884468055507885246710093036266043950481652961651822915593284054129504786036121684783102555070461466042456881656947644797136351156283953536062745363932536347957030726459333104400784725112804141426850503403334956053053197397474947208553511963210141262794728917948382609590376860036755820058678315550145991715071499534115813141689150308805051882625107282383180133739700254260331198075925421537088259840283400055396724102926972156600820749076278385778662738513789790334504032609088780923235516026046138768686647238708276516037535479949751292499846401062979795348270921068680189107547871670075350067721631127624555012889024354987593839007179949189597661492342226980380325196366818116830184193501945540147723802800728405107675700128597758504451261764484284272307802434375153483198586102448011026916062288744677286285629447870175815850713761595100246557858217011998779857033955869017530077658113472581141808358248976208548820335056604285270330368467338861463382329020673091804707044137223540250804100952994570581563976707420361317855174683504641446477157515725559955232937154413536423729841995978012251831952063296138670430923343089494473411408560182972914860055549800207252277107298135528661176076719116148184033468997923032620540204982927733591600088139519150585763093181433905318045243659680449398367171136067626896264295666258646844782751988078920522563246781374522941134229518921550414956575354281076635709419157429937890410892317706736381095931250811670563839765931536239414802580027406510659369819835814858773761317322394013025054198376631593610906207211521185585055863835463234151859429799070600146377068927226164687974075692558644888553053636095764680377784448210208467505094767465078856207360418466656281230187267712790891960612910411888442950128010004194487205011074379935408741719865883284054181241367175967961827269560063474500039797724943096822926839685135483130785342971558025116734963608051784006539861961364698100711832613294158844088400467907542916283708461705361525736046614655176268449015135449196399903091789643856274839643486022681990048284703180877782191351103342753684892185708598549407698956482457420233598133785287117332119388183394698800426404079166114164779861116815509529859829166553472916131837)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [50222797398269590772026651870732944543266234802776630608776193,6277850113387210405073968473166298557242212529952844860419,149812437408066091144181861755106079552242877647876,27586226269962689858565979924745222,904026463938810491707183417119108673490792099674803210,226183371648350844991529974658368945367222915020604342921830628523833526733835,14050798091641102467433205600918076169614085132,6277850113386318331696591839905681566097894225349137058831,3451284598551960869999116240986193494004127802211838466648302052625428,51428148128860719773247588658309881781556050578456277426031640,2535530924109403529844924238875,51428148128860719773247588659364745393882570978108138298461213,29517817290944800508959,50222797398269590772026654530811667525842058077837524335250468,20771247579154222137088989876898854,93547256490393620671584657754330982757882473434153,411425156286624487604442332125044930755390039940795092087052422190,50222797398269590772135554192822338357579505160613920056724533,1881896163742899047671037578297,1862084287411054504755952766013,2535523666421118062492677786689,6130712580339445487597771364420264504107349066777676663874,19148892524370049631392208384969797,2535588959040701918089651309641,158191762783144862383932673297999088716,50222797398269590861360313058427770985380196654777529571167316,50222797398271784005846117354030002174061839556546943384210523,674708497517078870377095055183098173567929489568639308997229235293,2535588959633159713592530455648,6277850113386318331695260664620270221378984112511187078248,1881896164923742905151954242668,411425156728007156655974006296610643971865494172141382728391773296,2476107379353867178169757158515,370924146113137856293883527563678271024468977088469260906093852799484503772276,1862048015208382713494249032824,2476107378171798227236154657916,6277796211742201540322300211310819128395495582853535616125,11419244814693821592944328088724374150831623297,421299389471668923481374430627750668611350028688128387302981028995,273242325795597270055210116,1862067360679286979201206209671,309515561250812290309246089,930964861493596565605001497168629137781083881967733898,2030448968458081464560428928145,158852969029199059879975741917513632915,1881896163743151249250170326171,309520136673901510871501980,1897363773435836896665180552587280991446374194860457778024671519751134546908138654,29517817290953391623328,1862084280032356804901777853605,2831111181045554696560454701747845148013357940471623758099403013693680178834361511,1143454043727235033615553457480970773163300470316223660,411425156286642454575891393366873856463559219773325829805217664176,150546087824524928441186374416051691823435850730673,1862084285049006488624959999157,3451284598551568518204983265598470297653990459825037638038118024793272,2786701296983173437581111796638418348705849236339325830452214188146621810797431995,625341954579456565609660316023664087226032092074589950129427107005,6130712574492814506519565092667702532154154526175973330110,4100264154433472812660119129280,278652987650723430089199572211896185798020566713165402124557861184887544433859,2337458096429625962534498356421,3723985993964872083059496471753,4089589551531871435,625341954579456565609660316023664087226032092516879462334228778190,5575828793952338749215623386406777285230939428,229723652800752418379812133,170160169955019124936543673270366162243,748377999637567859471241412624366018618070822049992113,34978954355660457266611,2347403937116246814981006708149,766339125169228311974519124099155851294128391954550245,421299389471627016382533471047740157076281163610931859219969396223]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 360260466427031794209944953619388716266594386827188977890159040387366384442869903888290758402597707369329067944698037714642433827219215095819688351210762856348477495934519571871931392780039485954385800157258368351697935023321274328167681833216131189817361040875302291177798218650198443907030658175042732906245228562502976071147762827164574372340680990914333329910909771201727427625047004208285296370864008275125552533376729790051672538249998238045894039367366701991293023285419762347007594014315244132063913481311725280056754429857098909482198862288559232572430466496923163563509778105823005853018679577920826618179086425671727241760105582208844688325396528970944704134256598213243524363819061330923010955382284330025256670591453282525641477521899841010485093837557859924884799343026174826401778085660683620081616119727715449404052591025919240870441404916513885169943922825089852668213470684903512355062181615078229293113855859379983744376641208962583958302317109408497943145768133489007142590729727288912351551382076357093035586681236183845910643357829170671405767437292682278882723403060984984927330826451499602863378607834364974880171293690664166144675962145472387003534835105504591954741403444937585945094077746443842022288009527096866429101553442463724487343396092298341438979248650510579522637646027089591611389254353068800250416516438017768295565756126456599859075280361446975252097942457602745837872295620758154464421677374056437645695712698123244910040779530886595941766528664927528591769909335788778821609579668828952015939999597144418430482881387194057719165406136279669819035478383549634103483344903379918705942561894277862639605637748712496110461265065836342791453154126979445865823135908920554487197973149391128661470927433744878972670972993498630694116471462036081323950948060436172072734343281946264663724814085859474318442792943325246098151466080670099731126007270808020568920344999800140666908124341716335282214166538828440342425237580013793040342750405244031245453899460050887798282855929690009455632852183540757658370149555001075470174522450664268521473797623791568629346968896664203643422572853645986722513485391838247405278963602056146718295170815690369714082596017833182426689301600308773033118564652517881090887764724920804503180614918299842748580817015763121986698341544410142105936132878334407948572118858643197032994498372088853978821391891058798194658714458605666669013665500832368921956961660088450980523666954464598760757178275858582772084178544944996031546409856453548554177838816610934814795496802939329630066324915110196397534680283605913215988302397271061670480555641547342940722994745824554529805844281389077268280777998721266623854345888898934657706869682508981653463477332849190424177970389403192520980268668562836792463198384429610305189552240724904351153510421185169996405337224288289098932702531164330965983484160274170953462263418005481342882416730471206025069408009200279689195494789808263549240700347697312760762332998384285470867411719919083817697539940421693910579001595452796608409827420315513604184653255653367798461012725716065593795985151997)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [748378000485132309904325783519087366418125430957198857,642521572183222312864880513917073539649034,309512757039433114537479729,309512757039222004277890610,6130712573030955904788409652218732671337286407070261104191,91354736283882795345610524001997732824147943935562,267190907484909716280069707,309520136601788924071300684,3723878398533872699535383088718,51428148128860719773258480352507343389472179291195989617725007,748377999637567859472296276225810286828714272206016083,508511131009674884783468171706438644325887023752907599365097049701,6130712573031223633526137372357753755847115342102402879078,2823700487334366469930793121694669445195673675993449284192468557711360137767767663,27610274859417827757716206262467099978233610815206427493099361740413128326,3201645866604966533438833374084231356234639551016546107501411849528211825037561483,1822403708002953971267475033743,1822441183670110169463532768912,226183371648362367942829675727693698770220320609190548207903617604397269208779,91354736283882795345739291529255895789580309712589,50222797398271784005846117354029992270541081903108837074194129,1137492578816497926633385157601296540247202819958853331,5122801291914908185474337308865856202555654901896357931924349687058143,229721881805127176785481441,24990117459609284327278731935174371,340167535058047658506040909673704720050687156660121516392139563962341297966820,2337458097315412057202722492133,1709659701864208183670405047196437051002603,154865366161579200798224777933210767086,66293820720945572205376545300005212735207312677667513262001919,262367748839148635733118720,2535486183817751905401205378820,34387469458659610218246,102820925191,1393954771863897634074092755591452001980176,374782205260624452956704643,50222797398269590772140998710693103089600491047489376272175054,6130712573030955921137915460875127796790636360581091086287,28272923431334449472840574368927485458767611136749626705053198362130403286,281703477538549664532287448,50222797458135621821738566335112064481142722076320316234846203,226183371715763880115214523638387466348708000489744728177188454525793755189247]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 118848017113406493241417486016293814517497743984002743355417373645258039734191292401928749714582145547865711222438823516623071027203338672410336736379934143981619277004775793251198455143855464326828998770997305458037208745958206911315833141652876904155695969172939597676898488247329610196518160682321196992279208563559781719665676236231102486578793787908100890359621373512385528960782851380973498596976008903672182755174853439852726659163142839921418729311991046323568631593259326173465688451926331961122665613875201305329563306200511768772991363313722104219313904259177329249058111719221388079261439920318505201628582520561167405146464841701127245488623061412549772911959329444826027619231496164395665558665436561642932467185289496184822507482734323726324081276376956579712701107236582163973996106865100358240315057550703809236929348008316815667839092572289160846144099824937076409648490904797211199831496596857392600637174891368040203755773248378986301328500817681550740689787075292197070771971190673308380248344506045459275645418845535317988862022980732393413905997194846079436036955625166755405733564934931535118483795923510692663252393264056013262393063746640707447141408689606544015006541749022674578798882787430410333603474495863222250794351631174300674752615245513506190268107531671904744056299879548096544201336075174742423434720897142626360888863268866324885414727583562133666073986534090838301334583251418696648818267214677483683544879294658794246717476504919436898038695723883954292222574601247754080333836018167693037581868454501920666906336549575837625242989148128848614305186850367872356450367192059754116032833362666892873978843731305203013796795454751796948530770408348905783916362702613538091482668822360458559928066799831795996954491538418611202613064997465942662095823832860753894948971591421291458930257859516689418261812882742344173910111643228220879522227578699578862451415037253083734723647317953337550208140230388789639354724070860724378650031813513819073531856998967641951792085966534273488544234432243953078237972440146611890718097031675408365451684188750496180625628470820321858004467986542947195822325333790392932584237908209408693815910522693747109787259452521092162713577789561518275801029091898944047111453611835009046340153784889104960280208581810264353922987522277263706767910100407840045724568408226306996769498292341062912416964520120643726504714447139483189703484107558465716293490204364550670904856050675282101450986858738754897084019219572496606195212560202118709511264549631587461957230759050241023402469612756328568667379153595249318898477355966152808577411382514840766716585058309030286361449277662880731241618784678494007082613921938697261803274725321683429037116371705522906783466360462613419116376158557609853799813015475311758281164410723741569853236493480976757714112716644842762717616488584000936989992082188055690321222377426254707631858833878979519932898466199196239847685528587352632778336447357352677292)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [208709727993247201168622592194142785612,3451284598551568518205714194823087366525387504582933291040596085624985,2307723356527212431188735053984,29046718226213709979128291342668042,6130712573030955904801703392678500845554741378109677424912,1862084277966033238266397741329,748377999637567859471241412624366018455941235464655341,2476109802223597300208262074862,3370394880300027802455591584762902286012434118183203210874006761558512,158852968940057705940721918409940128246,411425156384728157695248716049293858000297354173111120704640307710,2367225480428330518331551797759]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 8966756813522935076662105364919430842392883936858577412606994636678391651050667334011756800401057026539375072595327059020602908826753367554535309680015188583368029577108633700756451527950991287930919134188449094763412092952351247383078316536269383681001466350031713466576171574673797927127106554420277011256917587591764710594249093487633765437000151083550214524768029481707880710277987893118884224313707887975311717372130489931381554350449826135970456995285331157144516854875334016915746570922800805147230658909009360076248813620513179767037493367433532781261156915371442587794982091886218798373993365132460547004397634768533838021993155322965738214718987710431255211101501215574920391816120547673578594208637535159597543418673181756064664070014783819542201195583124656737601660136374898403519455543594482883680372209449324286767506816469786798929823421277348761650559231752895149440971757394552307377115732439359115060231316507577366469214703672026691213516302235685749419462938936507764453353637503520103021413306108678913766859346666842836795463012789363477379339781680173809375988333777218609442660795999766488434381934895427388751355671923762222783889759055582220162786682000436366010085889119101390643317106500248476738297784638264009978669726602838313389558589709877366739473232523770160659425122964503866731311238687848036164213073842930860509224616575503682579806895635136731639672528062926390097006305638658530254321000518747582830622776888979515042072641588233794890249549767953541646903601870052008410526492133883919266511189296492435238588529858376335809887546522746226489837417207338757922241105920536005431449452906729562475332729455354793324738072494977403278015495191191145164381368009007247077516942279478884828265466660498396730157811758795790680260317770990439145634658428466775953973722422178591409121272308209132863239358850721054732645167303927841465889810844866337248902850489226610180462063405045107316787048717590516064329429891033852202186241425424194531444827668248468251778014058509427826362811865635973270618251864395522031789263679923830136866443320023473412920470617256649812386738920620423141002062504561409386350131029865769710500118554159218845802586250598505380875671079990209487150554067661138894293697067006981192958804281498030257091663644501221373760133394084790022883899444775864696954181163244179703073352740808756292013132971675107996667120238256642951310714760239434155730196328528404487833961825039437366231664472989652663746669850579770848515992413788167429764537742262514502125087850307284268341088735275007615129529195991436570486949672357392813165236998115164598688297912903499584411716499944498563202089976002505572389705765177729027870361448797583424621214446242059023296178179203037178020962021702742159475554216641879282442759263514564503390695424078641312350939281)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [241812468130890566233772573,262363025607921848188031561,2535528505667324375039793320522,51428148128860720040976321734218783607658166715443410823205500,302259497341677324943643261,1881896164923742869967581631196,91354736283882795345610524001997804881741981864672,302259497341677324943643362,2535586537648440792181858521827,189992655217679078205295364398962051616705867940049062886529303429687104453421756256539372,32616077573839368639213,3109852876785516261938761749267,1678648953377232750745104125640701621833014574188785087926352722834479286225639205728127046432,3050406367014830200567182578465,27610274864355948907243344306892568007559523178729867069242668361026786165,1897363773436079549353238761137436094944024269871910402689905910521443587678720953,50222797398269590772140998710693053565954289939719088504493031,91354736283882795508107507081926372651947049800682,15178909139676276161294297584522033405274394958042158695111840804628041476861569520628,48257979621484242949110,38483109219959618387728905634394694369716507662727978768662184438499984795059836472870262067198870194565847962623]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 52907153941264512647630504481365329717009003429936898046929859928494724468610230958658021441357408221533486416365475289277884773935901321161345481037718778110830386432323382012651921677760342868178074730452584329243869584543326938668345737379702364490838859196059932338171492416598884904125931596578224142491114845751632526682917439811871232475455367808860391005262993051317591569965187144780343727915954849387731273922791439511070415089155423288211432127183353990360942745734532891174322985124855496905373975485737625822793247903440077736860371744971657706585707808808445220117890237576134476934437717005737904751836531983271002551058280657524619757311876228834666510153851573250415024714253893284540346464768245599204794416268598698819207692189424359529251422804058723204159617389202623470216566252630337230826120520569183237803452363774675392087568911535223047194774701856455009655495731239946968435673853650119266567400156695594680514519973131163674545349304883847059418868308697911668960166444937991942144365819417931080108134409297645218587814832770888374168732874598361134925945031705582048753898547997135934467924962474282815705290853155449040785593293967061946857111512207788428725672587179282514868578391337044389289249653107821983953612104694977743807738901587954413937334179353549673940129481618573356295684998400130108311150961233143235677936855834852848187017046121320723108231984980126677522004347152988014391829696084736812206368804642339977840996558915367702451978978713525472009984618271018681882354667864989031150570144486189185860902013683916286765298678176148806032308593432471240551956830606593153895078797401522804678937416708229550414050131836163971035257307235042504272655700801231554290565750856141818335537087748202734284082683330040361289457462057773666068501079254345949053847908320545601768199126746352242076324394693827942806057598569926462710214424571234325276775629662311995808098638522753183387193773307814806695366745490368369253611542402898531778324846350355742563501197224440109398551409540806355696891820143839021022807813550890008373404973129672970870023396229308776627566510129576462991003312293703955429020015201653893965617666442016353751499755297114117620405367200596709282258647413494877956504778196594568809591862653741381618852114498673903728534033720912833469491807136143431923778091121114397269513933368603055628184152860251664354619203539322844195873327754213117604045157135728272387466661125655168450408302227573941321249601930621666164505403781859185893997230341045943688783993441294917176049433106167195101844500673056090528556172166837012143279655635354722912910436236365835886768704037932384439914544531499787678179978161079045277509938786388766357803403870782049404737319185380027519239654762709694710861581508608460675588901298219838128521055596010175774019840223825200136337375656)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4159633293247806316026236195911,51428148128860719773351037156309838651534216499857093071393893,2232379278660716189632448349831473564963950,421299389471686888259857330353786128002564897236472104108921902191,1393951446197462656250381448513822449882226,2290135968545914602125904208554276143929834860426693880542930862682804723683611779,20771168365507377988292199976948948,748377999637567859471241412618319470031773503596188963,91354736283882795345610524001259700931612976534822,231611788749514847346179737639909603690912783671994060582132709082497916327211,144231542195280531001880487384172188974,2476175091301586310111392453935,345594626592474938544977380584453753386931585885871179754420674737579551806768,20284826347942595052434719654171953,50222797398269590861360313058427770975710266233722951893177651,50222797398269590772026651870732944543270957331393486496683321,6130712573030955904788409652189089817619123401182833759548,30507051718885703715301507660010815,51428148128860719773258480352507343389472178606629054511011136,748377999637567859471241412620737321671002761945634115,50222797398269590772026651870246166712783317601526514401858885,1897363773436079572392311922813503457226530422704074681114357844343406455795144010,25151386377154547522457341328348491,411425156286624487604442332125709950589668056792001794331500303739,50222797458135621821738570324418991252773832233688228063827349,411425156654447372887645046214053648314055229414690963155831444906,6130712574492814473839165588299760886845193129412794176968,411425156286624487604442332121720481542268873931711224986500814298,25152079633250167951996918133675483,6130712579973445613840685355529858336218256120723115759069,50222797398269590772026651870651864436965032260592005489022431,345608541402840971313600658537562214404889032470500340398574614498501168125417,46383105845312888679364014986086384856386682853740092522443120894960915954,1676988607523698393455331857067281700607479,1143454043727235033615553665514140936698595615523624441,1556449671301743530778793355274875182676947418811794808695322216790119754978854698559713727999]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 95726911240425038573074294747502038082403789568351756585516032660876979263474974767592565854673619113099898486429121306943271383465765075764886189452392335494877900499393371395153562910003694060731799451282380771541129430657586118691272240994792465095087077952600762570041566304902886386945459278335509301129235211053455216871952626616628850184104379417843344728091440231019548851998388126594815578351120294921028343249998004790999223140418198041515320801736341035089892986938080374267477570591765545034644283177556078487271429514424092467491207137428839065893051957978258007511113770599294224175239412510970880950806543724755582107695149924031834523218535525740604203109095787381765650149688804247691345567122752181398635870843432704600114490910795722975764051194074533008924146456251368327947093940547847274538627729227528230066852851647260853850578582253117296170586593799357307131595539033919220705399631722048460027882007031373504864557371734666114228835131452900748014352029517130509444192253000761569900495188518663615601861743934341534205130408739119593257667677695835507499951469171268657994510326740704467972093449340032211706670715752964440426948994277339973602371028667311828066566960945860325993397236656724256875018082544808041533594525362912924574964430473348836801879054123591065932067544878864249977910355303329348431192331561560899601593930461167673389677385922365160630155916224446151698639126539555447462348928303451400230570238923322678508519889751354624284069740023526041250523141273666003819537245221012928384211556406731254375044086818941199151120710537765622676908666164247569991976089209249392644403522845876234643718228966514545394454955790337444129871885432576107956672670498275784654561496949128231423304240141770552173139855154739282461626170143027902475919392208909613910333081500287060918132728199951645969689222186651399666279638406665010058446541757772993133367532106368772821483733095079198158908898379001728642330855476673746879838779202687107327344452461488363012539368797032505712424457016386856098130797522241181850279981003915842745748315647250198550468640221755900413531006354363745497429016949322048224840823786942963588100734157735288598071284504144450926757028913161366615744924354614029188113201095956050067599593327957202098189988568994425674575458305110641684797628835386127538989823420347976740900101758209982700261809035533710651051348075294983046442684232623959390611218713831928439224628518869348620417332096016703127405550691600154732188407928588194801072962041765799941190211762291051630853618010047414083667580753033119964083927933307309207183490307447372659085499644472226330290073390258467330735075382580889495158485058311560422812982409938598684013011401368980810401386405866765477585792280886325316208128955506898011799169455730624885399136735889782661585814877131822253995681817843504437733000204911778090952084555726949120937586397345340306524683192)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [748377999637567859471241412620739093206971976150341133,1852894180543290122168001836663852916913682368369256338819632411755857935809042038,421299389471627016382444246297515994118101781125331393442164922042,50222797398269590772135554192822348265928438361718206344615733,238183181626622272690870070,16414785903916173145128401536231366474374862649,14006065903569206590508691727107916129110775614,51428148128860719773247575364569392360849624655675229186512704,1043086765506958746998602281777418201551998864924622111426873723766542866278518635695301121861,411425156286624487605066851005217822501312262826800431913510065990,51428148128860719773247575364569392360849624709722824641042248,3451284598551568518204982551974617963148257065448957461245193589806922,6130712580339445487597771364469782105678764277773641635659,226183371648350844991211161699937918322577548518837194281220466765509690414924,25475964284228668315065507451950925,50222797398269590772026654530811608103511246559969700002584398,91354736283882795345610524001258836220692774967119,2476107378171798227235617331184,6130712573030955904788409652198998174965444970148372600831]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 111744491467170220041655378893542496497690793357635837659786510373790006566045514338856837150840892863969489094004373987048711327687823926773809215934230340898445135919257388445597985637445566150507134554018626804219679257195010233355039601557014728309156441605352708115769137728783543612309069211516496734214901483271979207168806341796449414501368719038420917105272357870173254300559722385970239116919184661921800516804671072066728649746044746664142563568082549502350466342078384668566967503810635176254378141762894003103868646860143434483112513189001824451157048017114688649105886656832378231874035498447132058831285334974983571107702835885272866213915019285434255867314227407092353027834180803068531676785794066979002056056341558928613166349157527330147790514140803609715721036479133104053573016466582313710520079181594526276560049990272120461348819294133121746743864307659870392419298234754464961312998781263535416390975339112109091735079450699092166968763906024041375808072286065168253712735643244303913673593164223798440325023946437982450860975674587137840486378142332194116443241507444015062708607735101673808214786954263736280937020876829824563181419723603287458894821555762212587413119278176871969288836185744137247329454483841167342783086878586519939864268927915496585474764063238341129987993402723854637311336253847146273054438907126697162606869788450820118763499931012032072613090457120169613625509727108432068994772184627431998034490153956274731129173750358046944564262215195340401068044606826801717071138869955747864458999415793506736026243536649572893705794723001724307949878351209868641338773883391349819361408682680261566850133494579713034779235903518892979878420570590760142564701562367744207277328945827649793330427712198976788211098618717938611932269145217138056363139542111180840202945409681934104552650888023319412257289478778968558189797157303325774836478625429375544615662114166871120242668758145400160605602274121047989640178272910074413714068431605526073538370949020901852568441017529636001043191262426947546194220127647874698513201360091818748761135790745816010280371294512868543800905663791942537714691312321184889159077072466526152866816740638565485040540817787412167251345511905546844119739054036912013047958896841165735347022380591044141560273712504172698174602806185506367004686666247825124260280796914694667369542633475509176677292716078068190064846965430780040452008179334840282040221543623205821545399163085437970629440392224220426911052642373535229296887287839437711193806043131442027348018214197172757658013420417087804318349454260236394986163447422860122491605860595514070798761143335879280764362742133472902628350795622221889749024465260674716882096672385791568929987335853260305762004527109591287342091152372853986509589947923279511942237396826440143647520010918722806997958730235197696835778130327017340011868)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [34236032274962300078744228553483761571106792353994131694045664958551349368,1020149643147435606572920232058,9024387428847189767852870914490957914391963943150045649073,1709659700647402259153704159668426920417462,4799281931909566410536038513603177763981469490018150148780850278455480,75109252228188723651690083224048457923,748377999637567859471241412618320651488105141209061627,6277850113386318331695260664758960609256669472307196942590,265991427100934502077028800,3109852876785516261933929290178,51428148128865835385909952046625726852010542129357149282425283,91354736283882795345610524001702638962164119558596,29856974723800044570458011854952903,50222797398269590772026651870570774419885384842397616043907580,2297546662257102809012323291370291343883016770136585133343326232668133042932406783]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1151812493320565263992391836965112831060440092284522220419592712044724934995500012237690163406361797092380188998785899491012288075207214813714912586091396862879703458939704362816981089850286851891104728462202790449549107846382427834939635223545826981086974401057412661064588633024310754655072681132350215670186786159219369101909497228866198039411474761296430495411039070893566790865882786271020769935852210359426176998196743856857361239447786884743302937768202602701488035040202808969739895280069217887802191767525746438716907586699392612706457571958296642112814726881495479879736732851068434592699646304111592651473593143262441120555310459002576214747721697193172436560894700425129934811399956291157522066429374625845447919739261075278496194894412018459647216793912100985014835879003490449005880681102079166597611035325098806118872438872458426672670712401277353599149697391543955024033331656784041366721423236947030504703109261361279850586422814393808998345006197726543172578467796295857453607705952791263589680109035857978971629465269695497976434701966465153388174727145389437398472146940820907132103882926720916940445022471968502391904745004372143387991602240455301166154673746168206380464884134992150348839358116320812507941842842625284657521065780127344016220077750089431676302794920198904368455900914916002786341593512376467331104086547164907819615740954015643560004025095156412266043213178004247819406384300717840542855000705239333171274412135600293873697340685403081369350670128174664621035422080117238565522844827680812934270680049271104782181422889765402870702526793717687939197104726683966208246780334792882682250940908939998096250361675961640318209941654518460020200492396244921952152135576607957551087604941448137387386227075287154834767063735583821937573276659919996986136527010554258004570383800102709621415700448277446387385087315172175957874165497518689419197885574456089396608018777850286723429157389920748307008184595708221880324302675411398771583349089979078330534285118818941447681572981941915901477830634437417339881617610453277094049192234219229771817255779096424781835029029765849988622847675623287688198493108626838781502977641624924122135231879528529032525837748572005889393640518884445109351125749475731666015420146251496521251683660992311152565370380854231381782014704024935085178077284232307135793868042853894330878627664485702024665093340931061259889535817887977624063191185247039959719522005283187640694551769289011688974536812149397302507762471983397819717338889029903323324450022558519512855792024685935243630931156233498882520136217982227928250864219216155092511022432868016546931865320240365547203460201852365285057012831559236174287831031006106741493319747199087821138765674846042828731880636410324752883318575470946888275708390599650816335085070405823988500155473147798)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [35274102256442298292762,103893621320,2416724951358573955940830992969,78433620489962655892943373659790629489,11151701206528661541212222168122416530846309235,11151701206528661541212222167041546023207623540,11151701206528661541212222168212488523393719157,422944894028948222424599106569109893706148471970414832482132089797,1137490388972685769858181294737121061409771405679713225,1904774467147025133171886772584601204318218710377926429974792602150425053814479843,1904774460962089713423896636735025894794343186727432489525396972425113331005578239]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 806495402066790908802593487752585442038294608353256331074120576267227111320209282929516688291034369109554456756294200567389001065238202799785451890149314610746744137355676700953004885817206459566318525536331338934017554405547507598365625360470230513043465951990523997941723797157650411527021883006770543825697582938933797138961028664719664119353160967402993439184659326551846161013954010020183651856776608891499331527096739988687520692964771486764973286023073584121405164733718776782978771097246966722187845193446929504542423909074173435900678007220977378600731036111235143780929499446114183207995155797697204438666768252392659434823672861104143083011566130496595767057310057315099377455763179656941692041217852463890673565216732930362354238869296207217931459486007173808481916595673217945656211571727320823771057107474311563148511197404110892864385783993512653322502004439252059199904623721422641571402249716277189002859811554389623898061297842833435898274740933752763468035524651181383308019669109578803789212059655173940699791927539491047983525162941849849970574396879391973179040248792726359929321351763698709805094812647283096635778631762097389029200503945393393297190414006635179563875215049175189807414898289190892027988634614589639196292398614898487383607349900424646165752644503776291525249517816866699282212117592524192466275129313796336725427124042955968874064460763578004521539486644164840049180140153007207639599201116679690162559065736087214674929493173594856610271133645943069077476614822419348261727379160355696261951850432589548457750815336580387091363486491609105166702151012820082894866929800536967247682685429537283791299533413400441985909245647727500379793561481290190314327775218854443379199700906611659436653667140768407721571898149595271098450954001400519862275518832393753623949909547096897138991549790021308434862976794646352237723260545889933646571611583806295613649635567782523176622813455360657607700945829632867715360697887911979307553728078753024442242211933093986476646156573686768248791039140736101496180619375959760559936133001211305363957213843196691084510926438480060942840409825688460263064537350781517428981052360108414000388329902624796138422567565675631755328232827513043910809268968624921387876298588180494853182519936665339301209064500051412718781146704982765812268999712391148810673997833279968404978593883599406416652063142928427721826382885911871323843105898631436560433254408390270418082222776482417565416293308321255700451802217756602427658994831128174792183579008349656010983531032322039697362706470921815932737803565854553819603954154024977225345021359851862479804375051087316837951726023272276170764632810297416155152277849102465660329109119202798425503178835524589547562501357724143376564965876322693618338840)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [27610274859417827757716206262422476703781593576121703669301546274473860146,626987459136777771651815285206220869704633555811973520448600071234,27610274874228976251161592323013105788268390311232784276974312350205598795,27610274859417827806827905876258433736396166586021420082169015895262682199,3109852876785516261934466260056,42076416124915576876010722408544782611478922716989739433422547872669162597,27610274859417827806827905876258433736396166586021420229742968484939095152,769332280522482001151000270636554813773125682451111045,4745362038574799228348999097647560767413175479370409999614801825488017,76536555070407442828590733057400067939659693165169422527814815,28272923431334449301135222911782586997320093623865055041817880156208848053,6130712573030955904788409652139562542427541984308324392304,91354736283882795345610524000817069145836494708081,91354736283882795345610524001702620947765610077554,748377999637567859471241412585675669375401472472833395,579267826974462796429321178912055757760679233822339030167774584180,618759936350171741441040439293434117229300346920369411904650272117,628632963694098977693970254388778707076643749748476192606092189046,9318321266464241826678221166486495738611414870806417300857,91354736283882795345610524000226485105101637344634,748377999637567859471241412600183959424075579535056251,748377999637567859471241412605020843960707350242450812,61873245416544156564270328964786850184011181351718473962773885,748377999637567859471241412585675668997079312026754430,91354736283882795345610524001111262276899728711039,618759936350171741441040439293434117229300349281552653339472878976,748377999637567859471241412580838785127000077916626305,605595899891602093103800685832974664073093311582209191294140964226,605595899891602093103800685832974664073093311582497441462039010691,605595899891602093103800685832974664073093308040434329141907053956,605595899891602093103800685832974664053281431708589786226822241669,50222797455148312831965929927917580447110768280092068584021382,579267826974462796429321178912055757760679233822627280335673154951,579267826974462796429321178912055757760679232641747409450363280776,579267826974462796429321178912055757740867356309902866535278468490,11151701206528661541212222167996315741279935883,91354736283882795345610524000226196874725485632908,748377999637567859471241412600184845534343654190800269,748377999637567859471241412605020844068793741299342734,516738653796256966827432349974878466515153754612418926148572241295,1137490388972685769858181294737118995374435150209932690,9318321266464241826678221166486495738611126640430265589141,7700005975309863192251806705815699114599818624360143314327,559521772286608323923461548721369093104589114004170107688628182424,628632963694098977693970254388778707076618361273246617265688468889,61873245416544156564270328964786543174881438577410298979736986,61873245416544156564270328964786701631206467106085486068161947,76737422325939816613033478318942713261354979572452695910047133,628632963694098977693970254388778707076643750191198034981421047198,9318321266464241826678221166486495734035829687200284335521,516738653796256966827432349974878466515153754612418926142934343074,9318321266464241826678221166486495738168566912247821688228,76335687814876165527307704494888687060232569997579083808923050,231611788749491808674948797923252074140276365741404662278082101398535249845675,411425156286624487604442332099786921389010424185495790672373800364,7700005975309863192251806705964351056691671045545559514542,618759936350171743999649668091643549347346774925346938512593313199,6130712573031223633526137372318108244584312192643603291568,9318321266464241826678221166486495738610856424452623359410,625341954579513438485356774248951822791565447753675302035340549559,284080079185150709726205288805699767870816055175149164443473688772237668834744,76335687814875069044147987795857373090698217205598238060993978,618759936350171741441040439293434117229277377182222781360654441915,345594626592474938544977434461250111980560016514191716385931659561915432983996,50222797398269590772140998710693083266841612622631010908954085,5149866564131750987087540675099891954595508937132690241472810705706480,579267826974462796430257940890791186346905583171946752407460568562,231611788749491808674899746093322952687496045968686825729893382569401152134646,42187706893378954534239407776210558569140382573395325915843202420061462012,3451284598551568518204983265598464316127959900425908547724112722615807]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 6085377659751672019716113431262263413276699919328856124055395331498969636963656488258907073611679616330997538314456133439766855678242360668536206681171635279747707053548809762364373395795845659857548364432076324140136663915424530893255775232869264333561091224697377681738161710798088145100033958696833140010930249172981795502382247692803528713994791732895103531224239620660472943810746142345935310457144422360180182765556332501924527811842922152859849382813022045622508741847356880650007656260187943279830973154054538209166812912468553252844983551989088640739323949789634854911867215851682427252935133265398692195421562659135714662543577418040693304773644999327366807330937137495257878264790295248008612462246875358140799462291093926500159221704324460928679747728435893756446970519593827204063837319298136701229695584319464856655790322681982287917942406131175299552633082183430626544647330559055161142080823054713408213141626506908149438360627404713559776509956617105182414365026535813553386514045767709889636199879938443664113113740698859090301667432719000134672446571624427325649666129904437012212753177878696099406989388372951759062949530649478789610673851094343881577468241698772425102071748197457453243821550979716322893836454445168296996790903720403392138383325454549360209704763814752541185015714135278914621261218217028966135676663389558719275225771283971055060224136002541807438056873835445891320984357696810210696516263363740704854840827424097138303577275396354214386268729337546826473831960115013744320876977166213339873042189058343283316200531677766365206255990617812569851455062220727924226349219257091638946821910563491668282753846567548088481928191963907240413124257369507663818401952002265212519753432449337574127813321550205022396165485070391179529629649652859384229743860681114145766128098077124454368550778322798840596968276487156677743453489615559882099468367164716234905177628458696062582494510817819042000433321752326983271541971886625630637276214505528894840162123698282870954662800564673963156307347010971263456874064862850271677259829872367858811106798431619166452687611927105074205147930835109334413762528125877933031527588765808645004652864016599798006718087658453810517029199115474645657212903633091188668885738252957150201237516759080995761611541213745771054689734620410891876104876245328884957347117877919730584861699085617724889972744123726963531410272366335638130202277674542881326389542088862549798921823326884189741876233409111192419199457538610066298359415135511168469391622113115764685921423409103533992862101478835427280752251910519141276680728721145563133257256083656979671990925761572799076899223253660990415431794144622075333828704730978695260892205888457644886842785620752364775124175712330533060565936294168484729247584964920302667143150535758488830373896856336804701665022277652822757397576846212170130728711582800883048867798748564972264529420101306236073353900146616718854038683114571895170949136830103994389328362283506300926474066184693365455101862992017884101231092)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [344690663543880322389774151275606591451205515192694571600739214361218200034912,344690663543880322389774151275606591451205514705441369719719123028500437491301,3451284598551568518204982373470637771318747435666949877465080920989351,748377999637567859471241412603810146587109108352999192,748377999637567859471241412609856989870951643423104794,75532218792745573906377006749686781888338195001892239104991003,75532218792745573906377006749686781871413233527287430659104541,76737422325939816613033478318942713261352618389211261087440670,7552886403386737861849405391209269432529697810866588770079,7552886403386737861849405391209269432382087822879065005857,302259497341730125124558626,75532218792745573906377006749686781882295779513107938377654052,75532218792745573906377006749686781888340556185133673927597861,7552886403386737861849405391209269432529697810866588245799,63078448949738399270926800534042207150429081961489721233071913,63078448949738399270926800534042207150429081961489721233596204,76737422325939816613033478318942713255309317456711422301626158,76737422325939816613033478318942713235964143159635920683720495,63078448949738399270926800534042207150429081961489715595697971,9367361123771950270145688271355311676672798084766973288245,50222797398269591708799535590529401382685392196841643383119670,75532218792745573906377006749686781862950605216032436759748407,75532218792745573906377006749686781870206226169056467277766457,585849845203747620597941055642286052305678822909390560237276815162,63078448949738399270943150039851507273175040044799107622428476,63078448949738399270926800534042207150429081961489719891418941,628632963694098977693970254388778707037023619434937285586907029311,63078448949738399270926800534042207150429081961489720428388160,374782205314667648484761409,68300997593580117666438177334151223323340767059563624971296578,413466503845205005954572099,411425156752527085309917447344691931103873157047560524353655988036,372364058473490014717534021,1862084280032068574525625622347,618759936350186710141791345870251684710213380255522599138210307917,63078448949738399270926800534042207150429081961489716132896590,63078448949738399270926800534042831074626733432377527936409424,618759936350216641695323882762016496076541331569364609598175764306,62074112672079453708919454554008623574937232228434648795635539,3545741970973353268924210732884,2535552683002224381966991679317,411425156286624487604442332121721292868323681961967333832998248279,748377999637567859471241412620730237959144470966886232,411425156286624487604620836105236922702579363764183663931477909337,3070237592653150582284733636442,18904463642770898426850956665151323,411425156286624487604442332109757266964358753274234969228341337949,4152243211897485152866324765733130884163215064484828005014848007823199,3451284598551568518204983265598460326820825116174159710828953613590368,1393952112677739366869100441164483960561505,41966069073085179396121521356839203184448391352933343329251711134186037092,28272923431337261638937956254871777794300876913085211587943137378751733605,279557613347889966079822291083285662100809919485205033946333238915600829833062,91354736283882795345739297576542802209809882603368,9367361123771950270145688271355311674311614843332150157162,9367361123771950270147684060638597333928998690398487928684,83767776269572899068529562472934675657902445506443178987577198,875220383129455,892812569173872,59326638665224956567409,3991254102435333423181805805427,3832797777406804747994717904757,864225266851703,58293620997097221676920,109265084281,4090301396164705704361229639547,4129915477421837873158001614717,4169529558678970041954773589887,11151701206528661541220687305587182316453289858,411425156286624487604442332125709625991868098421905565394623192964,51428148128860719773318370049085428551786702276659932858867590,4233123051898937072250325810994175155649807757651640705687645227835273,1119222329779436259543248002955,284080079185150709726205288805698608232079024998568113986915988493577411878798,34015176391864198372331824891704022216673856757434471416482112765665664915,2304957355968291075140121294635392581442895688147711551326640756504337481484394390,15543204031988363668301735546848449134111387505001480553130911924978333811302500851608,748377999637567859471241412621944033881328545973591978,748377999637567859471241412614690478963640770925354936,11749208110343525706595665668674154916360205146162147091164203196378710889872205671373670856613831,625341954579456565609660316023663924877593349655236449611522432984,2476107378172915133141103304666,7725305263521773344946786928145565477433075507431188888800277273624637975635594720492087753246837675519467519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 11629855473121275630501681887842306459666500174873938528205458573404721969148112469360772282736627261026256562254998090041914320475218583113128601270530912572171654636377655579973830283646056368358226997960394116611358469100275440950112787278686652458888392000132510900029260727495942667015049298549290045596330374255654378234168921983440171673491930813989083662040940459535611643961892885120323522171628709158011587215959179915601957799578845706593107354085768437884412519675013259536217418261038291372187821756576362137436791612226033218370515270206698170910003274895975335776962791589444201453266143861942339017170205771597527533810742862668147805131624814831697445119150608112510433295725391979373925831944620688370361319713999185714169143720561002121591317662690378519617986918846129194228995471128793537384507144336245008526645844739522757997590111909656906162773189973242166972783560188753774731309299568793612671771819842674587151334454657631999482714711575563577595320702574739472635105864116121390253790384144006801659885787519126151485848973825329968039851415289424805867360888543938675906932692206161001790349628947369170424220603029213823960261225774459695366225325890831522563682580226584345999272864708682438393950275694914323529785108136281161406349950640194474712430636184308316105943834255898135628090811169725194697820439181917026163577667174707544937927841899591234759354132554984210871206100401773936328152103015462294146979575035712358305431656042600647130055017532568212470184611878553618917677593455183037992188632110237372923122491588650493988624552809046154015734805245441456585372359826326151378317995554742594028463154290949635708703357222952297464662254699390569856714268128470951748694286045457701798543140527794000133442751301925636573524926412379705627594882770800295581675580661131795439747527418000441975430308429857473995954372201320765834609868813159825594584606462978911662471993919996951346008644325176823004875672035170670665958114904925175024230396324736712216665958300560737737301746603189857548277939031209329586420515687154419835764676239430631905943600683539960365133848826724379843435772157319705098659056660319276200633158697881427667996441491518850721258346975087980674599757515098119920204218511586203706796272237795477014349296006601594631170906812549079263237670397172313244566074500151738621953905194875308864195844416984844960328221032825869401126538997853785427289485764466783609433153429573854395253037619551478201389786172702559617752360130864572264403227058172019785647642366808388209804454077518502092318810472209130712325431565528031686605819433402842420126265563561222339351311049843618394738369107461734932905796318619380953129029188305109149636204417694386527722854880806038437132200791930219574158904380855283170711290452595316905069416548954979582514054214939806972370215678891316998002092031224424077524257221701425339024170020988685379501337881603704721221856756818553032416963707388584858356460638575623224603256798215641362273636697012715254490660775660351676220463888204740617642970807659630728657936)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2476107378172915133141103304735,91354736283882795345610523997274339500771511296129,6277850113386318331703902594080590773300686065689173876867,76536555070407442828590733057400067870750183523327216098173081,9318321266464241826678221166486495735807095440436847370409,34236814123293093870829255401659779387006338351098762569192903869083836663,748377999637567859472945313314990449677450287727173892,748377999637567859471241412621944033881328545973625258,9318321266464241826678221166486495736397012928635107467692,76335687814875069044148001089597902123069228528372607027175871,42297272008012874917202646823929502717366172884427922005808245157292564991]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8132691235383094536268707807553086977722161202002687922624829524953484056097475251576955480137737037567391160173806965629065221100487755355805538185857051092557214548560130600502290331867104528674487774443556168142530075741258574878756711696470438509991294314082631945260500722254041394632048565271555182164961343799744864739071464907862284648872047344942537406325974094693254533234366250856168576256425631198571077672814169463418955729665894293901860911050696812336015081874361889867799495668891489848071573500036973653561483498363890712387868191325261133302242552324837445654876659108615657958163756217150995573810891833660770069868639305778737307601479198393266442105354622316048926079977696494013950492210626918687301541358416576025160350360504205293395350293164992731286331941774478760942615546955538758724788275969939116390476599937098270790625513838393960544579734759458117969041218921872838953473282058833405006331596330418902552979705178408473829772720906476817888055803937808399891831778324652574230948806637186653099754291922011568240696721656831961685352721056222832543247339064385054836872870287531303271386960108221994920904561730858229703555700225766585974215761868573635345018882556301093523077712503834269831956194586215648775502161209328521606759555532902352467514043454173845334159514764584112014717292836348121888287153580778930715295818298387659638533008957359852946348929849572566333969409047904923836463515060685178388667492678520310819018200263112703266420180894592431983668355485198601534999066179197721550074472124197828581958098649650170693142577532477958457806447807053165883030799981129319349088811584468702076505394630115744495089206196157513088366973253430473265269408970664258893823614516289876845868825928587808349075393251544744386246627375581676314931640204661146133753063550740456406495942924757186758999967350497141390776541045891524988337729263202401492856086520780269627856472431776368868516463762714133887733412131588523832793217333935231776092701486164772326865841551461065837462452889537882667755209278015699853197783897292402731999349273963552926279815050691098947107169249172413415439788074651083326157529909914957609228343861983695262752960607383298152959595268417373315735058705765441346736945763170257875830267432243062849758194756422940115344278577014693771695385893903532276450506011808196979231625976017430636650400289731996559509898199069117259550043239633706912889424805701959915119426409141694632337662551443726513831537667739297538107058363445515008039979458638138009536497560493515525149480797474228215812497857080754007664387553252916810880934615658034652008153424925270794906527891182861615405847906307550009453997068586896026084891726670777755730580669456192512930460990345286530592871636770617014083072328826371713630479308320367916194626895528)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [91354736283882795345610524001702152573404363547141,42076497014633828416720476718814217795912467190744608562415609598209647119,1197918894003954265049026947736579106300653,91354736283882795345818519691770754622116412973932,51428148128860719773247588658309881713848972781721221843542909,91354736283882795345610524000816708857866305070054,27610274859417827757716206262422482152951762019083337544154302491603166207]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 46713060110406428530606126033256141040010468628811237868605583171871337375300675967709751520946095780650670106557480934383142554391511080907220770362156370930216423665962393831628931487277176987526153418142978529557193817882914274384992697674648640400997141815774353355947185162339505212809536374852713492118192619906670431818913853713118547635387514102602885951965834015073313911304496783026308940608385468517348246516124648159635270562105805119129801075594226352790729573256365774079630546258900898927718656558865566437842943182031591642474207665416989346613546467397863585131460304838476832118240725197367437852846120336421146628942855938252055469486047533123550197122997070678130657209656710479895278266567717949181431580868858191708108188157387119287790653487842651992366832400816198601391006644881830372294093911609902092852988125719395769562812349545247095260320861660774681056043583604278126765647233359218348436196005284530300363521906704445220738852612462358593779964514751198876644972239530583388754223842538630359114221346885498764791031100570055069012431470876392341323174308539375187962887503240562088102524260390552848058278338254641101836243398802832490172330727292824238392994948586118694297871205188965258994631973792993322492080877378508109979458408730879230536812098946297869743699376130940284396288495411571986710069260881163060129469137497604481666732350869673192639192784377277479130312882469966862062659037071510533025823161302616228271206579895907215098667131514360754805709452260065831229394351578869638665910295196530352513532406545158608928047463897276853708924438400754741320094945428285461499127769818258733899622101331801321265350111174928386866346721464206271351659113739289294191056609435020928137501096440702905342226762558402368867752263455639379756082244610505805039772700219853002836281732798862121250851920554521142338358493960236672043242124236575722351689992404118819635517708975299237529207413737355364922169416768937028310261750718595507129774161173429621788418715563615248329759730077531203294786116933796003914377136446202476902333421460530634799637653421278867338141897914943267522929213660560200248553871008747173406258230276648488289544723334509590601534353460086640332423788933750555963605257984044756395432643691560349459350262003504606203904497670434711040800537396527527957498467998808621243304280103342103833533557994535389634942704822565915470034549392443150476259385019084540640602770367234912726018092607802986600227293973720384986851675288313325034195586433144279492075637771412685398516055608353393801337445432665610172266481387990632559428470043856961877613451644555195978396295328205152024063385018807912970274935843965745487640947367976473535712286095114104464872364112005709523751027094458189652812524339297512476101132738325722674168325070316254916193180098358301641878896041)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [11151701206528661541212222167636027771090298070,3070196483124697587720091854039,6277850113386318331696591839905681566096813341646821221596,6130712573030955915693397590278782224599160463055977342175,6130712573030955904788409652189046289205905416237538338027,6277850113386318331695260664620287153424026464818703295758,50222797398269590772026651870814163329085166085224395452376335,516738653796256966827432458877200880288848256308788266791703864599,5136281265248483505371670816409365352709993643286484467009169740784928,82964307247443403930758581426764718346128516173361018146841889,63078448949738399270926800534042207150429081961489720428061993,63078448949738399270926800534042207150429081961489716132570411,51428148128860719773334704933872918999700648170299111633511727,295012141214585055775712560,50222797440176689702216431276225006969179091361810029502260616,2831225171172073237002824596264788442882977620608611618704238501554524251141891466,50222797398269590772026651870814163327876092691663773671024074,3112717542070707683830579288195233093266675767032712987742299675606459211773797843,27610274859417827757716206262199452917578304253381899033900821166632658407,15178909127010632680800271045827671478004298689496480816100644661836115271618046879231]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1657341454386721464329810762208569645790762984796703990264378706112448644152935801335988863253946751159347743705176902800868363892997453013099720980485355950075845066503622854311862016772993986925714683813273228660432393924347657103945920431821446343270354213706727563282958372543379715695207737195545556482248579123678400817106550294002159706406438965650741479578867412401685258361528420776753241070826024459140810462116922136130856710987515112026687670835871481182613730994008363319172835826130386783982156760302718662029070964760160212114348963957339134598945778779081304757522839197045287927917189116580672485669296193245289488607171492717053440781372135616100708456677496875709656353055519608155227786832887807560165721311523747831029095203007441231925408838275023505241003346254368904190255376079097544646327164042760949347261636530941993085148513826733955710002515831269229676079796493030200776179941407014804072136837931560654089101891111520026791427884281393464512695751456893489835751076365526046395085585475593934708386486413834809899803686078261809648059184268073450199072180950438544999823151734248956893692551068091558263587976291715308109446554642215359456319512632705449032161507195990116161818141565752499862599673344841377346917760790819262305714216294766180793297066627970754343041151334681095192521917115248864296532214927023951217883738515587536487971948866494059323626649231609500678752321598847546936820915329621971236143525805853640734911640432850810626498177630193304053542288899203190671080265507838191592516988801347817060455194520258157900360007962072549144229880916476705493755108448296192256878022529081249256726120191746320036237445182819021307716311905263480958208662708423391753207238335522820076856815452193078773166543404814445994011194350094996073521445503590070368694329044192977383383820354321132771873267779736184829472957352582979959140802860370526317484725338026409878575003668231067328299741521793864047895623835395432775336341845250063544536380718651476634772508351827310724106252737498213905635987501361276027873379267300808238227645986509811390075640261853721126436164941650578657267986036479103683708414333901135575665284139006251324264167077404212638266028144333558402892618317694169009732097011141783924719718963645481713235460634137162103412567147301933869196999889016164882589014265442157752480937260267374688485361733031007734625179152946355338776074603834001875061778808888017320611929198246543369549781748261986940551414788613818877478373503143745219333704328739544634843460771775191281593926388233874374389300621164500394162639383496419621020981387558555776934106165118590813327231722816704675826929294818936099890746984001845368560028931135731075244895469752632792832112946093875243726197080296574739000351524598629766249288932193696231531644051851313046038748901491225416991558058906864256126872)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [6130712573030955904788409651782977777066056649341211174416,6130712573030955904788409651941434102094585324528299599379,50222797398269590772026651870813965199435907344978783271315200,280467981298017024989833260250396912738366557596167342293811498993802567476997,63078596087278754633353708716230656694569951947946571226343215,51428148128860719773334704933872918999700647305588191431976818,11151701206528661541212222168068373335317866381,748377999637567859471241412617103460500300583442737038,748377999637567859471241412603810589308969076943153100,9342841195118096048411954718920906722503684512124904335311,421299389471627016382444137386551975323446080722288129601992878038,1897363773435836896664778523837072397537592237674879347926382407408501079254984668,1043086765506825347272365470075312944639984429971785574253248129623251581039940105335731546111]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2143657481982716657841394026096855282624568412939344100929405090479394479286971103259698778222339395973401193249794563479927755102430190549820458148669383187862253748231740826246452361730760798242675685582716347571672047762852233319551939765052364609713875681952944626337053973300306798293757031510150766664097426297214221891345307075616868200271264780301944556843018641501867680548800022920726087225982172991292384547853729277402090045736539877230971207855922630231187535784562240207757950754110793329052601487298634765294021990831076115502958304390644296784840903030577680232479544812280192066906347664238313685572108925419341276043042725023253632403094251346661237551711179700261161851735872223801096915778189858618425622004951257458360323618341597343590073621658484341876533232604964123697172270002147181466772830244353340942164118359770008676879712497583228234378796465626593067055683179660810938385289641252243395477356908406945640550892851548690319734382101513573875929664250009605640594607244290279679490018962549509634923945474540222669666875854739488921490912902802639768056035890179199307896253885113847452404604862621791127595259982433065193457953953499086036211606903351529377987129803367075560441234132217508782253563867507557092637865103264285496366057037117457674638819539299375358717174050500218542467573770143707266454178601216797867540679345269366537095381160454480528638359403115465672111311525098653961141454133424939680023344732643564307622873983006679353383746870224761988227717987238876187864305902485106942609167079584664056457857173515957061869976094752545721787532790543592027311486176205387507810901662143195853756154622426760358391226341859436917630094240792169228658681928269749987129178211141366940498627587251247507586956386383460141037188271402372563072957280240882508133899146759124243699929533995835959434929534256567032270859782840438278227822799109382606152365817924040946254935014966719870373538989635687600365177259612664348587806026853850190325059602202895064472103396206978384799858393114285545193361281662591086710065555261629400987991367135279397630720195238307397598416921135699480171577196496520187614381875876727880063860234239443165483579552429210828169073907403460602049817778690917602974973737790372953234306247393155136814645093349349639610638034929935833615291447120300605231071841597216792793114793590440657726973168066671305601354099543628047845781917215509298744377262078176481246374251028765029342046509289555356938724960537351394824532918937535755351761800660469559239888313042021065936856741445571281425368459689702220948576676914947349024388927133380697143632465163128466445294060141135693782941760329972847798685444701597415700440075208363968538845461248448822155890952301675956136449681937748659971644679595003945517130226685997866908424259207023832449822123209839732718908269500316)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [11151701206528661541237612267061787124899178960,411425156286624487604442332125708976825967869080605529380817988070,91354736283882795345610523999488597327754745801195,411425156286624487604442332125709707111555844312065235879289940479]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1643840802373852346583409106534454702341097096067183623140720416464022021495180536671358430916299362464273437480751778617932783097328418093057830844794262131878528892207922482021969106615262383816753481318031691978462943018139758123634753346686458436103861755560439462371548373108852507020244530730474040189548960307867311059328031943154455592145567882510744777828508610829703635902602988698272910350618684143744227459969995977616534448595328421419377029218044648366634468598728882101771558251747996478719510223538548044097598194112232648499780047255321740075330068976029608817645234996733711320659836715358157361171190757171195195301889090135827914508962023387415710489202663943412005264587960463694053139658125884362212793442949001902578587542929635374902523498477573140349773423220311098365724306930882514400491715694494829651752325390745960136218386272882334640859011581608820547298458318885238462437412728037923779303274874728467340557539848428363270427522421560418272424634707136617354776286962561347511000156381651647850647985510453352210825123074468515135963311899289420641819493279848058643554900148288688717042261580847296300719423021210252600710601573623699284615422709882315532381579373744088757537535377569556967991121659607624601871479060422866345678623127043182925805373132859740931858099176065356208268896258941089003348428385007176985371263706486635089270421888068928844816973424789010150751077906500774583810643175598726913318547328872606656166157611712664413394145069201919664682784659829396653203954799242438638516429852975397316959835102158437637755338726957266758481559272400508150819740353496916547528088556131579710083229019552438971967946961133361751073835653461009234346050581911914825085449303114341416303507570362467769015673749813547990780850279910400163527767412363685059703292057445798327078089792324484226918811517952719847386384922756463973904242609290869054637685987624335593779933817284358888513429242806247486238166285984661619161635531143243715240357720849663849063272837365626221990170595283826208960731155757960001366964140432551470319949361621942786749996734149463640993503486496235336478360995338137779391459564135938713100857773614303879205898058608236445885226826297204426243114295137298454273464926618404190311054378994457849257649189504249928210937141622046092916621878453210019260609622408316576568607134030530771043070986007518475229249059833048204937307192372330991587833708178200827223433225175234920392542525319551978903011836016612066054533992151819291041839246028456245891782780658304772457755450007752303997769677879540444200954576976225272376198773662615205994721186758504417747387008283477266364611103556698133740971770197648786688040644478201749344289203768856246461902614612216441036238024803365456388341897758017750044522469611607374614463512127912)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1361291651187580754542507588750187112884981]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 246 s45 27136 (Replay.Compact.unpack 246 27136 182794621859194437059368455045914532869325042922750808832018352648794729228860822743041634653268609631088537442535237592423786264612053050614025182474451801706602352838872499511248866527154178272492912591598251770542769039803880253837796608651590073186090790417992638705954214972261208730907258894572834912264566354767545871378330624186924163424805514871878382192856563267908791018331299085539241426319254409061316500541547845464653176219312891196965874117276724799734066088808308254390739730398390494739535001857939184339288901644698865473890598576108021342198859544089804033106662774138827630354507175984557177058135683736975320599682733787645073372608674711022265977492473585332383897070147305602504261120246409371553006010328574484823997918750154116855235052517750344742238171106594274418736032004519250230064472505319589925770661624992519469845546395417135126985460444300281237316994500727721197038606731264927000755038959969383771064058363629687268070763924468774940589542520610762104208582614234174774358237012885399465485426057206570875671703761597056305728520398705118510239845940698254026423246414524159981684325495987424822669420722129144977294338667112919066451893453026887340041767114437626728258673558923192819400011303244130514855400933627508060500586155850268463864522759485684085563678790790089571716627256023533296369346106216608138330643661809607933151589536065202590)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 1837520947792414374390498235452245284392799985233209451272808377514847109120 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27381
  rw [show get s46 27381 = 1837520947792414374390498235452245284392799985233209451272808377514847109120 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112446.last (assign z) (Cert112446.linkRoots (h.model cut))
  have bit0 : assign z 105 = false := by
    have eq : assign z 105 = true ↔ Seen z 40 1 := cell (x:=40) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 109 = false := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 73 = false := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 125 = false := by
    have eq : assign z 125 = true ↔ Seen z 60 1 := cell (x:=60) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 82 = false := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (1837520947792414374390498235452245284392799985233209451272808377514847109120 : Nat).testBit i → i=53 ∨ i=55 ∨ i=64 ∨ i=146 ∨ i=164 ∨ i=188 ∨ i=210 ∨ i=218 ∨ i=244 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1837520947792414374390498235452245284392799985233209451272808377514847109120 : Nat) < 2^k := lt_of_lt_of_le (show (1837520947792414374390498235452245284392799985233209451272808377514847109120 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1837520947792414374390498235452245284392799985233209451272808377514847109120 : Nat).testBit i.val → i.val=53 ∨ i.val=55 ∨ i.val=64 ∨ i.val=146 ∨ i.val=164 ∨ i.val=188 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
