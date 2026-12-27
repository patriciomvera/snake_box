import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
def a0 : List Nat := [11006414850,41075380228,45370347525,53960282118,45370609671,53961068552,107756703354890,107760998453259,178129742630924,178134037598221,354081671974926,389266044063759,459634788241424,354081671909393,389266043998226,459634788175891,389270339096596,459639083274261,459643378241558,59379802542103,182525104853016,54981756096537,72574479077402,125351037210651,195719781388316,125353184759837,195721928937502,336491096739871,354083819720736,406860377788449,477229121966114,406862525403171,477231269580836,477237712031781,85771840229414,94568470122535,376077810765864,499223113076777,499224186818602,90170423676971,107763146657836,230908448968749,107763146592302,125357480251439,230910596517936,230912744001585,406864673345586,406866820894771,512419937161268,512422084644917,178140481753142,195734815412279,230919187501112,230921334984761,442057099481146,459649822462011,477242008506428,512426380595261,477242008440894,512426380529727,477244156055616,512428528144449,512430675628098,24430153795,24430219332,28725579845,58794086470,58794152007,178141555494984,204530908565577,239715280654410,178141553659979,204529834561612,239718501879885,204529832726606,239714204815439,521224621297744,521223547293777,450852653797458,521227842523219,521223545458772,208928955142229,244117085327446,459651433074775,490438295785560,459651431239769,525622130741338,455251237245019,525622128906332,208932176760925,204533593116766,204533591281759,208931639627872,208931637792865,270504288948322,490441517404259,486042931925092,490440978436197,244120844341350,239722258862183,244120305373288,525630184984681,521231599505514,525629646016619,31947657324,33021399149,31410196590,31409672303,31408623728,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,26577834104,26576785529,22281818234,3664450022650534889795930886267,66311000188,66309427325,302267762492004626020765822,274910391472255,266113224183936,266113223659649,274909317206146,274909316681859,257312835670148,279308438048901,266113761120390,266113760596103,266113759547528,279307900653705,279307900129418,279307899080843,261711419117708,261711418069133,261707123101838,560817778692239,547623101763728,547623101239441,547623100190866,560817241297043,560817240772756,560817239724181,543220759761046,543220758712471,543216463745176,279309511921817,274910928015514,274910927491227,274910926442652,279308974526621,279308974002334,279308972953759,270508584964256,270504289996961,30507269740195823584113080196436139,398071263989937,2476177510334555939558417567929,3723878398533908750322635641019,2476177510334591968355436531907,402469310501065,393664356028618,4089534573802983631,411265403523285,25151356602514042871755059865260246,3070307716697377020440520888539,2476177510334592010144664064221,3723878398533872721526152499423,2287973139692965937119448600806,2476177510334213595614235136236,2416686262338794028550406607085,2416716485631804266288647835887,2535607095586705459667439325424,2535602259293131206188419682545,25475914766627096899847910121705714,113022570739,35568925878272918294775,75975725305,301051014280030654671950078,567357127332098,43491332358,38960820608334628917512,3603249178610241802,39551188485081317937420,3675280382221521166,3675315566593610000,3675315569814835474,39846372423459494400276,3711313577287061782,3711348761659150616,3711348765417247002,333671200563628255853744411,31288488529470415245596,336094069753274360757031197,336094070185619924984598814,31583672463447323906335,31584104809011551473952,340930363327552033328271649,340930363831955191593767202,353014013965727887468335395,355432160788891122726408484,355439244338615427194229029,26861594246142497984806,33945288085635041661223,33945288098829449793832,360275537912893099765469481,360275538129065881879253290,360275538129070279925764395,34535439789602838221100,34535655966783267246381,34535655966782998516014,129757137703215,120959970414896,120959969890609,129756063437106,129756062912819,47815762246051203027253,3819501138447864119,4107731514599575865,48110946184425621393723,3855534333513404733,4143764709665116479,48701314078768254816578,191337842970947,200134472864068,191337304002885,408630210234900743977505094,226526510551367,235322603573576,222127925072201,226525971583306,508035851194699,503637265715532,516832481087821,508035312226638,516831405248847,4305826106662457681,35273327472379380404563,3070233959382329738058779529557,113023684950,101212262743,3644649027093734715112788857178,295012141214655439283818843,114095001948,88860627293,128159419940173982030434655,298640688876356875851010400,477541342415512129711968610,80270692708,313127430947922561951928677,128152926073697919178445158,128152926073697920520622439,104429883752,398962198239209832510427498,111413268843,110876397932,206039913664162661956565979142877581678,113021522287,5263591170488516853157416240474555842886439284,2476109802223759500195001864566,2476178711290643473427031724407,36749967911727208599929,102822351226,110339461499,102823268732,3793203041324257920268678074749,35569376273417611514239,87048562582899218348249473,2535607095586705494856106381698,4341894499788001667,4341991270772511108,3793190947490656690368984846727,27747505066844585657975383476113800,58441194949686898069897,25151356648453666738968737533628810,309518217906306064357265804,273243506459279984385659277,110874169742,2535607095586705494845100036495,1146423081359709051173494930149916368470526892401299865,111947911584,107115024801,2535607095586705459660727423394,29045579300823467150449069700649379,29045668442177702254745893687464356,30830530399284500837764649860338085,309521907705524744099860902,298640688876356875851010472,309521907705489559727772076,2535607095586705433272448356783,2466275198945443945258979824048,110338150833,2476178711290643473419243819442,20284856000474951382436481540526516,112487010741,102822547894,253892851867369733564258814605216944567,4630248025539219896,2476109802223759500194464993722,110339330491,102823137724,3793203040733890052310565654973,696978715322273219143025261026268733772225,84415795587345972134682132478004564420,4558164052885901767,85080409585238431989793608843868180941,105503625678,5397422868257550026254447765783847490593231312,543192570335698,4449804951267807700,3477185780220891605,111950074326,295012731618618159744029144,2446464530358304831350636843483,3654553756333927461526158709212,36453054331591537136095,30506011840789780536677430304969184,2535573241236033231813224665569,111413072354,102286266851,82218076222093279770184800738198660456826944262638,5621828518682947450089985209877540426550860161725972196104825594089983]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1149543187722069102397801587914932832220607452471437444661190687666882767226430735188706856401988994841809861600450160284217087169744916248002388879651121625066866753760618813201412472687641544337033794537316354000766219076899990458890572592040856001754871971449383743131097161886121955606354117550848311742109966504796379778083790035383193871528302001986763755732900142811121072689171263476197896703225667402256119906550286983791061346256023491915058847666370838674270892661409295038927443432567984534484110065333109438776986692410900489307300038819844120067696088733247023321547495315164664322035235019834720786842987604298889769697850038036144852929775681436739963659022780600601378199452698128099143534905901856247452461657232266068830809976646590448696744618757326120367381283492853106323077021559159522831119530510142935491177406151033592261049732707007911286838213315628841798486519297279873241452542754646087725180717072611434674065154208368804060087351020851242524182653718632384851796935487668076688634516896117431911120464984217127684129018123712790665854022277112548775159824072026179531762654286230558949014074996684300741041886280679304886185016838908655528883710794170151338713368610236021813541199630846523219828793765459301174060414397023903012475421251798218111153495916271927612617468845182889700381939066997100801262177458508867994378372127500089548203789107745353528674162726001074774173812211943126576753418487166395982374443612530805069258493814238164213187519428046980928254203333217575233303852029931048614734865370859527576209570576147493579039072093003527128777724351586917030659673248921512037873358967631178207602349204992210796090264721165485462990545761843282571948080721762132522799518920572732587359553199013643719134011116025038224229557509618901448225339670811239688580134098679560556232080720321431876530051918706465558139671846872245376800595910913069075798810394576228530634510571928589821497475112866045274087078281307305987101699923448823227450804175854695693752146282621296342978012687125261864093804289575370220527904887205342179616104619294749936077532005067929045144880482336839637136298681482881828644872278009805545377274214058270282378096649721104572707017406080389482528422601439526909342571449726185424041749832114483420095222475574011904895672655727425964859796563821907581307575523254271224700428011074680053707520972573224973946211802920912379966919457096662946180510266071422506640412068480814739787014116896543275463148050410500855877524044676587066903329624017026218746634939727504847602629353991026963536850917261248599587912216600196979640104310254947706761669366814495694245745218057375589134549665377382837922305070254200478936640653607797869834765682604743061914595558264089654516858312391442892119223730824706905940845352140953351215876826186576214131427835933121782770882180429748979578719756305829750274225596386973120794111820690839584001786990774857843043752909666237636509382124553989709206208498464321271018764264870422995680899248268926444265624490923483043338705278018091465813603459081668077452983438687421998248178184699977114536383324499664295528767477895241518576686706174496038298422863171369606698737289897169476461192044849074157220423588177901400819755156395418344477655697845850095247554447995301499446496906052073665649381638583351402029735719955991108781115773857206165950068910932006202498129112912531932867098846396291968907334708900103078421059073472132145445941602720646806111126505229964783141576117575832401914857681113580531924256678226989404232284244194865868794231300960942631928067393389459786882428574272151323892529755097474467469137915480960220618956017954446518102507431819815087071752016635192252328031938124737475237904742613416215816544023015863646363500575642321300400852310022196610630931305094975755645612094157042125382083001181089302152388302859607740199431266225979923587363334570745045333993304081301521258795853941998163004937983032438293878660040249513290793884377282209351715359063482088447640864809261762193817467330798452842049314422385541122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [673539249555000254979021396260738522033232052575703560,4449958882895696396,2476178715570324129526911570446,696982703330828670541330989334585740628496,696982703330828670541331043375582245818898,164169962141981975157975204101801611804,2535609513438236593740249502237,287752387290192760381084200,4169524714710469279939036385839,543220755534447,543186127360624,3724022260706406862396331922037,3783443383625320935505759408762,4558164021478560415,1377627200182420534848886272984723813569190,101210362550,295005647204097173703234368,298640688876356871283938113,298640688876356871283938121,30992789678531565876372490522694474,79196951381,123317222723173012348670807,1010230405321830141081739137881,114739163867353604158510205809103111799520512775008,757359659243413279084209654069496153115746866981933984,227301668694507496554763169,3477185746129523618,28485105643288134259619,4449694986146386855,3070233965875637697401241179048,739398533711518706330883246057458334030207089248736246,1245303172639428554317427245826649278720733772170892287]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 89595360217714398787648016261705620782164459064731261242460673505638960064938999324046990765721727492049359281225828023345636995120097056584218045509816448559828408689905149574811050910995855333381184108280806668330478820954827784216100280010695711681562650391618197870748485977999434323870586087375303095806784803777564535456636661180464002122652271212795407047008472837415077301525334107661403361618465136194646402429906226847579956575765075614993063238265160481539908753272632749656226347313530117338841109269709771917455183601284409765593447653547141774604967271946919133713706624933613007318619112903093409910525923790214683370195841572250839446112221989482960431727547084536473439181437728123278255657902744425926449731327766805011165608001555310094843750879297551413157530094304282889296203920481212104103041797063594264109522575761718062999799235194816766730947118796263544145488753995717825560173264002515078556794701003670435875439643114961812913125243488196825507395872780712419138273752501022814806530921944678749128551371978812858884755255246203086227787768879303178356421254930727735012594492360843764726398559065726754204352063681457901518030283195839016409709707604512882895318260675550665872995679522666125013906339192171191860779680972558024733823579269254240854884035980121823991749952279127395111677264804898608190481983460146472180491943198438457068634832805324113953467369841460750784872098317937285798505946246692765588356399561104871016431166499991246887725688244443482790251349891374900016915819979112618813816897625823184377139263207969869633788628779006652710257944742114799969214957153267556175034997606950863212956749443024351958546247020058711315277960993032296668887620163459006890059675811360140967893618515714139838596704388709554322536359792860163655729443423000625834910332282802460456753335441764979917125066455530059496816591408464290677617675013705245502820742473231909346980449453106929940289738999393419280797154597163835582612067652780551691434627704991572737192619337223426970354433654637255800054619712301528741346285804098100981781079941554678859850166743481034938794994822854960601688521408745784336322675551925418588704785729909643966075711724835798830207843729262526974287655726448595147471197709409175928386228736824808890533834369358744801508925931174684829181145008870032761037311365708160798563245490951158832832167994387317210212622131008032463082054814523205548684319236985402801289393150800397315749438049245909513290705905353524680740351744222554560923910882641584000307507228775938941493165136031764744776665166088224763036289069361362333779166758590767820233207732163670795040552134709784172490161669773940719210948997977245891407198769191632558028766960108608397944369456482163997988539940021528616530663556512927436914513476256464662817388040572815152765)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [139590177222473227047883006925876923121614013043734,164169799882636229055569761697606833197,85080734143412216745472401551610254385,206039913584936920983415799535447381042,3367337155829698741366789117158,36452946262794277950760,30993968198658628869399034602165550,2505892906980899719448264316207,91354870229917434479580104129010674951365001123206,110873253255,96378525065,3080137487223749159026731193738,691532202473600847616202951691865775641998,110874039695,2535592580064145896618587559313,11151717557363454943082788648448361958118921623,20771574470294229302011635870471576,3783443383625320961880615785886,25475914766626949073676149126501792,3260951416867001761,1393961419220890522387756268072867463959972,3387146614605051960202877408677,298640688876312862096233894,2416724952245188803117626332583,2416724952245134696143978632616,51628941824609689622917687047111568732485140125134806932493766,10102976935376448183220028320195903705259300510370287228374,30506011840789780536655439535543767,6277859095045924177118859531353240545883778159591661508063,927988508145836960159571448872895479048618625301714407,101211411945,85080896392781895029846871741784102384,696982703249669319146011483929693956576754,1344880994967941568950251691668456487228920,3733781919733635501460937446905,2446464524013057351916476044795,2069074322652886587751365398973665722668543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17142104761318160804455564691483004485775248029509774141567241412199494367677450016788493919489208996754584851161392893526212500344744420264309177608660356642221135428339203781545235075352689489528028547370692056222962689205164510177081506880512520192491849571963939955856717507268143560485075135468138886824777487358025720864503256617885999170653762768754338427468605932579791247696748684770524164480127366011462802852731455627267864080655180942870081878347604231761563543224573587541526166567375087472077515600658600499029168320486099481731357509855501129284151101625623092575688575471458889509842893748819597001320554125538178348042573909063276248128134573899097928203163432125855913491030857259566269666127076367147843149067345945391189260617251338364506978027256240168297231333734243776582186776118251102033185899442026778097924505801922962169384949385739728609311772951505441297042944058645013430924358187914985619776693578794282258262272778261713424797558444030407915851247262410939303731854697028948546241493775944276076671228475553857767801753824766405881487346662256018557600895703927592317737458342151549457943788115370337966632698438703193989251320042291017815990114318355538995548193401918267368554792635106458955308006451200343771818243882751300451465829556858352853091075280370390902109405642431625420718596897203413207736005644682170662932022849310871105105499012979743555451292178650493867937922607028064254166020982041362592093848760313910782634434054980283339702973587008850978830090259379906750683190685491546073421188773157094040061532503252018748657315814481484778010033509473906328526014764443192759712132051094350586573862709375139490942836187789394793596249780240961670184597909098510059686898543208140164785015207272176962530701460584893454306793193201260522535854854211548745780782342782164779997418237617563994812466819913500318235215438114921809024783066860302078752254185032311574741432267167441420083984772025596308310021631338561326325940204930583786113914221114701759301443543443785368600436451116005369491024080880207251913601220684487335940750795926869040837598807137276269118725469561043241210525382200454838900279240839989500162637609553999263983363833224917576553086194375257505917839760796931568862547953377881799276162031126547999362420797831535670500775647322705181475789905115054544251965243597573884595303349276317059209334055536114734646649571264375122139124370701179770868725681347796351301875015616420303601996330889448469204492842342638450504863897552283981595287162670664083576394220376515077890814529140385677695792601109749940818797707342066856874384482220628390434270108901071749810527179319231785891936060699925276509159996190302040729474911999794133032809280961936525405864694562177566430287089627589783754502494621334595980098318751223758726684836952393301146214078444)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [268413411801764574463235592,6130721561997445499673394033042519489245778476463597983456,9367540714189182543750874475916069208311100947103120070441,3763604910925408868345193043789,3763624267462954343046103832398,3477198972749944655,30830530399284500837703066202314576,14006180263037887879700887902669805999914719070,2535573237251032055952574420837,3369077396250105702,2476109802223759500195001866087,166173540405409616502141517418445838187,50624679115720191125071480633386913671429359465085715688626159,170160738040834823332775934248253659124,3477185776999667701,3783443398825456104031044737014,16771554346061221172551260405346842303100884984,28272977356169520583283748261724744630283119072960020960201823408661075967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 11350677694879123135185824148073915949422467393823886610471949489638085298664525257150904060289559064640604416302713045363990833368767754539624710902658289181003407636580681710978385795517794532942575393888693199897772409686261582244505534317899350282128938074059266257903979655708164652773744230546423494751768003664298997820558603634765784499861463771260857177238406617973156541910683911600887670969576455392644756505188294594222200977940865242309794149951209990152767811029225841049702170065228527051713911313834319334474013928296148296280573642421874753511941336305123313739348174300110195904630198344345495488685053591494841543500528245728338500352260017975223345304442044259136324393931535762085407360385148632952190067934728085942206933715988308323747561068159753482363156289205518581094729939464512967798481493787693955158369316261126681390174952518428771630073495942967789225149515228527970921929981815002592753796161481662090374358592059657952999304742226661310712987934789943818834849546745176487755838074329882454664974132388943498218658153184764266531946220491947851697224390251187109777244104005982556393172436874640273576896517170128914714136216583912168685025030193085049850178219672595813065933212958457244760116073068724739486762753830652713371557161739383431930044977240666695649069232163353139176651842292303810165906123115056845277322277919872030992761534688005963686569422225715330967730061552506154192090231745849155127282965433085080547860377847065034557216524851745822164695792368580165932880562092223420648353980871369775885322815259733186836352366374579717868825658858763570388124531237630518994266047773015538510581629029024188578812357283300758003961294293674486792359334702861210205764729430498619409128317272051965544026617208861546586372088152745929054641977524734275057607526944088900749941043310483958521975025665082200699071976896301632578308199132818442674603872077749384502828967532164162318554148844360583074645931426084858617173236429829727383038026959356530835495587071943507693477821006665587990329321000333342390078416595585293851988870207532104430955272160840681730915865380584430429728991652308383261295000754833442817646386429820502912103505336204058293589637140114505589204175554760309948101799591627246925910316016897940959772180819692943708921459076723614472018733057676807241150296307815153924008207076015053950383241891990599811645902344711389306273131482992634377199406355054077379564272232193376769018832213248047495792868422143442761313814497102117522529174772298041991097369904233748961869330696376493131878807112165059165693027740340958508734754057376724474065789095421753605833281919547275500421533758865363392876202407731732111947834979584729035513320690568238416217863870924409315784130446226584440590378529264959107435232648544817165527303729)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647204097169408268390,268413411801764561579907175,302259497341747723753035885,33945288092232380029078,3109856503267827205040684046609,5575817922198589693134867595385537426811918613,84567365913,91354870229917434479580104129010440654233215080730,2416716485631858346873209133372,30830530399284500837764638853994813,30830530399284500837729454481381694,696982703330828670541331331641151360604482,409052420872515,25475914766627096899847914417199428,3477198975970777413,30993433484724132335349618262874443,20284826353993275925704884176656718,23204037341696174111842369117296976,3545602941995052142389607209297,25475914766626949163754738743679315,60064508428173338614110,4100212171067032228439365917023,2505892906980899739239473617248,166173540910553228256104082052061206886,25151406184192814905302504451316072,6130721561998159123519747012983036540315651586190789220814,272501313364277985388503495721095993810,20041308556360812868133967560153571,253902587483400609727662275145388497388,674707091372730348663674770187086395084621437221341763663945505272,40640893334581390471948341099056815212215265464184217371624019138787678719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 359620207414665440461376858129902176193140645154040345298067007957445437394046924236215103355088515071181776777038978465571340576205064975663347080178831878091317432532757946690755036138733641771634369139828046207940149298127691970581997794398404853394607928118667008145108126754784012133637146519365120519013623686667337131973735551308174807361129991386536949651977815694769012826247003615042048338325875783078694730620629311670831932952926601728667836118693602901138534477718008928549807825149282684141335179775354922564722646779634550787457936780040080834547953572731016940078644759524515168237284062926440576438883746009082370482098865485910044220081065792249960577873368296381691783285033574133521747027554813287963816739340091579115459474527598751044328212905105872912919767042365225435494618921126901278375910253239942478136362384151120978230973462424639011553848465604265385725599124842181576135574048164968821056932454696060364360984632841104938377258866097957292892071288192809505392791583708623258040278377308509504883259787906776250172326637166492913824476530939699337004909283183517696462906661912047652548134675011638436634208077610695044570429987853964122962299739865446544993727196238453465884444183417102861288701956111412292666050619749938343370536864970990949770056996148166713970742661014521091171650145982719573275227805902101610822902111997116337061447117414251118743086196564965387963683672832139744776774789304127800290919277199333826915815479555619348551359927748748765479984134188123488283336536943212748586826376810796521832642868976207538227390906267977072814295640271345627024194786203421175560714315359902085451332697326951339838803827260100641286302901683289185108945690438815533328075170776759853568425062253868673376664554030931099608134525026643234867536334001949412493033675293318402132269133836723670194333003028330137825245053500390414097253010603183932364948752972690467926003197835573914212884874860783812928499069698365021055467812679100102505698960546322151615007070009860934346508480616504826235934126107271927684962946867666330635993950289243635123998803140206502468149758683106864129909823268489621273899259014652495427287501666068326525625078952894552773026932896202938291229427436157330476047417280896909594139736195697786967446244891809161892434717938219529464456121531941775218979074572056439057910042080332715144247568305820234118332455172355498854457300994314904999157385810746637503238281338083165268677630469518917383784931274838923839262865355226418629877583561246376609492814170176272576020276522777571962204838907591108584568732086129102059451466577608256630091607242546866483721836943628068586202237405206938395022949310008851880313796212917019894486298160088008917190556945497855871558902492295563103521694168426353657333385246997251889867919206538363706465972179160163299473827038856)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [298640689669089370341251684,3070233965875691740596769233510,11151717557362968076120618179810844794613570288,19311131982071885530319834742987507,30505942512520507714423794463152885,3119751561396466806824578521846,1125519960302917653037051543896918486400989806760565530,18554916987880809282425836801972385876824103711,3733781919733707576651456387872,696982703330828670541331331641142769621794,2436545283677415480966193126181,2436553755751270367225032514343,2971342618559463272348664601384,696982703330828670541331277584759812528939,168831915732862107413519435670656064303,1383071053683586575675502640647921906948921,11330118071775941227933719255681405331889822524,454574852247070194982984513,2238414431691880475979376302914,401540879591662911221191516567735014998540029770304189330571565933,268409573888082166668008332,4035695889584266125,3369077396250106766,4060598090105047969224825183120,10973110114715432773117270915987051749836463045,38182550826773648505977493751009128491188577000487040105953311105135870519271258822997679288727657378285664771071]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14210458618415421875683759877313343848528670147277160875960857324571445603801330961575197030707275937249106555709912975110850481929277297987191839795030482210901169627854059857686996460534070672536836129004369547997746638084840571954819164358517470185486221980333588031482814806294553483639039396280010770799856631978030977236957444297771299578083040524409509236836718374098735793760469332421882194591880465447669660248378947079271209240594823220074349541847818240353933628081110723446888015567608479515416881878913061233864273446124417258274776371864534975013398537974886409675364744047006896515439689331231615212353149521540759088030052493406169566367454166761759236255122163777914585335070218244367807544566349852179544225833410831574303208292106489032673931242419890742102337332470342941397827497354612432459838058925741468893165861498990663328704614971317933821192305636826602863197774490846895223165137978494654046877619519189107651214688069884191613553738597916824422378808618442010572141094700070573569946865642001428276018367667810300431317587250279870990780483446297363069297055894890943088910257708317778627072911479513380173955818114695341456662258511885224294303378859854856509163742582372948433017538765648344754507054210267027336201870442573318870632417278668080253216989952503050577100352790756246760179286705288724429130016437895680364299552580229047383607121361816851303289528389541997226984758412031777705434403378735020765284181286561851665235955296605074056703639392137947288777860315737530694823023783143699405274410343681885446180085838390100977586209192166148152385753052828744138406987297334570071788509275817504816192979850481837980036157752010851380896889424278208513446886802404600732528036482750703771274247871468573428584052074609674760873618840886290798488478559020610899638413826179813151079633241290930079071153207639191646066026264817665028305466866807565523600969750566285969616864986102125502159845546458400243726391600583905670994945331446415651894738573532604761680392472357168053274365989903847083329465426848069044735853437649139631931670068540099635478625238231917140601941407549697303206365573611715480388435258786224699878025226841720234702956824113746569284775074098642059029003724203183017496887683890722447113426410520881058649918358745529273222527837770206169589837527393705885608727153826465826148034709649583745089196906770467694089942613694827634052478453657236966292283105152402631357022747025292291602083768857111663187491907435046605460911849158962101076639161253993205629641365709881124088545986636165408086659845279311677271927207851298489747717101635484248611823186012304350272082606231016414517702299792769584320297811733769478271391514185240695444623528758018981984430367061336487670811217996009442150560944351101242804814951936521520388776316411315832)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [253892933046530587658666920029402668055,2505885649293406934004113480766,472702687369727457498831936,137757814835016980372136194797914899116792204500058,4090308651047897095822404164699,939964052963605136430976316860694142766222832213171442,30992789678531565876414271964290292,2238421686427551918456736128270,3369077396250107153,760352814552043708433832279557846980528051478980009343,6130712573396331341359678635796770469232296392163981696452,114741705684033830130734413679283952974391093239237,7700185565362701071477117840137249236778696047355537825228,574755257404710138272499538043542915088945207943011839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2695862860984178199051315873198699472302489857872979312943971652589631623288752096004289284578079321140622611439801720578644284421623796508259211611345058750883235469294111148514704375664863968770996472823207777406266448615614819495165843122617580051888318825890155277989595025095498361976129369399757714536997666724611500114167645880617970444579884291725608120130959282207405668480768355050388049970529289633448022094810699008549328736160188142015787757780428913586147526328393491191080350756120980478780677780252054797263038277697117903461492212225326175288709326564480072219133702730067382747869043492789829534368141823742509358328578278318406337685399081355428532458561733992682403701795913820853146274231097266713590806664572979332578584279015587612989007980900572858263414864451165867239514853306949644839903906605150903051411726536968497602311956804248488657240829689319933220425668911545626019274789291673992674514126006068282571623949048666855324569252178169894475228404812064522612062804860750284729502765500742628226955025276284011286932298934954590153589184194901975221678716554418805544436140599387991650700503422479526076350349752637630794342499095109938754103784814754115255804962894652799796307180946559907456315649145451376305854063710210089457794289777254588650367218866285260796323880889992971332727846840400747928286519620093676526581493486687258238246259602683846789826472984748062066757612954503329808891861186504584030803273124207925393906080432651666718323617019077242523385743385119694728674940068838717903925152363155886190177655975244584318577275532539318625148919752530504987027885896640302338346086921478237947874913637336021672409226311066628539958733775050181676762307980206732089763071432225255093320948420917873386465172961490224817851927934990012767647926050952194359144871376478920157825893184060256417201206719009740750064508173772759261918932913601432910813271154361934819249596005320489764200858627180032843525382969913873079003679757702374546887320072629417083500055888473732220564474428273384596796729741419071500376552517368010008933278047795855917030721498452755385237491837934560526333498585499600192640209339532688207277190192410407930375087487794257670375156684761766221798263618534941313803331194313937260577549480292736952828950264591269714376353439559618959904695951696994735613567103347650957862366632016680078941433572453319762426592761428986417014469471749334473844757430230671317775522387533418336748156136362702849956058583318918603258808933919317756460621396285772133705331129604799876838093209493983277950171343854855572844125951798246909193925513222714092795395469246285066818003007029567482179186562324952122826253069357700286482369861504156006576682678591010592680979825371104642321871672552462914092448310964381100645809060841523197)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [302259497341767516307398156,17039816676437517644201890550110716361097059858,109264281107,2476109802223759458408728174101,302259497341767516307398166,104432246295,110337498650,102821305883,85080896363065286210804340662056951329,36601799413621734383173,115708042822,3179184781248341435964895010376,2416686261452989948054865845846,2810389120366845527,6130712573396331325026125023591724222990315235439107546880,3070233959825105641224507432705,336095398981710374043721475,6130712573396331314135093736227322975479401088449812799336,25151356629110853625134670737809278,2232416505401050035355406680532455640768387,149814935086079820532958791645351509852582400991112,1227285049659640996040828244455499740268032523545550732,7847107576972893141264176355185330393954926043561601703825,30993799838813286508164770856640403,3038610605180031695977425541412520585031737452041181694210226975715090569192513535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 13142725462975266920437647283769495626692483098470344398013884828779520551895396242399943080299601092256198730084870300317395049598681886656200175702336103361375976796263106916503676180349184148879448747443396512620724463645860566602121487048631163636755893395539794364093016645776502866289530028277750904431169459532313930010063394542341495932247329773326674280443300534413139076910822658538536059961802723234010111449417976762435441433528004768216100493481378429095546835940571748335117961147837192672724095011910736892442201888695221645966593440863987773065836483053010325006631326098650927879402478731549786624432215489711051521273681106951709494758947942359157798285761322477455550294916925064766691131473889081336996592646949762457637291818574596918389847259214239476747519379913496446444333844954225400768305270940417185821428990819087066339459706128010461757583632800667577398104635995716695977247110263651676986548490704159419773423545913114582261887615431831237616786198195993207573646582138417544954655172791503289431980128220762802253813712341920763118962748584013038235061580791892007170479191240340762626474965627103166150777419727057546860272275522616235855536692954974768643335611174636612093769030206074519325432980191197698142205483068445300201339162706492162827727347426626793961536580815990017988507954569329193005159365352967167270828745811498799318498100611816704581883933606358086001397832094859151696448473709704813262278409710592791064948148623422909616319889371109981015791659792278303851426864366507494983628578350965279251361735220476875437255811290327547040072576107914134122163359500667129588664921413530969973715901010126204646365824291645479239205874523190342116985585279176539005979418456925803635470853640381198666956756713091053525863462853215701432621869401822411321623652175723127979151885396687279952044273393964125725472304085923280116740453641647874569340356562732569499442292465375131202152433139067107049865511399331926968035342334607740101430612758150887565483826901306933771317446250562927980740664057469477577331721907804565092727022848181087281060658546717597588500064478910150687970388291121409089453505005675290818341454881516025978361838931347925331552872387246024323312142485095256870688313441503576145205336216722344856000769491101810968155960196312957480919347260520947681065692486369045372500908108743956785690222210438469374213950910121792214377369428169358755438819517706190544810797029708164911653553765287467809634512327000576816896727228535406773727808970975254703185158332203386453019295573352285265732658852087225730221900309619450034812080708948970998325276932194692754301624275167006592173315433143217446020825746596962459684395358516510449267510816989778750899082771098635277525584583290940260657463237505261719228927030863073320)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2436495720376259463445486313777,297423793991242609477624114,848832104046903,855429173813560,20284846096954194899995868715262267,91354736289327313216345539417116578745628216435006,866424290091327,4161710929593573696,297422907862856752688898370,3724001710000581160422008955203,10304672454430535894237585413513541,2436545287220325404173333504326,295005647204103770776084807,295005647204066382545822024,2232337407897719323949993558984027379048783,718444254030882932948745075926472785101810319791694163,3733767409819642805337719972182,4558137662456602969,25962752079892577412450068075028826,1227240468551460741290388404027428446436516398133158242,376077810213219,2505862676308218966950254977381,299846663739398845755040102,107114897767,313124479180596406437618025,4053725705950601578,33208048929988852326764,302259497341741120240820589,309517775130387494726541678,3441152579250168175,166173459246060642724182800826098065777,2525695102902987069333284626807,295010370147111160102134136,137392305621217718678003742506512669858378324648314,101210694011,3179184781248341435960600043901,111412486528,3119751568480881327823503171970,3545602941995052142376185438595,25477232090797299414222280179229065,4594091676042731914,25477232090789476877842319741460882,3070311339341756365707754545555,319173093982479522598756757,80427705902265829152585056978344518040,37635375470912281026970,29856974723800044570508589390012828,30507269711186178832010646824690080,4594091650541494690,57112416776864827711908,4197860683362312613,297422907862720413247054247,3134643893879939496,88860828073,166173459780877335177370202386052981163,19797810808792142836257160755454380,96378266030,86178111919,696941492394576847197334737096691457794481,24502240312974299003035039470789042,27747505077725803496247984981844403,2535607095586705455271003431349,50825546368259409288602581045955717350562967912220390088679865,51428221706615845483515712074430380920687315631146291877552572,25962752021863400147132925538181565,1711269379039137310807286113045337423367386330928275803031092189330853967551787218044588564991]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5491633826816577418158810864084447984388274306054042252391020166720077504335880483353849976403896807919223232034510685688834471021711691087497341346111771008101402803855585895517125262089318025722744123728449415658212225333122260379853931789519368246078762014278499079902028312984021264990886727795388734541355959533993279438721246467898570732349236015838651123126291666764761497177223878197784108206828943519857260590326934464335211094304914740634466329369822603761834336857799374382014538881267423424322744687922164017442893228686091652145357098428467057402151288640104438371974579784803773913518717833594327437263574174027905639712372779045132867546802644001966009786745157549081227474607694014143971285884493492908235127418274972023571890403615687279891100109149631888302635255966451255828289299445493463315617810949447868838423271038628333719508643300930150536935336242595599023619980214307593987607730404738177142218730784219822406084280487115262433488561416654571561609241958824385110421387351675793561654987599692303811420473590155013436914621975461854442629943877490893491822347572806166751236714093611111413247885079285992836709397367479564795735467049855167728966158883540809062694132960558182314074064676547962603446179046799607525007430393885322003407462473559018456132196464559298754400058222344768436342180020294712950201137186139456421085688526926712850422390517157989529518534681020219866409244989312907346505256872052681357868366345647028654352512238300761602180923333493470583123582823825869986547372306225043306690903060865109240140360948831558410763091604076537290486694876715263113106420958050603838150917495466483873452980406046111539307189014496130661321715997174305041016401130919992556096432610632814090713260191321472242774122613787047706322256322310382881273481526478081842064135074012696711138373523250541330784882158382343332387143753980226535647526241687124425637026394203044488110151505294756728057400587241631414457435797471077462195942378530529551644226866716673831871553193463260689905371681689916699328610692963325343697191745866281990290171360409290649042698915276496508896245312697288368473280094260676323827479216553441923707103862626331472838543701683498345439675393197687162092474860100903128751045208680588202539844897914903350411751901258855749015294950167946919626394191253068779544355785536873718399153663910352784593445120315456197870461293554928185376780777767508026819350085960916334013277806479691100000682699483307685450438790489130687300574192295875864873056791761829443653921486245354589620738066969769180232058904038882368867807574904273064347982122155747722331089593600174023319205763614132261799590247955626733108251808975028999403041033786168060844550239650733552439115617537375111783899407448224269083865213332527683520513552479365867538413306198928502523644365138966067089567393409191265725612034278174207648105684641121476250844871801852988781330914651581126409763382115175692757627251310239904142985685051772392)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2416716485631804266288647840275,3644777174263631538332431295000,102284239385,102284108314,508035311673883,163514354623470143546391621480298914335,20284291499810985257667932707594787,102284436104,6130718568841824588027881661959385343378475606018153161440,4594091650541363938,25152713539559085437913798896755432,116931550329305532890613526359821463595392542614253,620405440956610630119448495325707973732019728379574390147580863410,3110013682957681929533867336645,37634799062920428168137,421299389520744699018697224236268562629108688637911226682399171578,393664356033531,7601941227202855536573013224415580131445062796483822691327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 421835133824922696879981512731925410625822382088556455888314543650366460428820121946914841619686572062990577261629210001293809328401917256689310906464811107969341860879900121080728459283265857992812308242014428218814900928692268553040963794383717558290656293771793394655888079811751941189782527390252535969556952094097939551935421639980929394855905019524306315287945927241305505529439668487616961519356628910891363530596335375523360627911210997007850918476802217255812540820871420758785180066458446095616700922429133645165487724276645488759478985714859512872635197767636583369717343463756371290697730991884030475135774818826236895222824528438019150512412890953298720282727927791743427569149543371407604226104742615923294722984044060718254528716132418110053033463011589000344871163112290723871981069143005407751467222992241891204413717479955948700547237807776061208481740478478634117577936202726526940688116362144383829605863054519689586388542218262581379586132351243299145296866520752875390539150913522195086401671655424120655895544592661772053000794130408129328394344990219433760627536011909303161045430102924978345069330223807574360862609970183833621869932402896630651652371100975333230549591611410559287860316279532038554044045706757383027436233688194893078312627046908432306171768310011834831582840265463539402993281158377996486522898601067028187146590995747208287394160537723995036101108450422039724786417465315399492498654567768229955336030780686911998856883751073410246742321930489537851414904116196101784440705744321661403841010414287474318512349831010366124077782308446710137188662339656625855158243142689330374927957179794433610262880586847718797509382225546348557721344014816857882700664834535262482310070055768089678529477905014076857110764680159957240298867582509847957353742935516854602691350184158215267049868380719342121614161202889767467060155797017384754539692532998828264537568449707879206787792407984642755916932456571133051022716404157534756078315127460447074428729049467007170758487299099042388052050505839358347837032688972362300450312943145119130141046104384778572723509696219566499843951360623506330745749399449173113777998242970087032184748264116422210675334041889158593674346941646492436026541983641152538282577777892074139392953481856902222627448283577687622439163885250919745779057792931871833535950278448977648552021391622296808449256408231219425865722035269050589773115996402819350257439144385559791781280315863697838508888506335785025025586251791103267560505605517598312208860868936385933398485233142337537122169348272304489286833872426036047785563807500313108227474971398517394200154875467288125428856713578141747521177778596822797935106423527087009078230690074592752369102471352008987321172222758928111191028663264872320450359034783956035971827447641300530309482393244524)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [37634798794635295499330,116243080259,2476178710994738695199375729755,25476934987603656580894705579697347,11151701207193275539104680104520384616791975109,25477232093217512236695176133125323,114097169612,3783299521305122776650426033358,2535602259293131190792034723023,3783299521305122741461758977237,139584825702491341021781845503197473859386382165209,2535602259293131100600671020251,4486009690011673820,2436525944407211570102243239134,309513495017335260598805727,295012731510465797989475552,20771653708129330714904572409160932,36749823792141086237926,470613796431079,27586543309564863304951944952030442,30993433484731068329155527873438961,3477198975971042546,1881891328335380997083059922165,229723062540940069832467704,1881891329073827317545064670458,2476109802223255050849460495611,142242811982918921434752784390647948544,2476109802223020797675859322116,92816327200402456211434846238802585491787050558735,2535602259293131100622416815381,17039108809365186159481515733266382246112175389,11151701207193275588651298552387853289862374691,1119225955967157794395803690277,297430878405763610013017410,2416739461273719753917286458693,13827801532682143024047942046662374452480255367,3179184782133857195900167726514,51026413623791783073045324313494080011114277736228871692789220,134469436172808501337217218265634809061178143679984,1034940113935654579764153053100025446164799288678968914706818247268947014734113420336436782591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 39324089906195932736127900856380831925829211170622161079173256239797952772090662864852991921884591740612958444066036114724026684579734001160478377936379460529894514471408655931378535511466883542853415751815472659693625499274431781993803739921599245333188776428085064492880909014866329912239900880091321315422895089901863408537471036007054173457270332975870196303339593312836206447782264201320311560745666362552431898300362954266262116292891353143435766258289353106557472277359367307284256083871780416748292673458771544597242801325199867152777887905402972180822958165376963436333228034678364453815596849624314371751083660921631659794925435962182104042111337934841205338713264282010545355028101318006050447716980851917892921006526843669408799206226434357608764593801051670157817452880689916498883371813924642683130972202222111905008005741409229274596393452684125323779113694629259554254701127253717031537241801701748600778154025836646822200867501219475818649597687759946038611095227554693877948687133191454028137865402069848120269856614997622345486630578822350329762052883928883754971875943728092629079394362389606661936430496466107478363948040077257383609841256019440359169058614769442273393495548769902012857676867775886666904017771373975099895071556529159309522931678125037070394934808335272752937101719299263221404492081787550556980213317355591319727244826724794778348568681388540885764134786138708819418992458901337684022322601361149630157255803229408969689648771603641088524953459147752408310722508230391068036212784697146138734967478574399254886670382503089565312391915951623259190132892705479490032697412412644606818579642291911016379854848754351305119121219205808631787539310751662837139240240850527164869894248859220645574433127327843188519935225329426077387302738535372135735154898537227155550888944430377884905540699791734797963004317237449114641961878702201024732271540373374332602387784999184845534822878602240048820324726153007948197576975856613885951692258031049969804106946650082854574342313342806363285871358741900721470827079689642978289962907915438914336871387405427063641323172117016235447158532960239035215171019247109326460513431800850126460076196031457356421705602045638350776836335496497135022169324436596084843853148872728320298570260623519420993874374989869061611074341849287366056311882054230970375364521661131292355207453829666723467245418492334924809422237318437215183574490830565153638845032416336741038280601524046620120896003282562953772585239443573338761442949780780197537357868945540901916733129353381882153107552772101993959258559175709866942172764183167996081811628565466962665769558111488405277209908092384275640823514489867294737055931567089090898705381268565828360289676690996906151955206231415304714142167596406326284633742327682590122289309239732541615230974400136272815004337778913086295812046057365624971965817087175179146631928929758559318453817835943117424)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [253892933046530586921427729203942368870,39109007160439287981730,8600633083084024581014113005086371,2505892907718823536585947916062,696982703006201152764478089066827624720243,760352814552065477863629504800177921582198871505151979,297422907862856753225902067,295005647204066382545823733,10304583255039891482117840882280446,3179184782133857213492353771519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8673977041103110170848599638260578045867648318335606398569215870469314998243746972327497028470138879933625740905410589329253213805005746374036771317189075294705224281670430060338313987563919287349632131104255304742195471594065729869928828514891362596977633285990594893916194499078798956568429278504706743900319752236874446344004079851463309629669149070461663284190896658224390450455972386291572408523664906670426349065091068756663521230862096839461780067645687513049973007228324175891140209934016072285051947811386303398649712532000181731517835098064890067181675538580084997497036590161888026431789119069892953894284545421750490060014570880813283656204145626852999702024398174582485897007403954956039052102752918054918110578514310153117819797295036393143532919331717053879875119748392942915136757138664837863343461210538915805719407689436628584647096200844475450531713739033820547106477019464513971316648733073972591717005334992139160368529654219618153049005638151177687236378990667028741002242106506537859511135380740343191039167169785354167614220850205194522912980916521637312069154397936204114179248387303163332566593534774434293042302094179848064732311573316559260260083955942209537612725634991567774139017516952355921880287473794767068527617222923813132736424936351229340440821868188598588054546133414347007030584954009983621125114043358041040402468701071587622495178609638196778084338229763131859818708559814742930359707117629459345011881602200048790474277648232572872521518752591267562644168396779744722973159792758013996516785256440263725051569097753451778624405241854155278587654716843765130220359060577934843453397618076298864235807486870652889721014550088733401668075992695960031516922994262322021668690283730319134967659176004668277020398204062119486542170756957232686300259638860937795544783349223643732541134533347256821992528117599354620644276654018596357062984452743426298733609593607071085791457407707091979382353349024600849839023707157569698968473122947718633746919472775666044986494058565819834456598399616412623951059750297022437898514699032035612350351120951123878071821958237199260511307302447007085692253319875689461483249184237964762772932650518089324127024503731805492861433846675703744514109648283942647708155631797471478786789350594544033415073882937864208269496576469278669516235879625238476826574858229397436625762602666206301867735974295850731256202029951247507989575236008924656042767366625482306866270998518456971162432176441716211231419341931640611595173624374422393800651308405704188788290651250387368336682396797158074940521984169707372435748027746115957908686778618160693893142344149157081251896438001196300633245605016246689526111462914854060304421879196136431297524951926358145039042690070055882792)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696982703330798934585419080196373282269186,393664356100100,28042365962455753664518,3525928884092159442530753193991,295005647204066382545823752,696982703330719706422904815858779738318859,233964330687434276836663131419840522255,170161874024157863711621395535512872978,265991427100934532141819923,3070196483124643542324197959700,115170387989,108808341820198209905567771,459410703171527897864087793,1388518230740618571661052367214966217615610,459410703171552091414866172,459410703171527889273858302,91354825628427037418284299829225021340010109381095,20771653708129330138457019615291881,24502270023535241852161637049772522,113023101419,642528218566996242961017271830360450476527,12668217197626220155342313316212396410123201008,20771653708129329976184471011895794,3109854085711353904159242660339,23205196053572945155724280219904500,642515589602803595958675721652855070468600,85080734004727866412452671871337376250,99063212540,3387117599499919468162947459581,3179184777706134175467579648511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10284128293474132516956273796026974373303294557491780779187978304854889444663840733667514487563713556450940726466950747003041592623370816275457575161513654890594697594880464460239578430112317255140343758043599821426629163438419905120992543964284343843034453476393860490119008948465530233046263155977615455298932586490561252541372055215516194819085479151442815287617725676236071007681045903878991708077115973696952695758319077716900220536572665354933058802181994621365647520491138929898727110823798187873166883256985470278918813312428486939119098900439494483687635536691680985358712611113531021620188904074479837133524308789479239557539699584712005563698166742906424989248062951957478167585263204494200888427309886164429788376366198364553605623740535833551832560575975562515471456532831063947252982849221789952590639158157298562161301927188801208503395863491362234799759075024809986094838511318773339699054912193445495784697352338205927612923003612671961573801581034814742192815336995896184669796429395435262657779500795467381829512869201348188104129981067379549856991596665856919888111803174367675305017329419647962497635218559792935812735788155987041365882094691243738118390282100120052162273889204403413449313604743613866069115694388908139358616853640641972497701673131894722213835526770639384540182517325462247816825430835299880464390727702842695219654094773533777249113109352273281807239691302544792599689760331365443871838187209290725860692446550428865703996793733784075535024178932726002969859954086661348723809446293308398978033185914330420810929510599037443770649083246695025403603184121279426728470952501740193752704700620754711075882079538265540419284781055508221672329716443342544096432204058147180294271065436736718367544713287469188399719325959873394071675936735431361414270238174557187516942761462552973542911459833561981297900132938634644375810235821680904630392680476664666215744464233533357938892806419614521008002635378501341598639399941329961340489592941915268712699544317714628556146596307482318590055663558540332323321179001144540024675940904490230037889683515841101323981437486315957158655110822799042825615615373878783829026583398735810739266530539129909890478442830797160423567028337051510152235784235371729963488510233364709136883046215370646778442607340278885033030271227656365829159640005961480138443063661492666734793536199190629757228719311742705894693421406876661913311218956903483791395436563197331092715533018862573304727187671702453295590129045083683269436239064882449171087193497272340318173362590391210428331176847136398929508040117157291081352375278455557762832788839318753180078972137572752013398301442594524082127714880884519645955160695115578913943684454008314552052039582852423726105790928945295718938268674555041326024005704686238481069239431104193500337785930060897193375689531392218386685297574263119065791584705137512462575166661700683832985)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696962762638974782829834699979535342905856,4594091680337701378,2416681423240629899992465549831,85080734004733911041550745017210808841,2436495720376259463444412574218,567391755512331,108189100591,24502844439808779122927841721166384,1361291651268710392957114270553727451966063,2535602259293131225981238651504,3763624253295746788246847105749,2535607095586705446466587896535,29518267666326742805209,3387157494051966750925712763610,1393962083753946968701695362560649645861603,25476618036262660111165412687457049,2525695109101813856376252476187,20771653708129330138457019615193884,170161874024157863711621395535512873757,2535609513438380717724418386843,3119751561396466806824579050396,20771713123201273769947311000169376,1227286875599762311500907668148751079717304770826775467,4053716906638191532,2525695111463248951900774837167,190100293683600364851111315795809741745,2535609513438380717724418386866,1393966072005901219525602472233518447307743,1252323525821113308850080198654436314688480,33207742636835680070630,166173297273991947844493582906240576494,162183016831184294040464415358588627951,2476175088792829127083889044469,51428148128861085148656908090298972934590012176225753214921727]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6121049058367278791646360623132395099445226835437260507475865916230923862081342120571347404477862368264112270674899350876324528192556086656071600421265255787601612142526905516831833487811522600649862847796442874367029839359338363764200863502567721222452687220368609048577332639957035326975773984182417104702665844840772150657171441332666931357951015459813205582478574820291111133573534051052720674065780980305408304816719948634483875369505666283513699227852546857882050732340065956090384914609909037277200425332075217983396410028960672743904523673858723285961157288353152068904970684669128968300338416599296466384407233824491797946691156145210484994358190499290687564314573530500022824869858015783236649802954883965604273302125699000793879972871329463956280231887016137543049775850970346096538051094056525185925492806812623638761835611208078702779710282091308096548528883266018619911167176170754990944933117585184032886883509649810053715687329228182659449184525300028138758406552369853107679102475232271704468494726611661177323505443557781538760856950283973530176848807876018302144695646603741379247265466487447155231317835380662411480093942400771302644580843703922961986282191870760656589266853130003736760762317104755512460193976219719052029203810445179249113537617215328545091613396612884706469274270014050640894633042432436160462052331640018082673301810362056175792027241267422551395019706487872102796565800108228220151467074928210094609529100145744623781437122026039564811745588027432018623234892511253748928610703695054480334081484645001221694354799138796785276946269320936815576097852911897560465513364971854050871758483739678337285683851098343607499655983068140207956608277730232525365653199087420109395991151529450417124315485407464939699560016264175185284646500439664661399260375758324460078033465747485459630948517521176456566808656259632629829103016375759900654086004121955659165617203330042999603017441020460303026585709659584144633741193025695467718749569626418773284565364163106368241564742225833861528094825436625341957237016798348721713991975420635985656306560367845250341126238254575322992053759927029311297972944245786755386542987253242953967668702782750524791525716526544659733242814923841271842237513105613424560929388075651242690101243392677301228294468511352642949272322369593200977529443093951899800344120670640894296551651423046678196783078096536542517901983594786277348551281598322579967379546026610358895830497448263485147303871247337506580566126367421486543960403351177813442473125344370486814214800045818177103271817240739790240634957157614469261399285852723091329764275881328663872918954187782924917242837245028126574002748629285533782600660364484570822170733444808218398733219808727713144060897643888038697533750947994997764782632997555314276118164518339665382794974485326893141131960241933459585293826499043411335300610639756898734179132160641357821722110577770973644793847449)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6130712573396331314121135381769653879516375176382485277696,20284846099372637051291845802929153,3545741969645007531852361313282,91354736289327313622231465551916300473875591244806,298640688876356875851017223,27585275527174011430884148840639496,3440877671008906251,3793203037191682791817545264140,85080896402660028639841881043818785806,302259202013680962824383508,102820981781,2476109802223020797676396456985,2416686262338793991162176351258,25151356648453666738968736727510043,206051029296172733480382612589713796137,3070399609965988300788579675188,2079970006076016589180923606275900229430340,2476178711290643473426494860357,2476109802223759500195002756166,13827823316731744074412860492562149935741381710,113277929338022908812024056171721091163050648087633,46773628239753619989043458146156486531266333027423,25962752060549764298616001279208544,57850286539813209779297,3179184781838709303914417499234,696981374102832854185859927442766586457189,49620195625686158399784588353149145788844202241396761979235450,4449840131882396798,36454639629449380998271,2416750342048872217323494321280,309520579395704286870809730,5841967860068536845107952072797318,2416724952245188803117622111367,4558164037853523081,1377629194836869438823838158679491644370063,20041437432704827287002515067546769,25962752060549764298607202233396371,27747505077726246326192145067977876,302259202175821545871060121,20284271641986765278447933101681821,11330123518952105526889545857001233527068044453,71918864224110711375746000257670646989541924716346761210768562,3188933404174855355,25963187886779513899263981252259005,748379096923483623256720213024855449201747036840012994,2476178710994738831538817576132,91354870229917434479580104132404965961532641520839,2476178711290643473426494860490,411425759525936177991372685115901196223534549837109327000329923812,2565253571358393237405417876711,46408074408124424391568101048736890941339315449108,2505885649293406934010556230933,1377629194836869389253156917743445200219415,272502124987514570634266953187492834587,340174602486756570897413295635110450776526247634122369342878523442646222646568,2416716485631804297076852829481,295012141268764605510233386,9367720326530410720085438020347851903708923891027580759384,226183703282669611571915383508169010821458008124953968298392384710780294671752,378171311142020160681539436248622742050511760451718923800222069870649444937191,1556465589894970981584345450628768691453065410310904873748937912362870583169436880763451354623]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8340372969226220182488224424468476271951407048518115029127043764865745959647888288876773817762347950089456430771489782412505464807162874666598505127925250375125575243576889383622662788515982351220962778979414398517851745781758226032367786362054380744996662695237128003325299912957537317674612571649328841701406931753388304834889275356796356622884140910106258420443845226337871782725268629096416610197386952433230918840280980124841589494054643301962969420839106152831572315622535271958821473861847432999974074456457093846562629652843399391656928370785368567263498355114035499975014054948986572438404038722603427176955762745729921883742303954875248340883354980754668925118489710430356724021127642224776309162177984931650207384043122693881950288867638041715359367656127792537989438415928790862317257289493753678831411769586530617397778857021972517655585798756826881371504557279418387549167755228340407644575198014487332747348783136762402648583478093885022711483182502710291170791155330294113464236640458677381148803629314053352893637031678613869993145255730138910548906051016276959339780202828629761206019594056664658043237442530660889607985234373916310151984474849905950708320948482064378903827218057797792582930215577751280554080243344886114552720973017926912528814430058612159963759827493756882642735010603754698429280473505840342343602930385249692695763019886377244616455393381614342975962203185295065740523871536067538875144099542319375235892758637292724334728303932615080578449399422277172674149839307440444049055784237088150309759885606672690728432598101236626590469153315384337497890124365119678643533064853190565440858865556282497553350657765010342976757127179891610936499707083468786648368269033174367376239288362520010185400844717706038167793884858327420533534786267596966745797611492852647371467506092449249997392841883215078551861065576177232157583415297104495400828133614044683179939600355385408840769168798334569988287633230960642486884341488843157003811636753370650006065354803087543814324714787624044186069269559215924598223333967885933488721873500344054681960565742675180318758582487040179523462172945394704675621685797518460649568483737765082950953673240572070409905417657662709510728708043573296627596865676883021398525374861263154204748606658487555993736483928568900080885537125224874977095803660818453947706075344964659995782499788468659442841239294733907288659771820451230005095882137380469158727536078377859738940700077397517283143864031151276593398822439324714512951314294407016265281481560032420581047505563473976586898712903091795838051813240329806704997706770390261349147689315858484892050657190775755025980373945795552789379246992835646574390719767044354242679926753890301481119021408579174091172892740196909364815134211838835265875506968471870302649569117494380939431005046128001005566130584340040511518352587780350116540682831643461767499179228049250409003702424221080762746101769647707261783248812)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6130721561997177874397457647681860088493398343203268734795,23204037333234136150493706547179352,6253330185829750025725312185328190729346963962791957507963,2238410805652417500228116131719,19429016110789766908265831976464088670110292381049882061926040779174159384679181397905,51110158660965121627333578306284867266358837026555260611531872743829251391631221303262720233662211090671930519470,27747505077726246326200942503178159,130085020463795257476706804180143847604143084679101,4961120600149008052736535471042753123619686217170676251411358245728199,20771713134086033617346218424774600,93181881064726010073611766569117683844752595726284,30830530399284500837729454212952013,1328587322577175135909296802507733076914127,6972806996425815271811661817889489135094530663712940982372086540233749267398942130207428443058902531518902256,184031333688647726774148671284922525192495351312451084326096528949371123863261875212464127]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5911581400531247695406939898176768047977413753806559274216119094122370034676428126152587291760176759215877234429739554300490137238875082051416569628163718488028480774862486001437049889830129858980863757460842893232299567108331163626262389529152806225737375890349542742336634057718333870961048407531060761453936829998688535682268625936410564975532759623451969027597923877567104414272525355788601797264134269920516953747370919913663651221317316390426034855823215491329555991085689316501968070565268036194481853530732268322529127445048528099784699948365554357981846612736882546594451081959932790378345779695208993503356037104046187537422740549391949088743721902711700848056988138132019622169444273311581058178759161136185357686199054911513139885390204051502702331830656986730962822115700633576291664108823044423690323016454050552082186418049406072265625730052363068969092132119258681451374474056746842653811601216485003659465325732693815630348850875920784181812536905915754797693514504843648085096484322974130921001049736413889714106710376763613766421433984162324934334771426606190647834171769487733981384998812359316777916130286959219165048178488933845213038294536452968182890868218190553610737375528360447941108449712739507238909739549039466217046653815285512844206118637129174040706312349736770452875906919331353587414894590465646290487674989990435072687469442805904974432949091690883762004268795192746558378679636101637487931276359749473233427373766998519381606919971708091459649695473288718020598825593410267312320962086132389166458044394853033446757656932878382029353359141219529708718040260800301181589811188083487282373772533799191081884565235546831321116316488802772172746769194993351334278539237232072962702728372020245923174444114418007198623634333823989162995506208940331425283105042559759460201612129807296151914978500064502660456292394426121936660409465551832656648328586933139179170872698622544419129241865686770601345047827414848374675876852940186683404168526344322743179818299070471848374448784529262135033358769881008112358714421651569302984539574052078348524433727113788443863707474807247686165235341806805788822317151397360973531185774978331359636070282141352843660651968172694670461034365160247312732556919476283002878260772277238137798257384592410084158774796362012901604832103321751545368654260181534849143694160039532990428801050732658202647146978279160174393476535285842137003893945442324459545496339720478445021626884272794378217818961877919745171667479276326819605150400072551358479322096316527407257873038713407724200809055494387593656222062873699231824100529118890771276875054588266358121002718469878565920917171673019654308956417409894381868601053142747650410219450804886788997835743383791315536220188485904457229611519453150842144688780)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11151717557363373813472182582677182148154896768,2505892906980899660073293754753,2476175092039546285804037747074,302259202175821545871061379,2476113429001218344082526876040,1361293647138727144788024194284938932662729,166173540910489152235753014790045970893,11151717557363373813464926519002300348607640054,2476178711290643473427032617463,4129915469156687636049093800441,2416732199453543628276151595519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1581689288521439875136665002003904765107304383445766471529694739688275392325908724850865732494730907832541937854726671920750825488563304295442085607170825702677398909470256334117491726001229102720527816716112588478626640527142893887652581385174069821589506417980588075369092419629485295384917252257154259327374970614774768297605044629794360796036857505308413891000645510181971941376250423212108146885860973974638475028058022730924775562423262481981399225553062202404640004465210561727853213913847198806358315024819651705053647241031343588541554929672593707198738236811920398113806747550634550649588643358866473662760749686616903117858434547769690181021693495275826986781415599864838269952536932640750927654078240964866502602252943262781988104714179690760216091974480413494574098350064478553857966552888161405079150367974664792102005692622945960913579211486526676000823491969464414415572572635227015605920879435442387375188479366824857548133694698436795052809933629940442891795590921819848504082894891254335748749426325224225086948507790651328802617348755524524121323860227839794833107771008467714865529351337559719079978603494665154820902870983174354999896661173152596151957436017357458426503805464114734649261295146744800435782998172109487382290107886585894244845636796412453873156967775891162946773181288921386470161005027765971702098126971101557803049315417690998656932588181278049644191080045338614938536310999250443892459757100708291488778457196094043908546000161758353708680396209386958803324363236061078716996023150973808838459756145748863577098853588613664084898015898209610017076046092169941798270839820527913051074251478403323272210634192268390706531874716854641520506982537624978621852352239394146273396719716104526196912246038494145117758906941903878704281378312166919506433085304039307259332462017751852271280788189493391931410141935328958185585620951534227709831263926033899781453556524415637595010664379741338286129925095853503004079403371661275182219537800806463312986905454986414773809462133318349609275590356361562662120614630267518396220911480932981064243716180553525386746292146728716462928995003993176606873984759663338004366365211128801384183353022435148589974326271978514930292268082602288730263509460460996881564271986781509798042546625261298988634181176123113748418550870212399601255769598977094241584216481227734076500877705845398285243747980390546581821817279003269026281474351208858508117789435292926472942453098624411472876559295073054232726636477918705888031321228442531994899071336719915470223059753096087268839161541784077463942082688470062836996283974873293830816683580708362682487824174404313912409028454809626660224505069427172575822174408732434130031470300693014386852196333038681290645838724)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2476178710995477545053077287455,1377629194836869389251976163898587765944882,3070240012718399102587789062711,2080011867345974157466462842796447872037434,2080011871077947438941231208268982317199931,302259202175757743859643083,302259201437125628630381260,85080896432399607639446655659763577550,2525699948052241750989351858902,1361293647139083717463980197839374051324716,1361291652972521957946593408415620040110894,249905248999749881418699834699969442607,30507190368170103677868103079572276,1099346371967148564908167902007,1227283948269800053292459452204080452702866497793864520,114741705656808581752764157055650083207239662285642,152007945772857442984475133914417482723233639609176,1245242880389322186357504486359539926188499116819198813,4053725705953751903,27610342307010958288800490600369121708963712554795417054391342771813888924,302259201959613575892644765,82361705489814785813630573824333767012814061230944406638146468,11151717557364752710266528405350558632764912559,56965455423790133949360,9087004830548429895833728833827764,124345623731514508628269785412986229910426735829417876290161511318452013606340940839662535,188998008781925641108149639579070201405749279109071059847322361774130876545231895754585087]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 318453396354008638287619808998939965189612505510641585281995984069947923074395194537270159026865746061943764951801853941133591627345440103628158146338609312236635198022483209883846226825774127114901217201358399477212386025008910913185242322698179924567389377934193710555782367260933186125029582638020271414565931146421543024000758069257015443820756348061235448827176535790853720729577011430563212042879326937932638539686251514858500030899096242376739839067560997886213431942365980716833239350836445624588270686465876564389978136932137394240020815731729752117991802010328468285719100225931438773353889232701148333095766233954233395072946587903343711552256914590675932238246786314988106339995058114380588024583168564002195577764041554917026014904771616671208123984766852169499041043980256204958731880967217475810486016554622912387416933760632969474055917839682672355569016664716582167641300857804995469125971210638952370577446630051351572993829753045712923149532379569691347293991177154936466907593274854765457748670820923977731571459800040539993050035057869812697655334701333442458298242891267041458600062357219411994539194245278278662565296847816356513339078840621091695888460865667120962574291760531721155885569950715486757598623583742840096872030315947941000479647774329049194004193793992263221528048695241558453872737208779692856031409964476759005164890748973721385132654112314824721523537962232770704007910891864529753449282474597996960500212338827102216363785216667925672637648730238828291380482443769085067546974727679612661813568943857439316163653517047240256001511077183586647282068285633343223570459934870152535779994944223295978755582426240630929578129224988983706407559463306718302041825713958406397972652087445775240727579846665813088918946801233474714246031898937049408615034003936069249479781539947201704582785254009709479992748095236766159103002444883917173963693518909228735013765775501324916961493571500645483529865446223832224380923076859492957920395578406955557420629399438204652997413311623165181302725248184911509977077485439326828544831633311300194109956230627600079285174305677110540801552461715843594079037938976838204495777026230085923088424023925630273930001664441626911858602995968466430751379164060016250610952504816083324873745250525801971299365386867489022285570794951267441916564437078477184110485305487050838358291375055691210828318979662539877738442537146486984346182289297296191134367045412701228393894095883216047988569331717859345636867346538361782806924320698382160786208569861808686788057681435739295582242136094406091824540992490872936468887029853273305237615952432296308583998144478792107375209630249070674267285100761459155389657004036655827937634501857743235233265065653159552504079077589756031602510141847942199869826267844013306607078892565218521160520903746024543249216192238538089841136)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20203726429767423218166068847719550,6130727549405125663367467941890786347938606242645132588210,2697807357722587399395351190973999626329886682806866845297897094634870620843193529,3783299521305176830842949809339,2525699948051232825922076357821,2446464529769180157029519602878,1687964713622386036017249856649437634082018,4179203159167875104349551075873931698341913960640636192127238788494576,20284826295958785691728794496054515,2238410805357143489860878546165,25962752021863695313052503131993334,1344880330191684399660150505410147036607746,298640688876356875851019523,50222920084726789434306297379076717450995746786788777108354324,1018640841821161583999716343604305891511258397716560205669243747007690514973975987442806306184,68359863105650449003143872052583167216471601635639494096881027456611160316015590166715809676414039484,4587550515650151643290315814639094534886717821990593508503249422930555151479841962063969432006675497692575199,345594626592504562047143320549163928319946651395739362748296987549257290429929,939937384707021837758234336878014317866312093111399930,10571751142997681612343997307982909004961035775]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20676567220157521553466824677635251080758648283991059571469604587110340134062422541298637921062108365015072640931466318021442810907863358203027764097416133934412588150820573803519586359982842715160570402377698419846925471076081765937124302188096961588122358839951386853900584496297899733458992180877298617402642101729641224594951424327368240936078382376024485324990580099228235268520207021442681093892906765613979957448334789431083362092476972073005694295932738810492938225241776971632972755281688213108803865060054320292113406007168700850731633920432301988005055554939609342130951062736761817711339404550365166131477820150954932516505699038893990310487535424383310736996852862477763810984137138774792128251188638994029200231891852623370769005213604042765126093565440456768517595411432022560904267278652560901670915324056794378093840064966490271785541045190120844580766191889815434636840432856481255601607558898403391205083138179819366410485827828408533145597880991745910206895264506353286875686227065702517431147424890198992887761262177892370274213118331749338061096904727750776746391298944751591658104722441883342678740337160553388989180481343599263448764022682901692401818038773858706573948380351478642037928500819798401267735056857968723057774798701718149086153816954340292901612410559352569445231928131658212400804573490756409145193832221315326839576641081840323209700229618122719384929165813995360841490164349357520273604125092203632522093650239139212018173371497384250845060983776222809477318348315563529823188618314572472017739970474112981644009960445112589850102287710946657126039272789484856991621900049414955194739804121779953727839040854577929684843374734254734236813430032014753411457947560442831329017450864471322549882299679126315967806864170044161468600590594247728901964777080473980090399611232970736720924644580078259980251038200466600894984949297227392763945508671780817348857065088666056291459244927917781813625983101062157220028349485601500711873429096878843801110451340382979730829884708361195159407558432984764318420298453298520153082658156928428830221592578406026604713739907911451778973589002352226724375519355029925489064693593652391766048991687594169012541101333504001279413010151061571836362764088731385639430579208620783762647973509633014407230898377427647776948462034085240148851581045632581095906033293850837735253249200830984395461721455859231435757841035845008912563024138989317733060831043596915614979826441717722248109399392704098807136207734995408667065799996788456932849504290257309059617721632395659575777844622447276138302200981408540886144935671699394156975059740764840113053410243101445184980145518020260251318465713165189353827452862690945986488971086787995711471141086681633146436222252140916416800095739916538856539763310778254292)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3070273862641348312204681230007,11151717557362968076114572517695103521004598968,10053931100164076682908321697411912448331005298610989381315,25475964287855740921818967542937286,343793106097701075352494411633441967719538432789898259764683676447212456294102,158196387578636864997517566537238755035,2823700487666000778819926936443973926611055818014013573337063109958227261103159022,2823700487666000778819926813772485061941518319277516819945687562696285148825597702,30019224103154753232419264168441631,298640688876350274217326368,763345969949920657437171897615816602473167083340740506,6253339166392069955381140080377792808465123357859343120302,3367343204000643734258934495151,3367348040441701879318389077937,62274979939592120630214412052666457950113652120156145645795257,2476109802223759500194465560506,2476178711290643473426495420347,1128512750057738221957395805623569435081873480480339938,516739658279741014548871065083753418222139416557669928209302337522,19798018794802541028274195827767285,137392037903350415966000053705293380537435035547642,41525085235325834049486721815387400694333218336001160140489305067521259519]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12764993928116156598623707263205645867341860552697288014318273374801170183753733888636499207104763140841550407290321665999916511717102433908996680139323911127772576846715715215666243497222048635001465957169594599755363887788036627728916475948139568299325009896987362413113046273107376277927726500195491762854869132001772642726977970170542566655304195545568672786985632021612025223808713995864589983179474040949493197642106039909959968314483976295091823865357863298280565060054785422785554930485791985243667459195545527008812404673150207145284495242337682161797883036171590992918135830123680475747074016082331805134921502914164696131221987048004095975772270869961699242263814827376633301183602586053922780078783467655276467456787853514680053453475190882312980250492281985392905451341471160134998197920798990050982675209669457740961375276894785204570377416422770295769489418069521081726296154417302237697739665192718334926092768543723628503762530821348668026269783378202376133629300306642544085626677395784050723350410054721026729233782435085681131571626111321960835173945878121106985501691940562649065999850441439249337260230590238890254966906799042245546324467139167111587855703352524643711959010672184998209066558989042288712048489328408418872142269862849535724059992381435224442521395873379672461383796035868228947031026049900551768699447170644640318885696865580884690632471383237707943243333828505690476412171291577012832618953877761745041243640647852324910708249483605018887866674544158546114195929895763870003814278247371725018631815031277410271207178331167013525496756599886995970614762047196284409285926566284557245031538960179648986995412587130263389461497893589474897120135271814703880370675622936820398477125988294063275208387190394998561150661730057613980991799374112897646440297166407865080510271332087398504585365386571004573071468208355298322432011617140643685402166908167987472969918906773550380213176938713198090060920676101025663997802626235207987092911647001589420209698139674466369735748391131674343316167966718540150804402024116791161725729835225509363638437772426240024977950037540448173996396927937443895607359382653593270400479896984959722796206926781209297101208212070511799168472152043944524810079017935494727246206834223774695205628218746970173960631277056735268317670837239034000957503683624992503724262013253886623970969970836362533960734966570273226395091339031815668135171342874486691645987330219603316293783244222714737619501291248822397764897480194822000330186673679515983725780305411117297148911743438829517079718113057396963305518768021133715311964906332428219317166744557984224230358148950563035350145329026913155322059403933707881946079078185231346321501880137999779425015674520381245811024638350858656)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93181881097402424003561022658180737606587778742341,20041437438741191216707598042773574,302259201436973890924394569,3109852876785534289526578067719,748379096923483623256639083406993319323258476155255215,10053919127174656313486804015221964814435422919639558765002,748379096923483623256639083406993319323106742476650961,6228819237738215733647406527943398741859600166930467142103,16771505347388952688780022753581781743887464922,618760539099147718667504809633813461202791566521519921626068171230,9220250533508430785170873507914892071333470564425076980193,15421809463734468875351746990740661501687177895774594290915459268585775503294822234623]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 37403370171655908420778637522305549996834341696356322628388517745393666427658923987888993947256670059676081157854063903057679845520698160256024000255344264240118642749377065986466210009182983462755816679312477107963599307701551387686363953152146306191884034208236396923244769066366511372638843146574266750270221281664127625421623920142906427157879409874583747907479294768592430217093403345018163767544784501750439544206617518936342081389951085513536745145327544353404562296919916302255186366120263973462906381756845325446588339668610893409052135775580289799964237896473018258985566602722871312034309240483017003535846410501064534869932916847920218110613006962146250901770668685859970027725278426428027377676744510052364331372213604755041951123812392626337988496734639068397257607872997485230811056662565131716608635058549301045410191005575805852770680276279444417667951807089875432066800482066194712914942958018043472136487931666962697982425514733925380450812713788929193837751688381401672987221486815310537361954785479192419793186240531774558330630939086324337713230652876513190547553354634565270450545101264701206234023757085177320795342782506767222734972168154708527397322186903582980991295007090066450121203327187910160871603229625887413265944381715900231755158605075701675036833962306742491328434261598193836404686771343321990632887205221907212668781105161152999669081663886208342208651174626079234544659644228368454017519099802845352532512316910573063323737929786597581033328089042793472005972126476561087711322986325196447748609742666713394680753886415253217869181126350321843110414713624032255755781675326631360713837610649968628838993273687385005156358501674849432519744478894893045000209118821618659253573146544890454793844237665411949136961132888698487551834510665719330503275461604275974942405396281428272414708824204719240791103475582357181706064585274550986089536786770743924398007643127448036992519362065692672361750440893749118058770193377953158379354553856035697826752767301903961978719635750609528012909660681591143445762268126770614298472851315671143066479291045641518175599292052961862385297876668466332662371855201694552702296876616492420242896176928263700874446121171635996703660521234894171515067435837874404004938676278741210833251852345024497907504793845364757979349862896378199871344107064906234148796963898899998067552920198578089130944854563770606135156246336983288953252776460376970826871625413254295559205944282963260791018664790773342890864590200009017707896980632475548101211626983518994492384952373472421465925580640336603595477556330338730662511360832929614099087482084709817911022359701776808404736652435928725151284200082281076840466368655683353338559445082324977504959207023965769587845219503776)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [91354870229917434479570200611205239175183928539883,757359659243413279084209604541010707224788326114016018,6130721561997980717558158362280387539335864381809312283563,2446464524013057351916476054444,68359829718626818355778513196322147659756170835366339629194657720175991649229986424085197023761546217,41524235977255947025463741941791418898067475845687979338904893677404699637,12583561720122744221853019557686042156425808618358190685924142797260508362900474944249521233345535]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1815659876975741020896112668052270553498510056047263182012586460226487417069453302606016067143040342119149342640186357524820343994301955619032978535250152775920153229715127569812531197416216352527932623342685631180777697996226457943411780453735290913994416940396569940986693185172089169482854098901184607693449409546591585502691971447309652592191574654663907042395657894333053948155249304803545177596112221923034426469608366074555669729863371377037041934566489012628107759429774234361282038219312716084153929470972874253795861774589644081588902821222769428910641825088248498281695326806797550694315699885047095060007329111337588624687612708781751463356339899146199081407975213528156499810584381939222111958638968184281739296061070165179829854662685665025703346881163396869239131421927492429496290746466175736196457873821988129181816251847828454497644359958921359012261241290937122795051065698032334426910107386676574472934263967608510692096287457503509680257989971175676370330011065924050395527747296229122072650995921911974355763077877607103237146642427116298916482533923829815572041318212710869473139586854078380157229659512141021953380499517793782581122476803813091030890768675876371710428966879185020524033797919098342721162905711932422346656974337927809535307381947647144885981449521054146957564854812595118744716026550900618774045746773926568919816738527367113140921479473743544852257056509353276878349782107990270921318949481384843081900059815227384723457382297476184239445655575538501837343673446944110700278876570966575504113547428260726494015122187757097663304090854246867208988858067719892459869021936603359288809191864392070477163255568534298831096700120278737048492195135443715371306185228729337425584740515832898417803166938556504722953943522756551593675182612825889884835118742365633580012818004758121501296116962250312325175882376965969175691219648993085083721201525504003366306939615510761025692655385935117349573966380483487901604390387966167394908586611088664210571775102210921446409504097187163634364223972308647842350376327867603247266034952233080103552882608183533293870662193087081728270677011836933820112381466142487351988225005930433546098518690752023650382601171801983157126860775652079472982336962848857193395899008665375242898133375564264624079502286608365750238564456592162861653113337986225328366885097034615849653357307182411483014242293444659906990816693800924109213124609273834828634165902569821378160441549662964782873461465536631751293152793179612682460701547708059785817730708315952205211064524776909198073485506531359853048152990363734520294988835013411966595888603644462169387529243726691959583791853945557660038054259031308773431427821979688511816491326821682858346431756)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [113023040579,25962752079892577412450065658690631,113022516296,3152887019799788617,696982703574227486887171118535298458205259,696982703574187865551030903098822479789133,16815458861065705349108223685051515636670184538,2535592580064073812629827599452,91354736322000403752034418348044368769859366567009,3763492480381408725488492264546,33207742581858219572324,25151356648454109460826506562878565,1099418915043443793822948605030,302259201437125628093250663,25962128096456822802563098969947241,25475964356764069755843485191027818,35569520432581857262700,4630195248981490797,302267467199971058545212526,103894137967,166173540910526634396829754242501327984,4594091676043066481,2535592586705838553247386483831,42186844066464426763874190343077650111868928976216531286301942582164995198,295012731618618168333974655,50222797401264573983701378794342508057318067177238361825492101,3369077396246772872,30992789678531565876379086517943434,302259497341694940752460940,3369068598006267040,674708497517078870742470491740408802688313918752907471981544881348,748378000529717475388487182010061281089798366039784646,45677100527549179792274289617232545303161377635538,99601333459,295005647204097173703245012,463037332984372599205936342,2535573237251068093545686416599,2387020432536822460557791509720,20284291499815709083453422942731485,229723062631012060769271008,2525689059749898885415436729570,2387020432536786422964679523560,2416686261896054156382867897577,559785095598262838849893139228559049096801204408138997,166173296966970724858269667423151602956,91354736289331303091288756166718121663487421332749,93547256517624185474641422416474903570059848465678,91354959432906869314439825523656542306949798706447,766339125392377336048487953400678248351676510890507536,93547479530520688895026478994129737949321184820497,93547479530520690193100693627836645081945267125522,748377999816022840333653199352082945764443559263091987,766340952314025494062124360270343257076345722644348180,93547479530520690193130415072063349791998946721045,91354736305666850626666650311533562715385099861270,93547256517624186529356439624106231444256461569303,93547256517624186529356432367304614741914494319896,748378000529717475388487182022153785948932626710150425,748378000529717475389055178637245971103558492579577114,748378000262103085165178979846020070423915729646140699,748378000529717475389055178637247447239401156552310044,91354736305666850545487479786769458530802715999517,1361291651836707020142099972760965024988446,91354736305666850626666650310057390813137782586655,11151701215170185284008799398504969743460089120,91354736289327313216543631586871005728582846266657,91354736289327313216543631586869888835875258383650,418008380357050462486878434582082555596998599041284861115550547235,6130712580339400891551892173908996848085139870300197502244,766339125392377327407775586247847869439405353088990501,766339125392377331396189938442911750339225202330320166,766339125392377327407775586247847869385362157560544551,6277850115214355185909873663927304615797253721714681593128,91354736289327313216543631586871005732981966519593,6253330186560500964187440253436996286092138472251693088045,2525699940082239386073912917295,75733233158877711506268739539181513940705201946513028246650176,1355845140690974540594698501302446861040963,2476144861072528306844050472261,17038738568856073429723649620943569412069211487,6130727548308820860612362150107163742834438600485047516643,1862194608564346372147537093860866489564651,1763032157536780691038927044079,8511587909535556943971791473523217045456618578693898660917849043376988870330635966775720313601535]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 108099771681115811253904036000962092363766149032656766429026256369761971969662090705019459365881311942383431621392871653667899550025058838472199325210686135964301932437131663840379954271320744021074409363804849186060877034763202986471030474299549345255371613304310164865379126012412782506352400747494975314376150445582311418735985293307889456209437591562181521883245232315117913199934795346262763143132541874769170429734320759845671203045337439305905675521812908435114379735831357346716031715467715285234688769855252447695410171994530282874763869454732677458080204085591351680153152383009222723926175278328308229438177024771526230897052318399538291772208905124331862631479063390387349659838359034328802659235246936543919654449297093684225305591846666550100112262675313351774197612696393603211764801681337630645189566050919129312104061549337190921162747558751629800065899505964783104566932978824559005887661154632586885729864684457526056359564535823119159888299973393562350122542571945934661956341666176294280452804334341486384965832942484626284020797680385801448311421814329313914198877041368482908860179373637825049166930954821293701066073488276918693074710144443024089530113895610799463867227306630991729815546073937826633044901998896128061468740195488498925120599891186808424471388528711479395453298676180050882834846318388053921657664666039403615005205191330561881860859025377834316600201099567406745728095759959155462081423200116515129925097773592373715509233387994528868350001087275533158461764470526581744217504638407419090680199562943427555241695819403146324941290064762883194533429560015684886401805865328947136666221448023075975896247684756653731672096374539314826783990770704824562107468065762558039077596507670497161079555325116486113379366482329707249488371489817126524058558479195011514755858206702760022092899067892167324818221012703105914370000883799647119075916693851123704534277112607219554208441203901387903886026401421418373974017693108790376551598269878966861755736586054525381986902594489109918046992220081601777945635868523385501390649258988663036521184344304871004551568344635680511000219902878451773333166932932222732129492126531733564115448911413500064655400605548362349928218836953621395474114492771057644813755642579088882384583655577052354141850201736576353528850716553819468176067014479808606570282347504371516926463381560164224581055875445059947800928308258438260119048938735988182085982461923337335593852424707410332224660898768805087131518805372075824230257617762352214858374342961487042893050947913871853040477769425619331464542443482458150373517677262378708032971018740748892475364071305883367936638626483288805977257528040967314560859194692938466012872498217801153768813204817796432241733165752578341390163013816200777119589048797812533970072312075122395810614702265942425714364372268192318124711951734884371328024528099928312404212973409247210439680645409656069178823440006398685055404492802947365099382243414210967428536508297569842956751327303874915871160072101565373469888655417179139283374632369392292572591140049254434263789)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2476113429001218337484919357053,309517775202462680950521494,3675253993133489829,85080896392779479539679114294409543399,6277865081356496863697122511518643339315074013014385114860,91354914548272297362610000452194932496421737807600,748377999682169349870169026881464157778705246540414796,2386975699329657326732950683470,4341982467162586962,930964861716930720564104907504117656496488217524846426,169496124072522344049376725302693576631,309520579431865049446629305,3723874771756449871246980300731,170161873885478352181023139169133576125,6130712581434991852652016125219445944825814803519337283560,1361291651836707020142100026804160553435113,1897368297227240904007584662663419075065604569893024458177485933026744212846690303]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 992803427838661309475397169724533961744903789508549906247595362730164312503551379740433572735702440384624981146568376030481751095146017776655758613351992797051227926232004728995866391772018171409739207516667615149252625480287824605753847319899240027394338200523661098635732935497196609327759293608321814816139477604954888717093445327031362003392791305507615499492324709219906790929261924351717863009459630993818056164646220603651341981767412163917342100056562551975858256459491143133320679459579270612736321909687378032135765525520629823417220416775724058612964095213976360077591202144309495632444335745557290683000784054163491798503842587603872350935357959415087153666710862855276907023736894995103771463320340116664010806367522934844711842662643943849511056206508721053746626214651235731964824846485477247346387083584088261050620098506277978350658274874639188511394139257309977975907602350965156725305076344464792323567756510237975134577928547899724495353672236709662066839464854919537515948452779362659002909874133831188815304952392045479395410822521974178288728778351088166907298310515982928061154243027089792481500521847922055593894664950284825635435813964764568860366141742302878606770143001110377609359680879939610552955195830730803558195508770083084192152597489292594069986889299089297224666322207385651882853741463053083660208122566681061681263995842069927699665158209684637757516382550586204945619077827513151447176751848351326879653386780367064233237367147010127810221324899227891355023415350848632961095992023196207659040908463402661478518217563279979073530948695492737945353370317991832882760842610178164068834400414804222758746148250690685949379862268256744744783809644259391052296872102874561969434139388461988423321006243077034787315122397463454277829395540383791481023201918314982831633935611108922212124197528256935515852905174434914211422834014437731026615285049918294343000357554145060026563363556400386597045331840156925795166549100902110029930366614710175884114072121214001044013169636379677762821287907571074169061102794734762138631004689849745852222975346113919897248532329481805888695347739744664929027840589540465246636530628063566282529573248654326043057766008211730866432610706602345927692390598248046400248218241844059599208435154609408865912979887763526203750250286108864208233103634069460344763844180762904724105160469033403773225194071812480966806552647223446598223358904518123482414116636694612613362131544784173170839385666378803811702385694635715806832950712075677077941574900251801425142042168421035387275965898399788374074075916690644709860459371559809679612350777072939707005485637693643511383418205974923631697169759741573262426648164154318491241681410039540414899742182597448657968751590149081101555016837693361763713670339107874231738662785708555198590678330380529)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [85080409565427763549958279939491348491,618759936350174734596393785551379481173165672129147493858286387214,15178938793306739708149001996014715725752957883207600261311555966267728134122761699696,91354736289327313216553545990174338858970445922800,229719520333741153487634929,91354736289327313378842550307358385660968822260211,226183371661830819329784923067243825206016606808898654957674589077193782379007]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5103314203701643149651786733919370866370417033912378452652275626750843270668659446718846233664266280950448695125759706613639583628094509686950905429525361579971956154057769225291083615083748007962409265379032450258997505773473645080553812734250359456052535459970730270250770386080419210677484089648913259491716601297972521616599473065217495118887207776960722133363809694218246691295039529380604124444032463119781631991588060730147988644649196068773164404016715975576617432059421555047183368698163438123318335822352832265813424644693581614657782066269925373039031484271419746423185685212942932629146168806949941955851780328056581743357445340678266423698963377752733648804229881639284538082548135138928400791460290117918616586981577577240460026127786572745288558767518561020088552369264723960751156970975951794041525084637225627840884555318863605254005272184751280403084887381250769271895591866013028733388807740257909442839142614210148046138180479868573172455683229039408486104167503944531118590628397330207477345585397758718392454869445124644416417321150659825496562787587706486366486506483977766174510046588007617006499665962301224867812473152634467813695064460243708956409366637191763155141996075685404190409132312787844922575666079586220101644292369971370313321909801716610374688414807556623142607045216862980433967196894792051768649470338383263747637613429102526147886112201575424752226105482923977278075125634294032068626302057423992708101342987156643848636970193463666830522026356001607793046918561375248916952543553121872844674702797651320114426678200695339916156888359471481176254063404256571740574305418671380454154968421239285496964771962077566163815126461574524734933913626333879754765930686322037297698677010284412565280518463053446398584867728269737319406063010216062260655444761862378009451584637288683686137367844469402897841329030105988963709023202575313674890595334770442593672113930813599451407966188013468588107171891590082981528137507844298361858539080664507009665018045081589763720466497440341823699174660696934679843583354570481185664759477697343185741494137273548685977231805349068257212754453713430948313752110127719597997532131554045304750731787577049724156502638629628983569581953683309701174755743242939064596967262591080463409908505350925929888999243841875786855549696893718230363999095432585951062559012695352621738378796560722806687981925929957223914629081905162196280490377751088248382547650240266189265221711166180152036589165199418769014105933105016541023106313447619077689035525701399146612976335653383850638933032598942705284939828854213773888399736322621056345480690170805814690867385941566862913405544823966824295399981266230864573612586255533331982191363309673432237089382327652375864827819031856911476196248)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [19798018802064361204399836962636310,113277127121055538793767369857340445254305074102813,295005647204103770776093219,748379827674422082724953027351775334196047266757362212,696982703330828645150346840363058431246888,748378000529717472065417192547771598830243320132420137,33264419554140552963861178661978666,748378000529717467412388822650791006107286706153210411,2416716485631858346867571638828,345594626592512786958140572395321495990876226993087762091423398867195376845363,1361291651268710392957114270580118147187254,3783299521305122776637540647481,139582015476439524382179868482713238517459620774460,421299389594304487172913878646067518563081382252057431672092246597,3424324652889391764028655256334901253597065270401209376760672619315782,748377999682169351199478142407318952251342814153687624,748377999682169351199478142407319247651449572639261258,748377999682169349869925568633115657087123852598329932,766339125169304541208020485098465876804023662784692816,3909388382436475474,3909388385120830037,3909460959330714199,295005647204097173703246424,3981454775251780186,3981663689977250396,3981659298641625693,3909566506004529758,3909557724138586719,3332927624226423394,166173297274012499140272738101213413989,3333000207026242151,3333035391398330985,3332927621542068844,93547256490393620752932188122371322852042394452593,3332804476239757938,3333035376365945460,3333035373681590902,227305210901750399536611959,3333000191993856633,3333000189309502075,295005647095979992025809532,295005056800169633320157821,91354736289331302685521709757113093459316766818942,93547256490384980527570670928329206386942577099391,91354736360112029333967260265667585450221109920384,766339125169304541208507480835420259394819782201721473,2535567196016494986795332616836,310712679785004512639500937,22433925260088940872331,2684330109825860238,2792559461285118607,3441027209422127761,4629977526081438356,4017487967631131287,93547256490386974612953265964400542224518678725272,4629977527157015195,4305718348078334622,4305718350764524193,4017487970317320868,4017487970315485863,4629977519638987434,4629977526082486957,4629977527156228784,309513052259448694551626417,309513052259448690256659122,309513052187373504032686771,93547256490397608436919545291383772681000921481908,91354736392781130643759947794222883601246959846070,393664356238007,3441027207812301498,3441027207811515069,3441027209423045310,3440890868369670849,3440890868370195139,3440877673156920006,3441027207812039369,3080783218087510731,302259497161586142177215180,229723652836803212342018765,285334240503047353600983758,2337477442784965238618590200531,39192740564,499224186274517,499217473880791,3080783218087445209,3080783214866219740,4233759721898001118,3008725622975840992,3008725635861005027,3008725635860742885,22433961288886496772839,295010370147111172987044584,748377999816022840333247432305673340736239388608578281,766339125169337210309817273522948814692970808051647210,93547256490397608680397616396548757440744167981803,91354736305666850626617118201376140217779521995500,268414002115584923433714413,309517775202462693835424494,93547256490393620752991635844167151805597121921775,93547256490393620752932188125323126220201414771440,4629973128035975923,4629964329795470070,3909460959331107576,3909566512447374074,2900529283440001789,3909388385120895744,3441027206738297602,3441027204590289669,3440890865148445448,3080589700819731210,3188689286016156429,3188867406899856143,3188794839132422930,3441027209422652181,3729294964137345815,3188794843964326682,4305718350762689307,35272498801250775024412,287752387290181791840158493,287750321146750349220463390,287752387290181798282609439,229721881805248148834566944,4305931677227500321,4630226043360199458,4630226034770264867,4630226047117837092,4305687561752757031,4305896475406648105,288967806904016967266976556,4305953672291435309,4305953663701500718,194659489946288528196289330,194659490793035626886120245,309517775202445088764478262,309520136601859309996360503,309520136673969689182356280,309517479982482315373724473,30845982844473566053179,748378000529717467412388921712590812135150117788992316,2900654627765568318,2900637035579523904,2900458905568953155,3333052994590622532,2900529283439936327,2900529274313130826,2900659048629027659,2900637044170572621,2900654636356617039,3441156977833558864,4017564950893380433,3441156982128526162,3188794843964261204,3188920188289827670,3188867411731694424,3188867424616596314,3188867424617251676,4630221632965198685,4630212836872176478,4305962459794522975,3188867424616661856,3188920183457989474,29517979400753062626148,2792359320372527975,4017564951967122280,4017551756753847145,230923574609438721526711150,230923574609438719379227507,4197796888599217013,4197796888599610231,3909566512447046521,3765451322224034683,3693393751002727292,4197796886451733374,3981615318176514943,3693384928871465857,91354736305666850139720433377164430326632061485954,285334240503034159461450627,285334240394947768404558724,285334240503047360043434885,309521907561374371651928966,309521907705524752689808263,309520136673969680592421768,309520136673916904034288521,309519841453954130643534730,287759176700890805498823563,295012731618552189046375308,3675247370293920654,3675253993134015375,3675377153470546832,229720405633275511835411347,748377999682169351199478082971689956717714068899251093,91354736305666850626617106108575917007756408275862,227304030166014491901707159,285332469507516692287603608,3332927624226489242,3333000207026635676,223676071791196135663322015,4197832090420265888,4630177654647833505,3675377153470022562,262366420385347147490050981,262366420385294368247563176,3909460959330780074,3909335605878342573,310712384565024142766687154,310712679784986916157440951,230914424916282972291711932,4629964329794421694,4269685155697148864,4197618765568099267,4197618765568033734,4629973125887443913,4629977527156753356,4629946733313409999,4629977523935003602,4629977523933955029,4629977526083011544,11151701207193275539121607722776471825779672026,4197618762883679197,11151701219157057885821118211469120521853617121,265991427100947728428844002,3440890867295929316,230923574609438721527235561,3440890867296453612,3441027209422914541,3440868874915890160,230923574501343532229313525,3440890868370457591,3440877673156396026,4630120480041354235,3441027206737773565,27302334280351075648510,2900663447751508991]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1209441923341955836010944602061978405366192625174026880739047666420323344998061013312016023455417782430918691532218722595106115462403145814109758800627555489663275584555660786187844743438474140639085218029831374739406454853800700741337455259520012697419815288491199951140727486519956428855425691535370549907007907312347098176588654957761890307147190029547870605698078891466141886632215131183650241064675564708925363753016545478675788129704179667615073714998837157800647380315120844811926302524439180431908340473259763052504505039792636784391393093468690470530927307142483759576054142671343839474406752598743737159959984064040421048606396434728565022864425340236470793745514885800873418819326326037950207082847232611442405290083573280964337399765733686580000085548764785969804090436676563168377678324628057043677572249003975466270361765833925183462433570473561510195582295935426544791588815897369641095020410315585807710065219466052014615492405839992282062160319938036714267396179778529742706642123218874173147838455937949972959632554277283088651110712883660017791228601898940745915231097470100860256730804262974420416826318539952224427552658231511736382668137005376584234340576077399590778123704343970122253991563754028329079594873552845965246097656509806332753352343188046659227885101222506000733025164778064472259387653646029199040920134328913538898306029510299012828571686358716514106514545423741450402334651444564335417106217375314256057787798258133701109636558006746641905742096099409437794919121852828276894654529737956217922481621894837593140760525394227906005970502699087251164938718045229911135897453496800161779019032622039577460393240261363933947778192911938394685004943727737815923505867222493557436579965216167014455536281576569383063288008855837111083141215790675426194401879546115871036836929256417161301634942498228000965926528369363797195445831147251091585780264598864032438930642451537899636915328583810308398388281901297661717037658026831731244907672859422717195608343146181092975551224719447519404970904698189509274084443938011588855967880370236274237122713086806135935183966568676349952000523962961483207216029100649014854497558359011814193163147261054901938159360961009624994775077571254670402949207995089956299978383592460156234470616890375125429640292327614160213778609457714533711044106776744205314245010704877630991203809213220951611261095971515869533218399442345903234196620639646830053458326728463597798324148013758490743831718842853223748618224377167921353812104264787798328507849798892462608039830347242066989507856756814034114840124784519245421067992114152780591604997192226248081796176922737712376860391399693340628275465151339110988520613121711414778752715377922404807107223143003493577401311746351144504932836409558060686413380299384802306424138753737805581733303908987362746455153994493482268106721053855721165032301307478796007442269288286888040053547126623320284875437879856340314951717791287227002083483655188720675266737701558518786062526279236646017236620364281783308219560996148031462100787856987246321666626163888150676255619233314900984282432221593324365340111646176776239869524813442565717035955153126338875707760716826716586051883574624587074881521345585139050631319415423515463712251223978244214711047458868676203429407989310720732608669284709462259663165756713564823275029517301593945780761137694602801194549714311862009071655575600287993950001340131366773964168269508342094739015816520566572367277564227145919238636294201159057216569447241833116072729253525022601550002814031661076825000136688388950523095735049744393524264655013759585808096234152237034714917906178431629207069910640678990273980460812055671657125346756804797157293953021)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2900654636355437568,2900637044169393154,2900637035579458564,3981454775249945606,3693261768534934536,265987294922175630145373193,265991427100947726281360394,3981663682459223052,3981663689975415822,3945494137751356432,3981393199377564690,3981454772028720149,3008628865952597016,499217473946649,4305940475467219994,4305953677122946075,499205662721053,4197601170697634848,4197796886451799073,4197796883767378979,4630221644776752164,3981632903652066342,3981663689977644072,3981509762910929961,3981632903651673133,4630190850398176302,4017421996933465137,4017666099254412339,4017692487531316277,4017564948745897014,4017692487533151288,4017692476793898042,4017692487533478972,4017666088514831422,4630212839019922495,310712679712929322119513156,310712679785004508343485513,4629977527155180620,4629973121592476750,4629973128034927697,4630212847609857106,4629973125888492629,4629973128036500568,3711280565896332378,4630212845462111323,3765464516363568221,3765460118317057119,3765328176921724001,252695900209068110097990754,4305962468384457827,4197726519855039589,4197726519855105127,4197726519855432809,4197726517707555947,4305962474826908780,4630221647997584493,309512757039468324679861358,309513052259431098070615151,229723652944902799149253744,3711405951026447473,3711405951025923186,2720363305428272245,1361291651268710392959180684304527040070774,4305878894226130039,4269658764196856954,4269929250499740796,4269929250501969022,2612397857966015616,2612402256549463170,4269863279802074244,4269863273359623302,4269863276580848776,4269863279804302474,499223112533131,302259497341677324943705228,6130712573396331314121135381740012234872326311455265080464,30506952683683298844723240940553362,1881896164923706841170562729110,32911261507815740490904,25476301080086993326602535302841497,2535603467923424584672305104026,32026574447594496017564,3109936302112919674937719309469,25476598186909184560250471853769887,25476598186909184488190675033965728,411425156679009209370600446132433973898031661147313270682946094244,25152079633250167951996918132884646,50222797458137449100318440213838962468690235622336625272046762,6130712580338865624651843309512953251188901559181726336171,273242325795597270055011501,766339125169233756492552356121833106376496633737790639,42186924956182477461860321593267295767553304317635570270024512409173640370,766339125169233756492390057206741462689069928850015413,309521907705489559727785142,766339125169233756492389859114571560868098044631598267,3332804476239758526,93547256490384980040594770031451652013271079863489,91354736289327313216543631586869690653298907890886,302259497341677324943705288,30993413601521029469472809687663818,4017692487533479116,93547256490384980040594770031451652013271079863503,91354736289327313216345539407818284695630132987090,32026574447600938796244,6277850113386362933185659348677261908108533626897790813399,32026574447600938468569,3981663689977644251,6130712573396331314121135381740001352620587671802036339935,93547256490397608436919545291383772681000921482465,5149761238582083345198389999635960154606375642803486026515947747689699,27586226269962689858565979924743397,233961733657476848923948129604219094247,190097696554569052744184814922351068393,93547256490384980040594770031451652013278596056300,22433925260088940872942,3981663689977644272,766339125169233756492390057206741462689105118053942516,91354736289327313378842546678514566990730519790839,2476175084216883655499779556603,162181069620806584761092663072309298430,748377999682169351199478142390391333292467576248419586,748377999682169351199478142407319985521212521021326596,766339125169233756492390057222460155413907022011843846,29517817290944800507144,766339125169233756492389859114570675208209722847937805,748377999682169349868302698542070598352626051039511826,2535603467923352458891363239190,50222797401262746125280341047214170311254270697079498676618523,295005647204097173703247132,295005647204097173703247133,748377999682169349869925429959647132381535362971485476,1881896163742899047671037576488,2535523666421118062492677784880,91354736392787776783738869952489136450310688621873,50222797401262746214614015528892974143858678626689515603510579,748377999682202031598982312239872645012509631824151866,20284271641983518705514364271543615,18376625373795758843743072913312354685219161426,42186844066464426763859223103917513056053517471922515635606910946713945428,674708497517078870742470464515823903118850697747710063910943933782,91354736289327314920305652374868705783093747172696,29517817290953390507354,34387469458657462338908,2535588959633159713592530453853,766339125169233756492389859114569493733872484161832293,229723061964424339798050150,1881896164923742905151954240874,206045836355585378224356339145839986027,6130712579608114805986393391874240713095708148475969029487,2476107379353867178169757156722,2476144861072222009266252170612,1862171343747461118648444225442476274468215,1763032157536474446264265852280,2476107378171798227236154656124,6277850113386942801576105355627483102117050243425356105086,91352238420720894773425918459903576767573617689988,1862067360679286979201206207879,930964861493596565605001497168629137781083881967732104,158852969029199059879975741917513631114,170160575613172756316586207272130987405,309520136673901510871500174,19797929663123696977594531801908625,113276769737390194680819037449463203127264531694995,295005647204066382545831316,29517817290953391621526,2416686261895387410302692640153,42186844066464426763859216527160145066989979897245177278989766298888193435,139581792447172245314398615415157402949422311949728,421299389471630009537797499978052249903128035250485295149422888355,3370394883514296302636658896563207486397014309247149659538405398398376,111949759913,9318321266464286428168618227732786064931295737955185477035,4179203158564733899324237940348874915141643650927326647313290982147501,2416732204175910064960669369775,166173297274012499140272738101213414833,2416686261010268033105864050098,19428586286030726559571257180530505465386036503128186979079276535018740871034951353781,25151841972933319627368716083611065,25962752079892577376419072032884154,3723985993964872083059496469950,25237776137969133471168,4089589551531869634,2052664329748755115206653801986368585319883,9318321266464286428168618227732786064931295744545812792782,51428148128862181676418115187446327517192673877012279063102933,4129919095638980551557562418647,15178909146008766469370308673773001303668036826722601711539668568278117077539523380707,295005646843738806046836197,573443013727091742052869203310576493575029807742751155091450603237538810324110045025090372745820732638718,1897325772972024878448761046816766540753982606895702039262859211943875008596526591]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 7304891111336429308103039317495882105880159713751639863182525585122630285831264844012975463960547077608028762424326919196623214016895129273985741999410814032541925128926630157890645727777866268260025078555060096055776953321828896108073927173380922235456997455564619104046237969411454720869154714638681898524628913076338520917900427452080673854093546818404154427810032421134128702415501595056675883734415314709955224113021804470836047070360624929016071657202663980851763604267727123452152898957842342101553837483253427358375009617288829269942398115614984623945300644013264290030554095977846068442547972775341042117283448593105668298841112275498026498697502538417724636428036769229038520293654222596554761496055947419742541349346551932951655454287081656711054851827293223866262410104273563209613222218758009803499105169971333071727117754802493550303720812621503412817771072667718219868151014132251023900397885379133580580863647976655847420945168769765642948342388417706359031508884385023973862675809202387481069539752729914888546880151413525020372451731526718286431862506339562252645858302088061004998756039066085822121389478680233980414458743938639423690820186491038459281309573726766433540977411086389098364507259974543718704380540812409421725893105631454792460257878683982309446507267266405491699045452992269701456810784691099580521174051839161773074998100808958392997840736367080613120977673988609852115876103844257360748268522325821479925321291132307439102274829758519928321396911195354504611164480095721276879462779360414589339023807715203744887815519653451661822179767402812438108590451842383731232189521939178236864230940821762288543608541537097246870742519914980796193329350614657462848738242011228661927055827402242901284394806446133603247784203693153678817719095202969555518871994781293943291477849899712820501176335942233960361728837174828555122147421121242174198141031131222184189450824209267985022878387511173666956110868350244967536602924255006080865158059149152538955612428383355680752953167727093668749343738213958198277513431215184480284555489317454808378464204030067384018589080541859020181247559628789252350649272490305381486674414030004040968991782634207692934476710345084737430074254882433549981711525025029088363023719790679456944235467765620893618490886844723989305612097239152770682195540580398757431371398268153804527113654700985353886592085220326790267900445901846672999274189276854479314689448042023158579906949361907235191906960048153151911471879632019175694775583996492938428303627266512310783006511190652982621938939953609869113521738082448987504345593439113088877843775655659539868414894634956508555038476547650220038747558523336179260116978609904886183916279777280284119392519636796367643809774194833116881122651349638446874149294607295890681693188299617505034438655856352973716590484318359040211732294066262364831622393178370864465842441363813857563987647729871261404791864157213220710971346871162907707157798649739738503619060199062599424248342884528103567165170091776008906773410529331153441622664033762039590430329286707293091175015003226767334093975288441726466673540951385072348555961055804583941981079790341115197731575023238688108052885697436214893969527983310886074948256121543709103028350750983320300416831735238250459140715458277271946382456605548732460933606126563100465321763528435763622448137567710828912958846109832935134405043922614588157174776267282828775054915297346393923872926000753770453810175379203779058627322669898681153530401394429)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5575828793952338749215623386406777285230937673,3119722547176363657377157432909,2535565978825056846473212085849,91354736305666850139621369157735821634346105325146,11151701207193275539104680104664526211669182154,11419342833298947758859244869866539020654888671,748377999682169351199478082969269447017749227250632476,11151701219158356049194034657054324490875062055,25475320552990240451914939197474601,206049730578229280672846980363557881645,1361291651268710392957114270588930346338112,267190907484909716280067951,309520136601788924071298928,6130712573396331314121135381720205194096042181270164883324,3723878398533872699535383086974,766339125169233756492552356097651933292751883893098367,295005647204066382545831808,343358694969481071651866500,19797493848987190646359270996199302,91354736289331302685422645537684484780224950192007,344690000895310052478531090944160983728420066627049084809846324572343127066512,4139814153767620153341456893841,11151701207193275539120398796956773620836157331,5068891272813791911406936723084427483281976255815726995995907832367003,91354736289327313216345544255623293876220089485212,154865366161579200798224777933210765215,146231307326088609593272091563533420449,262367748839148635733116834,2535486183817751905401205376938,34387469458659610216364,15543204031986486285419415923231961255107320878108820838572033366766897155595082287025,374782205260624452956702642,91354736289327313216553535107185324935919842248627,6130712573396331330470641190426049014119364244643897591733,281703477538549664532285371,6130712580338865624651843147075392505169787737680081733599,28272923431334650168390755285567111423643357070206142452004680028172830701,38483109219961532265487878756708414948208407078355725619377313128376890475320992487816028982639647187454486104063]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 901637105775382426578354681483413176623728249755243388667809009121084686463606490492916766108871516412598377737112156409812489432377336169134500029036205893035666934429557838347267502646976544142819937817834572864530880680256788549712936307218147898753560820822488129530010935127780496243648728810689484805507606472621314012484511370555392917239187794820512720394167136248495144770452041165907897887005963321915870202430513054280439369155530417243834891145246733228047026929783159935266444123881305071192263882192141904222095829608906547403684661089478595506282721240449620310341697547687602727593931117784824405700127172509602550752472885307191282779612950097250857544721836551820120930923469180073247355376103855165984947015378609985681127751367316484644958308226688154514037948427556119713813019947220430787329619475435611428784666723348138118260812956332961580790511085073264368955515960522403367483422883122202670230365905316997743562681788719509961555223200149504417537979194457514395865693576883258188173244513784067989899262980419300872568458602819826426296790690514552559655435091236329141592490087392468916514764224372933349220123464358349603204561131806666756596896638975538969468999340914706775323205474241064661041818708188060079280780442205695066684579680336842227710545224154521300243911499023277700955301684935647059387537956308049122983884894610454603763027871725948798122702895864354578648887263335765171905190026110568235598547283553495540448896876678222769147773204985774690633253631351032875655035036925430986138397984782054416781338858140534303843706122520046845525963878056373033556997292459698575619692063952215307965191951936808400937527339717975227876695082312902250681809915407822073649045665135589311446027943409126536158236654231654356535162047415746141778161778601015984884779876979506783400343462502795901882885372715476849795999279137790871332185874380967824356765695455837109087233318542287465223622780284469795570743709793974315563952049795645409022161706033847126429310561591912241018229238906348498740597545936949559609859002068486093022585950994808328542615129257079216484840712028909051495746788516500718952172711162706650936820582897479334396096980386455207024211326386956597391164495091475899106875659200469203133728435927318480387440062877457836660014970798363297352908178338372884381603266848427655506083545925540173344906837309615949667709003918968058063158680709510783660040691274599494814897498119913456590796059775233936642759959768295592544441000014199276841309750077861658808037318396620646438632630986161603842358192300454036151589999062376573164364156792457307485858905272494235711477267879035646547416290800789226802244280730341622415683774298429046997516346794216292886459263149926714388827075407231086710476807503646679487495924936654113735055245953242638032567378545600431188389010743410455480641576829206061194658586894778791720867359266504713145469392968004900684161467340989028957478128508988304877546576090665)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421299389471630009537886724736916638193093494815640081158150703234,29046718226213709979128291342665912,748377999682169349869925429959646246793678238894409916,91354736289327313216345539417411798706205805398261,6277850113386362933185659348637626065891068126440107690230,748377999682169349869925568633115657014863947883071757,766339125169337208315244895190958360874339932653111571,2476109802223597300208262072596,19797929631686312068552430937884950,91354736289327313216345539417411798706203121043736,1897363773435904311345406790188269513978390076175161746920752662823836384673548581,237951202477067261623241014717791848770,116932887617129755614160934957868401978424217520452,51428148128861085148667813078236894310677996908473699120433478,231611788749493455385200059884849892721378938260772847477833542867577358993744,6130712573396331379471302027041187752698598508334490995121,748377999682169349868302658907437455001286338061945285,280462239045056499258327970397067459488137181804115965383168696708455869270473,170160494612290982733039075445945354700,19797612675508432251159261955672538,70000367886597930625179294256265026381302827076482850362835418206925655689961424761437492293966318068,22524714833015482522483456893145629468785207933682430792882925225148267984133365058047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1009261517928828294075436422328683214850148230481911346094085521590677053532936872124153759420543461179936197607233179022355472669754786973596209913533302120282864592164622204931302345685945775172469055013866842997101536052685030704131971066146217902290987000016108730878674433384087827978077795844736474308487299507559028936196371094849314780190412324944016440825537367681610154820708135218440355391234498530392900209178591388132247406705572975293943452480095042378021752007250197469438869580735007191691206214891270596742145278714608731585812560837197902219341414648111275833731508584387697412872561725933997742711359455156936781887709131872421109377214474124736698221997651094197405861293111521902507454536914873236545134392522288906382698082989801494911223887806691378346707073761885513745481273246268887584336681114461686335137802934708906154147378271713645626836358201044119017952685924288974399570156998738722776100162314523420904647288275538301289211655463397570093735186476125797617909028313641886248511622169322342373917338072797527933394736442924143391569020083111647562631800637176535082145397235654687860256892031720318952314301727042013887695691033295232779276272361139111653695126356184128017047763211328103113717531220560938317649783433784906955091043641874116717326987754352657372046991129461468950968398766135610632983130682488053523505720815494867432155432013868390994107690812790182344484108349128861932200306937004420156086726354706451095329958883805770794753450784141621754673944945461081452688160158708507048839697969973201275827044118435994026848220342581095415365282794942718649044357092372778412072143077698984784733919551485797762465770457716126928215755969653231285785559043384867772681107284989195352073304899418865862406041753554681663867889181475612368507368556777155692760756450714676430162087869852538725112424849747685869185239112357940986804352077086902033577834820121948212677622220527667598361150372933251726909875295429904474421094187138408694023846673178900683858684283028065986999547406562825337208697064694267060625536526549667300203070152061162919654551250743385655460363627778360708519573368816348742638789453254116151882850541814709141901369406052076638870462769896814950204115276228187029054558707114036641258344598320744787020338550268231481231097972473676565612731586710381897056295182019029340567209070023020698554751023111858986371235993836299348710075215329137249589993915075834436734338357866476353503360331074002955331818158166410396353242677382895857545361002116080839408578141492036463523742408730791862526039859450717059888404949747728822079122139563221146701595023480778604368087381634331639986917077876161378944423268152419306475810095285281873159553805043167401498490485727065319315284706162756716647973531660607576196092321053430040225434356434640171941602371671430960577007021008322766987179927615269799802034964934625569)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766339125169233756492552356097651933292716686098516562,262363025607921848188029622,302259497341677324943641297,3370394880500895057987965369205667483703099128657548084034493355870931,1361291651268710392957114270588931420080864,170160980974138560686448603295244765922,2535586537648440792181858519779,32616077573839368637156,4159633293247806316026236193510,2535603467923352458891365468910,20771366469761225126838818269317871,11151701207193275539104680104574425616518630129,20771168365507377988292199976946418,748377999816022836344589790225730422489623725298305780,50222797401262746125280341046808403279356351377662682586041078,4745371912807984290744173524574088741131018463726455226763484884617978,3370394880500895057987965369183889416845023837694292667715550108994300,295005647204066382545832703,84415876716961412427884176111985216256,4314002891900413511564077907238782007363850546465181518379298126318345,421299389471686882778869258633742570861270954812444602047046536063,84413847951072157462176172469394295691,295005647204066382545832844,2476175091301586310111392451469,3370394880902850314268785210433076918042684919411115765723327909317534,748377999682169349868302658901390906414934040536665002,1251230292396331403082335598173848337983588781770034097,14006555869632711227569907245027196160460475314,27610274862710645217168682401712796930048162046038694293211554313835400138,10250078555310746854050493220240169212277734684981689207756,1747775317402302949560148850773945526766551,748377999682169351199477944298221431867975203066366937,25962752021863400093087530717989850,748377999682169349868302658903808758792780028201880540,30507051718885703715301507660008415,766339125169233756492552356097651933292751870471130080,50222797458137449100318440213838942639885253260548565210975203,2416686261010267953937804839908,12750508979918492631233680564165879059378025439534391466465574155491657441380264695007511419833343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 6635601449844014633865136517507072882604832448909831740473169506307513421973711881930692878174340608053926467491129861514082586464449335146112292039065420132622443957621410496536306019041377502461593216019139925455127115801373981778574881292050062278646692272878093010937148383213969128140115237434732243729500964894459064666331371862209982774569115210014791170083704052324672940188885490634961480830108358386114573384791570860287763449352549636002853000309255238555153175159418858634969286159663408912596659309428133678887730766491021676456316173050387473851728627367013183874048602300862630800229354805142854558265929422057120674052410639620318569622421301288209651275348531245086984326584051906575285020505904580190782315034768076825477748422269291323754456001063477185462035886550690094547510256216226917823204841453071639413989641243454184213124189909144186035630667472788393661499085562742950566406408565935585482383549010661776415661947307102768068860472198887801759432927853962225803980575342870981202548166834790588836992327199860493529081307177094932997125101841248541469311803479870743322303420514223590921316751796956918745467784267946717005738266278049836128505075989850354569429623319359353784675373590965758121560590039012381516133216127827286806785136160699513498625939701026721120743007587104525083766291972670566273233837975389440217513928289258443202581216447838876547605831825037492779999306745396640571116914790269170577828253740422922323830899976024590150148889746540327073704777952058769069348355605297218601967570345126012967674833029596650329094300037333905970302894455649953384160518705719419339576063879314450157127398079375698188032512773216656052808762809055165434355372939652591602579780964173297412962294917119882009238520051093660058255136007206494617973184949050159104912426632772858418330235286794672792432946805503037788085837452154473293666375470740659876148207599486870502772142529813452110413953487964681843943953712662576998767306725472384681097896093431006378681056717838928207221379233513456721258828969847393953325189843816468124514262434334989507122812846061621356268751185326244739667371005495472510462508063906235869508525560646060903883752206954464079959209517351991353183806967696981669550727149319035647471928356323126225519878772526922251780628444624065167875212550646629768379713521255026099607138948793432831054063669027618252162520923763077248146982204905820360358389376995359764874997320820014018626313885837218357407713506143260654426026239232740589509788627588189471992970267904381734191486546781938555863414520172201615097421032301027714768919482639962272060264373584404877309564304086798237590668535187727440519788716010351085662477695266198833679746026669921907746634831388333364629309393078390255777689489652522031063775668401137840331497163561639545712770551677140965791241788429997502953938684494533798142708805926465996221042386214816741588186331784442325806629357)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1852894180653718063716650857262809010665496937034020690966312430434818436696558615,44215152809978762990677700075650505004337710255136,295012731618481815470361633,35450739631996836507322894074024019284965668659301260220976537060727245893,748377999682169349868302658896555203947220224525880391,411425156311144416258296553859443259635155345305438806154317286473,309517479838261557001702474,2831111181045568186411235240055121342456733593126094153970852029055475679516118115,748377999682169351199477944298215527864939734698511462,411425156311144416258296553859443503024054871170772971956613368960,6130712580338865624651843634051335714597413482712957668482,6130712578511988610669945178974123738118896370561405897863,2416724952245134482810535300233,748377999816022836343940753118413569126188772721577098,166173297274012499140272738101213416588,748377999682169349868302658905013847095141180397735055,91354736289327313216543631586870987716382017866898,4305881101839355027,2060145019929569766572106337428,3070322220855733392577748814997,50222797401262746125280341047214209873345224169760315426131096,25962752021863695313032711385402521,411425156311144416258296553860105844787903781571674644453203561642,748377999682169349868302658902600571131229100895259820,411425156311144416258296553860103167509836099551178683416033807565,748377999682169349868302658901392235481332831584144593,51428148128861085148656921385094296296953025399530718041099474,2476107382894056614918649957615,295005647095979967598185712,27610274861063332315037412304622063715608071028249912842451287407474920724,116931282382737902494978272285036531909612973083927,91354736392787776783738869952193664189188256976152,13684710035633837188925064209142875544358982018816075672531961398601378795771435946845409630965048,766339125169233756492389859114571560651903270674451770,766339125169233756492389859114571560651898871016803644,115098963622114290957009255160314224250896265268551,696982703330798934585419080196375429762378,696982703006072368314323423970137694260555,159655937796669427390255668458952211129576760717591339319905172002762686538561231675936107,6130712573396331314134430258242483462266341926216106200428,262366272811394557813640557,295005647204066382545833326,19489294688912780781771930995366871144790411982675705366342022047234461833422831570304,411425156311144416258296553860108198181289045493811619111625477508,5709682303023148663088691133232748903168724358,295005647204066382545833353,89162127059518079595422930888229362955247265205648,15543204031988363681781708880423769031444895048513954751648686512810882516824081714581,3370394880500895057987965369183889416844865381369264139040363021618583,20771247559810670703081429056572826,1897363773436079550998743759817354618096300665101801117144615052833333293950324128,28383351372886915020334502871444645659587356114232441637025544154827967936,766339125169233756492389859114571560651912066767474114,295005646843743227984104899,1328619227699977012679094658399087904935366,5709682303023148643280441136107166716980022727,4327482865233988831460314218042300865932954955164377918162458556124628,1852894180653718063716650857262807914539258050483838554667800253555702396416380379,51428148128861085148656910750215525875995926117835869804711389,84415876716961412427884176114132700638,15178909143291465006224502646594464034993400794727334908455897137341547894990504349169,4715993157380189304124952363367621184651134786411044422402957597479538156203019557843760607901891477862501887]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 114598982988238494883996497169037735711484657652178163303495522210453050603064503248974556988663360230483587051816624719104937045305359831544480774678893345635009286187412217428669201463151910534340473386149281922433671590648267839793774277726077648999182255276752920803683905017126191451239285574678467594114485035673777268200076781991178493384516742719340040360380799936465559275514398223241946203887242145719152213371644172604563144568374012053796287269987164814111026961559429074816463749420933781872367401621754506795219042172054820883385333579674136337829746762102554601710348651493504042687311228328083863766318637490975068679377329998813809304285605764288896802335145094896545195311120312095339377361985071888562416401221969306062882286013892489526677487088945523983716489417421744384543472702637088215515849749481872603638720435572977107733704176068094084831814443755902705855296936261377658231568468119005334651648027146704817890869749229407809853818694130861858705058526540469299026885375373618879774019155743017646117134032265136329086177634695588851956017830321392604804963617776160042589690756195484061049986429366626569761667662156255901343611281521154104073145211640680004556223118592979529684671100307468341054846513728180787793232031272478805841373603772475142735809245821329289552227724161178672655382014780368186290430529330604436504165840718077190226062738904176116109281269860178563970698994038820884789689560484858572431170525977148782580392441368943887721980172546155285933090649694262481092439890835086355465919716340533246031911277260771602887360256197943878542597764644145054626002439406296960258550133595204145497072350677693637968165896321943652778114402403973798246806221557882221678946073753428115294652251843644981072342437742582823352967316880345964968701453829253277902623927670927737098018102442572960691930756963338490349333042659234858471962958259391029546729424122323474481198999232006776357673808051293700179734976992623713962452352815984382527003974905400426884276173776887214323455780471586136487734054223359653876808334116947054171084707743089232892019263735301292283942137803914678366360822965315010386102442438005925611220472975008917111617276422400170060536690674107362139124778976330607371132556892682150701966308014799339643037170353594243037321522065517263259964467967041524299966096717121274466937469136536613373685738899129287456683263323290350791123497632124728073370341361504691432994120459803031386584946013210628562809628071854560642487908932657439029979982062370464202382271364057647302391667482493890932583730997478947630622655323283770840595273021874946928040504705524054428460640926623423362005474227426614384396665903514241588563177221562473265083835526282795805113901628867163986162377916432647757288667435131337939975429091577817432072664783267037458667448425506852257696230723952202470501562278886787816518776512442446859677410774134976070880744361243857220245079990151093325161616109)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [91354736392787776783738869953227006213259070688793,16552308322073739513548983977791004,766339125169233756492389859114571560868084848880733816,11151701207193275539104680104574293670022303524,3370394880500895057987965369183889416844954548115369178225250382401360,11151701207193275539104680104628495197104689064,766339125169233756492389859114571560652008832917721002,11151701207193275539104680104574445404506476520,11151701207193275539104680104574309065064632308,24892742728304410823997529903909837756219836965934616473192308277039378684135066292220,1897363773436025631105409458591646465464942712477561313214821041739207257990615039]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 34795353220522422213262169085145981104185672727529489830409011508829743396406764806561505758970910598090773723767913441493962901753226696574588223799431334473616474006970783476236975495680740074444335304766341312738098014048762780027173080832186350774323214670373044968786515802785122638810304400320160231962227421468866346500010060329691814429803367008142560415246143418697133428251708304111055999643998476521990496371629870830119875454560643649919042753042037662601819496979581161515090159056596344814261573079093922303351812550669230122601269102833450695280678797318497601160335002754679229139771557355129480764762099244959851171218824790694148179202794118278779099966395287148675547419168404285165862673836436135613390187696314417861823555398445002225127563593343496348247515103110062540369246196245039873193409633935426410352058385290999991701302626443696039467445251457805411458130496710302901311076978596149380987840997759079894257455359429327290018220673293033955668208640520773425951483138058516961013455131158662140054457192841733993294330524707074692105337122859145734366299385370787747292472862262920065780211372138084892890169958446487124099696552772738590150934593632992137864440997613944297897160012085034180610623183345355465226325310438839168380064714117828437793281365426631057952608293890939268853539764457725485190893713607944791235806753786354802597591800391417201710386150491587708953121597724694631205892938022349768999076781854782943012734033143691432301464728480391757579875758082428793505430656697442836820471793013654999780057872016099397393943489108725727489817412793664927636424232184645187715989647731961227800774927685356018137627221097911142204592724531301091997767822782858907831514756101415282668691327012396994306178995009532415572980011613788326051889385026485275451865525484208338164526127555808422955726942980829375761692385368507412253427195210592246635976251844773767686565176215583778198379104482604119680486889739572856148112664600254425806974863233152604281095047064730963634517515423912873275000992347184167753534874243231533201304545583440035180840628952182545705902944790963379505944290988196946429360734080275494086128865841710402755400367751330286799077838830258588105276939637496849502403771962708908967317851067861844726095390904957262449963936339029472702524346131402077264596242822330497725579622917509048761268128992943672019909166562411753663517905551880933824747331240975261802751033555787473304144041583316754766213559350034521150191512425994771141110291307587019144696768203931653065498804151342924174776820597344110972151424306543852469031973951673494156734671430992113466292327344277231241307177730691778701278325335489023331508660179809280202691541354973787890742220858951555000467207913395467881029505590359174450326816193333690690637583187679190272)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1361291651268710392957114270577916707786809,229718043531108428878303292,103972638541730896039989309,748377999682169349868302658874790701442630469133750337,748377999682169349868302698542069712890896114471555138,421299389471686888990652750499000580995495814228315817940065341508,6130712573396331314121135381690483751787870890485278527560,295012731618618142563160137,4327482865233988831460314218020510166297217642872030402338004927467601,25962752060549764298613802255962194,2297541233840055602755934539121260430079521913704867330524299868142056306652368987,19148615211293549466819569906536577,748378000440443701902635704098333012467168362066006148,295005646843743227984105605,91354736289327313216345539416672721846606765117577,1328619227700333568426842578364360375816359,2337458098200855847502739820716,2416686258943908358509164384502,19797493833268497939582762273886455,2476109802223597300208262074625,2476107378171798227235617329411,75532218792745939281786348781472884387059172158194439687917830,287750321146486438779932936,91354736289327313216345539417116632806428010762603,2416686261010268033105864053100,2416686258943908437677223596398,748377999682169349868302658905018864627552425340457328,91354736289327313216345539417116632753642594259313,4179203158564733899324237940348874915141643650927326701358686339223924,3370394880500895057987965369216556523825975690300313809722077183136141,25962752079897299832980531294294415,1020149643147435606572920230289,91354736392787776783738869952193664189187719909778,4826241878576275685628625446191614497989857703465000743752438480785817,295012731618481815470363034,11151701215833987896358828529209602871152759195,1644182657553036465352971014559,1644182657553036465352971014563,1862067360679287040774394761637,422944894028951215579952360258286375120146213367690474962642686445,2379064293080173412236021773085783744045235243574401198707076022569639843655012846,4216725177639447402258558547000269159775407941002628207602117241636865010477170769495437752519305355449723289884190265855]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 121860023977687086447859633664745848536233399145174268691348059302421267208127938033699512965006525204974159825625612501717593474062703417965856069267831371391655284103999473181723900310923901659901285521586424923093243459642785954274048041209460255894332870677430309160517599055867564603427971095148736701474747043480227181347000870973381767152943246256179245915895294129460714187996213418987889355426437293503644672581978529438781845569574907719990275661962856718071168409237294210698615774955888718401392493557884782157150480695408731730965571830071174078285614305671841364510288129208662158159378050680290058662852142067678596737681781662542148080961412133780918357831347293364591874262455725098468651153738652706287522053290628372333264771528829661827264952003979247965246941874805904169125561614920064755358396347823878465144707822006883334818029910831790926572315923588250542242905591587739278513960783631198395825348479520842416537858518138086389004783579613451726147371128457650328884644273099346749767389255420706187443645265733169644419142537052464136432649612351044827479354627338572540658106541929426875649249135919641513929921967961579199345573959348020799564350464714654849016709449446060424131126065474339207723669459151015324834809798041701528842304308686877276296903730722670791748001584391934802909110823828230053056699262134533798055185946109397767517992610277812079739670188233418751202284081216791040174188539476646826964900880504050032519032541774358800903022929448405682364640194060454315413071740740176763324657552111036348575170940229439819086420779765863794923940236434444331204011496532882747535075272564691543966852074591249447926673638829005142591628354683417933769297245416686417898120952435768247141167357277831542319686313207378915924241287730466600971998688511009842633191497864205907541312162822563410052023146894412107543952583010735491233533570103968723957030861860830836003141916670975684479036079690061274850297136932498997625366132856052889223012405920622998810314414812568234020071106259336276935618738294553012375881410869895181497638240591747133738801635026139349365176031372067295757537164846015797653594333898254377866800296824848968229049913351087243105519220912468722126314234778381167876148237096729027948824958669792104402663251959917459998146909415888882706734452496151807389462605084462167089921460069657136038895882283405238458497091283914942102753327122010902553688400055014518506510999577043509967807621090162254240967840635797021780327238171885994811479026309645870443564139942918746126018488792562375966913578553274805600281496301522116174146076970505962824880000542415050877402573628930699082043838752780100271121659136623357346570725187562262120172449175878930521435974784387868912680004072105968643060216517252084934184345318719583098444496483269742218253888529053555549631096356755225239838292726814215446576467435745477367014646526208443625376692377004)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [198285382051460286934045216,31073919300012798323253779356963503,27610274861063332315037412304622041935542827382616498968147209492477924056,2416686258943908437674539242216,42186844066464426763859223103917513056053517471922516521645101635585331951,75109252228188723651690083224048456438,50222797401262746125389243369303494797291627008493051022594833,11151701207193275539104680104574443221589578516,2476107378171690132048467415906,2476107378171690132049004745571,11151701207193275539104680104628495209184515061,766339125169233756492389859131499472740864344535815159,5068891272813791911406936633859668617676553535155338337485107611259903]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 47083539386183919379125865547052126467273856597214842279505118097161787878024519446765449769514621881928375924812371642046011246961989353109880285284878776799404205304639387737988106174406928733915345311560816784663996494416602311681550604476146488807571347424341830082725590206601929534067908489908645568595032258534923968767437064491678427546837707643532999719860370928938838702231110887725934972010846677028243519553707262001232653866282787656709478737676520213013688648561900900690908290696750517189991523600561025556645167885656100979881373113898282903214359533622611052777451594851295307285687415096520687871956621232434936258279614072545817308368037948463232603283463411401218516060337519623945135257388805760767863687647703624766947324505584737164406886295363739657447679349220862784527798906355737434330790212686011825427030052278835255962296057735087857771649581841955894307490330413886575554471081453625093448520929822701705902402877598133383293765387543167980301393357187444345017353343206289314699994275523022818629505273130590513234533183099983392834985638675985987051729199491219633553449260064891469365591682875119485573921016868772294360918738106247437449382302518948966342146086131992745893868110585494389593682468288413439924493665399425461845617550214867806014725907912011734241459286643470761021297256466727107400691476001208554274529851719654228554028633766085333841209611749578000335509512685299524068922748755456683505116171666257578336145048809453375658855940292780988169350509528531912014789843327212573385649606705497352682659973550895955230145695260664380002535838160317110097428027003167021981259142907664194288113213516645579524803752805971592564608115464135730513721976871481924173912366979064386751908531226491619850992329950927525395765011875017381408612566586028233507062201327023731660259769096458945193994406453601365235721886786531677920154926637170055087307867175839534000898295533783476819899920252929611239315330523737557732135037309501242388565465766404760584208134706363318405141196895920259456825998975799297543473010203359225180086009184900347122410332784489729349092501791757937395271099226788333591630291517632608174774554709339570835820529784473396246922964126774129612272364829041755821953942515371511429697642094749292384741341589482894517099794627487681710864906301415119931375235170786459087175334932938220508967781653774322436225436311483238243323822981983563043158270430618409879531933216349527113347191188050877493159657608178413137837081056271070783471897218584559540587786669726410115749757784846151244638519963477917804796830970282883426971121075030945416601458104925399068804856233606378931937128922371402608657395250748541699333924208859880019996875037427511274548150113259445373902106077852207306318453643882318434069595550794424871532225930370333904264053037876256380)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [89162127059504785692872306185139938786229094077486,85080896363007256885965077524765398185,411425156335691291350373352425956878065882109130410145376677647536,2416686258943908437677223597283,91354736120516683571786245754036003261286204724512,1624353849765598712555223012694,85080896363065286210822361660052198744,766339125169304541208020485098465876804023663321568721,309516889542451198296053204,3169280050826692272139925968343,1361291651268710392957114270584533105137119,1361291651268710392957114270577932814144995,3370394880500895057987965369183889416601605211889529773501585514583525,422944894028951215579952360258286131701520405800206605853668595181,422944894028951215579952360258286131701520405800134541656655320562,3464764571885168358030969735235879990898855183658548440925883591579125,15603912434870417715247938047078325252832551015470598682551455891557096961217626396159]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 77235712532005580964391811758999846300501852746241824393472863890243158089851239013905306288982884010942218937944309169974146345281649918604819397745538171049525759997038126218904137847836252137719521150857080411740520926633471436464010277796634185771840275577467187068571070399358757532001756401650060280079029683731953864449089776764372520536329642673196765169739932510570440963976401289821395902301732037532373638885805461918948700999302738499304490571339510154684897937223933736873833327937031657359918738637783608946688876056413895213761110463993140750478379047005890857120900626626575620315871672828898712445434173392388398921224544561824894910644429386794329002489802980833758369524662952184707873609851753321579193373403820271709100525765662546910000178494855013734844589120172685003238282208393656845278427284515320481837809215587861081544052972184442655542169946057519254730553401565922612012218960893860951240807573062347406002085242841473983938755090371487096169860483838766692229614191330757654913537887923459334718589056837996437209372635657649171742987633744711687617202429174174473244001398834146132872983441618916803720847205476974296491170644406511411184722769338049500940139415388220911348037334586270199601661683431827714869763218895614002575053207510333591880045346185900716995381086907631220932060710715416155307740944272474952433923065908779696083297774368707172720923835993016136991733776462965042544973374531292069693102768191119887210615126961186311375329818051245074909519384979044217868250739932731770191636957847300970039955635472832617384425230364765561212641078789126895352614308017645722883459512953544638885193168917049675619946739251571046754786636748275327339810640058720110451811067075847764382199943512960143725919112233318629846211370841918876202865655520271473722817636346558407119836194254429817488228604359436679186434210986603452910323728714845475327462162119026438820476773923393632336907745511505581583128806907572877567382617527390939498309785520602824085482529603583963688025596870415282028172678755008353693311060952380228754627406090544488752725182330428305974651487707056911686999567298933809956954222688869575695095295017837311272022341460155105959546493888127389866381541505691426886999543653090463899276400650957706437122613713737526855701323860255589831523045177128459195845620129639246581138599254266078363195423003776234006771226058920035295179268807863258769986775875354498778080846167125183904983380530816855603788673247960871663749116117117174608850748297588597386939122175622055425162992748111271131040851388690935999665956821511199177859307135160460971773355118875194984018289616288192670218090475715010986250827515350873912999819632498213942600298569779969025929823677483458233704557530191853656456991166155429081977255838698283303495431998009578436886874560529126330327904979034653030093460250119706606042260274953130296)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [198285382015435887961593395,2476107382895281602813387757113,91354736289327313216484210464985253421195164341819,91354736289327313216345539416673856898854302963403,748377999682169349868302658901392235715513412721727318,19797810801525452917984199697127292,103893620697,2416724951358573955940830992349,11151701209852461915326707101142471087005587422,769332280522487445668871005651974213290523777323128815,6130712573396331314121135381720205194981774199752410945535]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 44459447625097544874820835342115507572289560096381962930702710494391807142292243049559581492973425482528004689719644010502373051858407054125771322422580482005219691949226430105708926755457246738630046171071039727485631898584454514976562543655608778378869522248491465932650835724786323684340674371640953040153136848779739560899805366146061820052515953900918075012167402640341465376654865891996901051390983079145959651428447859737784951508237193447487157523284858367220038412529298062967480426431257467960876183843556558357927299024711630101428094641426022123242986230427536045633895161299788313649900274622680973269488332928436831975799113651976976880974965769944345333693479896094529692696982348619575906447528515939137248764260137702507305117948711460288789143474261844869375077800932518522773218728145831787007624910624079502499129280537582700448241261731705254745307581840108170306432555071328086653782780726884438233803512167023906508981040274755762356965907572206663033040900056901535180629161786597390829083961056567748940970975908897935812714493874815623948826860259198144256871816767802252390904031014600698894486279871330255562343657810326407826328435700908293211146828445419358530339007715350879384602222460045250192230277651835174498901857357992661616514220448902558266191651141475822750396067282930791913951064066161718031158494789134987764423716987884441954826866613651088715026066644044703638727925472424088320295295328077154722326916955242567778677148585699273107725010196423304635972510681888651471647154799035145952471214129312735998928295574945200567191616883520827125913447987328214177864106197103054623460311918477672418702736085034412444997382198576669180576200559169574851444338457000853739144460108908603878509856548010909375887224318213048696570214548916242216768614233016985208730422620810173683746396240381167297366011498209431601434614110093399307847667274928307394758087655677532471921366185920785232676513317897054631875266437966037353519054936111086864340245189328991522459737255074326775033173105378920509995390778639245951633944674854029984822648982835733494646212244030707613602079400824530369211483104718182569069252095598293477919337613354998297102961107468952686982780270738203668632378261812933603114097950973828921661940294530968498761342345667107653240819713192700913875916117182779152905790975003553900113084732912134782196636472920699229644943289392090782194948201531536675150828428224296213830858957578423745679852251866581026002930874521953750168146050467688265135110146334295958810223478942392958126650161391210514408335343796198380194772573127727684372690472631340616136560715774228590256963097957101860940346927957579823270272646971746383752358450979400378724707973092957701083635350322798143272291642202051574016950452062530643357000522487540757580297354683957476)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3109849250450833332205639358558,1361291651268710392957114270577935230064831,91354736289327313216345539416673424434543894092025,91354736289327313216345539416673802809480360647126,2535603467923352458891363244503,748378000529646682696758196664475885791944591472744925,124345623724103814917081548905877637821032839430919085076223352460823559910932218402232831]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 33912697410030369823786951290599475194184589157895689942906419466572428144413600333355770976159551015488029869107426352371332785411766065827339756542934787291395691368106985248245646499203757995466803843655467679074024105231283586146424304727240541107090905354936302133895819991379622662408494938013655562215642121642961685272317984455856800953165272431543477264728138724920535300773729299299985876123278579504075023865968524804943111267624663631204575986497944297855158266924388487638217577598892352484503414847205079479446539765567593281275720851336210310790081716625818479774110890256422971386211901477790242069311460976971462876207238867487250112329438164273064932710858143932093830016430340516095628191691690715045163856914378493769089382121566939560566355322816681997929130542952981369265905580385678833895169894715827697029965850129968388077305078360463015853606461245941570700159029135241350750120083139362343219143196377823920432285799775325440225167609234418579422384334238937462588222808947330993622080814168279984178834537357699927409353072451940516441860577256690584311959250021818915743788483989841619219415522081588024222321409351280415651898757286912631160312361591223131884261733981886359222225891962575382393672140351519311085865338305151511694409333596186893789037287515162487911028199139130631753082647212180500669821778202339465972781859286978514584408147287904634343023414953814291397114044151509190057577136939383420229428258416700107726434383695842969679696292315723214082696723147362384646469280289373020585101546029091793311745386913991424190083537469520883847013807214456604408647658737897480029435943970662513181462987626595712759482984975266240135486139197718154256434875924006107457343743863736835345732035762751825507981369379308970254376806522841109425761985304448005979056345897616295768102849994482657357215222031838244944017132892465004036341222288506035373544433648650001135173787805693807279779795902019714088105159882905579973296431256214799149389655284200009530055272042095176632885988349237734975432373628583531924341259511288875228280762192133366261624536384245605524715715044827025703685945778793795548667275984653001867615307178895932491711356904025996012275532555004849648728771635781633096656220056813143488285325405360464282562365566719651977088675125262442650550789556330320180783654175281183526163577300241639493045280400272134247097260203913160564206873262208345893495964899022584483633881676365196171297396998075505008375634303983969863725727869802910628844909985676432738867545562534603968710039097144883777612625665313156998931237909183015458364220735762831518482542331557685920010837402049322078819689292576658593510654629095414292679349025677862535779365066652663461137613847372411908192540287646478678740710224698788995296336426016116169953237376824839937)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [166173297274012499140272738107655870998,166173297274012499140272738090744437271,166173297274012499140272738108998048280,76536555070407808204000065783129618860872742266444982251051594,295005647204066382545836648,411425156777088921427987934529369010483668447798103887241947339441,769332280522585452973855306712945894522976534088571651,2416686258943908437677223598898,318455855677511870557352034450416470510158735776061495910485688887620865645413,5122801291914932705402992055215411162220446774950086344271365663546225,769332280522487445668871005651974655579897431579351999,50222797401262746125389243369303494799709478629696915746249690,769332280522487445668871005651974655579917222788652023,748377999816022840333247333241453320750795858436381688,6130712573396599042858863101869037913473791263040194173946,769332280522487445668871213647664724722470457889971198,50222797443170210698608190906156021662672508293282195397630975]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 29308828078234679036935075087715160559444534372036231798545883055370414334790018510356712592885032201660844393545675067218230342802601248607616166383085684535907488411148913863715816863580127907317733403414538860913626401923472589381229039158486410518547098030288290215870467101829191581318289635942176516520467478130470508496474950905165713950701261637109585705141168316398976480711688529004567596167267529773187786587470359378062720604873816439061480408266776435632020246425978302991221833690496555667133665532699553089835142989033125348001767068004469047376425493409438606477646006022897981089680875153430427678911895132217369457459810029215733233208850036375473572939880128294902537396658742015911105865190755176216369862061071109077121119329025421515267531090875280955532267653659498359776606504481326158814902068736720118883845321677891116151674933647058082264547973283608011977548989914067121163705588268602533928232932297910436526033682488949060648793700783657509828550856256591744833715296783330796654555055517282306956212023909905508503083077291272985079333409961054487808377885935613659056274166229676642943370636656692014414305655592876700227596858985512530618993295238371629175549281187635920268312157916026805733080456176572907504604160294883016833062397795201401387073251498815156203123790625194452908804637268519763372070965439946228733579943948046336385771312666899432054504460320369124309197959154260528349241541416874015022659386816653326231318557362778148642427071760863610745944526698864557334665726597378168795199990923092275323940903299635521615416495063004402330429959949326692514172696534190783881197782514936717053024048194137188260226697876488045321645493247242234927320550441149021381512714644830697130661218884210607832280260934300649912634964360780315645658039379560307247283642956483856414317160112088222831918615542249608116350580563170924378889509016546976064327945000867825284255359646821818224349734894971687164905437311922751218327050905528203669041308699029688642345561064424033738811900165525623095757457963141113151742415866782911792947900216173221134433407594559316166423461276196625639472486069716480603540772301833573499489217609830094357011020427570048194078396124209516411688212157019937149900289593992867374020762538022963442058816080347932613825542821506595750568077896965700161394069183781983177284699608886416369921112035811850027341045461066549607148353470094412293663784199464808449235940039908628771061121458447043010976105924477008424296929754893725678463871594865005887550482931776827056345849732968755090616821436841642740647135702673874961347061288970587297132585409065480980913780251591725238121895887320321736039243830882934811419750073306875032936383217605179135871009110565715213257260152785943603750330041258019461)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [50222797401262746125280341046808452782445056762696999124294741,76536555070407808204000065783129559430073399317066993969847397,411425156311144416990117906308373446629136100884481353585787853937,343792000955557419472502163258515959788913554225143071680351570333817810345110,138853807247651611217246417936576096417406038727836,6130712573396331314121135381740001347455643452949849365713,50222797401262746125280341046402646101405259826184930911509778,2416686261895711805816916565267,11463944323696009005142316306411776357153299734,83566909014040890659496151932424720514925070201355427883539738,130815280589789915461141297103019863306235851300126,9342841195118140649902351780167189802351945106459471797548,3451284598551593038133637119820194060373734896141402572549575884627266,6130712573396331314121135381690483750606612739222039092658,1361291651268710392957114270571337086557619,1361291651268710392957114270584532836703668,11151701207193275539104680104087995080957910453,8631763264156368219624078759569410069394359540488527175094,9220241551848869541233684017995157813665779307625123044791,9220241551848869541233684017995157813665833322224759233976,9367361123771994871636085332601594749438481818080908041657,138853807247642970504889163788151425272940995435964,1361291651268710392957114270562536698568125,11151701207193275539104680104304185446399139262,11151701207193275539104680104376260645776678335,11151701207193275539104680104087995072098786752,1361291651268710392957114270575719563812289,9220241551848869541233684017995157813665833357409131322818,11151701207193275539104680104087995082568523203,11151701207193275539104680104015933088873471428,11151701207193275539104680104015919885874814405,11151701207193275539104680104015933080014347718,9024082122618035767363815598519908565575342096829671562695,8631763264156368219624078759569410069394359540496044023240,8631763264156368219624078759569410069394359522896341130697,9367361123771994871636085332601594749438481853273870065098,957901067777469863787183237508351205692422163258170828,957901067777469863787183237508351205692413366091406798,957901067777469863787183237508351205584326975034514896,8631763264156368219624078759569410069099139560122950376913,6964408115694281141730197194029867626788886299980564422098,6964408115694281141730197194029819266804568613225838829011,957901067777469863787183237508351205692422163258695125,1361291651268710392957114270562532403600854,11151701207193275539104680104304198640538672599,11151701207193275539104680104304198653692239320,11151701207193275539104680104376260647387291097,7700005975309907793742203767062052304176695482744432844250,16949927642534542297960103001483297487618465245,138853807247642970504889163788151425272936700468704,939942135657947728728296358283932634377064934814965218,9367361123771994871636085332601594749438103500319046131171,16949927642534542297960103001483321681169243622,16949927642534542297960103001483297476881014249,411425156311144416258296553839502567781270052546178337313246961131,6130712573396331314121135381561719847911236452930101894638,3370394880500895057987965369183889414573007721165828288819642217455089,1143476699679198592729014322827343108990239480244493811,50222797401262746125280341047295319773636977041457407929769462,50222797401262746125280341046889661649022325390769362406759929,76737422325940181988442811044672264187400043107746600847400442,64283652482933007352992604829027639927048784784705366654508539,138853807247642970504889163788151425204756241374718,7700005975309907793742203767062052304176695482738794946047]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 190305429878154518542848503265651170387456808856502059109316584301584438744743590248765261731309118437106214906941680162163872519904836564133989819036117223335675765998028201882734998040878756140278298479452376741106562389015801121645939960101331408145905541774142424787656450327076774950500563443854032393435707788992656899780693748984761957783244756089933936704479201743728794731930535688580882674063941785513620374011316436223137956697849249225175231029824762774189790533711176541257065011567916218984576951650202574513812271336101198550166356674097251816793824751307039226101431980932726695102240306653965504258751814783559720822063278494468702711537227770817902691913430958384048461965879641401028431701201727617728063658272731042856230460215877994736925743386258648905968349022324625776618034199748841119583381107419278805888788406720093721320981131961874358972020733265303145463645429683117592602130292199367330064253374663890400161184197027911357564408968070607241224216821468706250620318360729621597540643375574095199897549528815736479664262333771868094778318637884680535396220840404232197843615202440136487793708942672930504704964173735794423424602178384414195437681889109501929324195419907500369641814189949806854574706876577898344010637211618951624470010594511152724563800253031720629371808224492850636221391945650149535954987924746160941088065719679732904556000402931634743070374682057661515528911633941761025274369798022945350168165860968231098186015270220551345280353184340658300243747546190274621891056390856364153200027020699560798982389125182143465762881910045724776101604686705794062963771724912288635041967969871156775214680736997054827435812623907106752606973846239964854595548335373665094543733319282360748840438527449196027323788530281696789197302920782556384389533167723737909843901944385400029721101105714294615729544741154300705973500175788123482598313642526404819133818931644722963796840120830935938802653287505904914488159650557971406791385869374569721435789522258222983043975197087628930107500918414776200913894990197056224547901715458432564457332376748837853961003390996953021158048352120432282264032490181477092169280642787789326476382621085440009528794451659691012495897204977951903482178060296936208749103813438459413981437102554256836866204821435017702536446473472633973633135786361649974031816681036312496686173683550548871354092848894318654082018291941906436500223318828444492038631523731895023243212568230075284564382066551063854640480099066257778923760495563358037036655892899500010223268294914651364783216124519236213390279024605217849196804897712129292986775609701039785683189922705559519130826860127102373569894172999374618690743536771436116626984131875783558449526174258612080504079851929669081595491953170831117299942486820413271384094996223535082338151601333298530855768174738883374145486350875564733432941228169405815389105621695827914129067406273028339649054053094956058658837896467445279832444368425523421592103718742737598642434321815586015745)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [620405440907495940638548662165167542707676549769169592554030554626,138853807247642970504889163788151425266342046621188,769332280522487445668871005651974656012370551236091397,3370394880500895057987965369216559182687803673499957572097117144112650,7847125547233033124144605081668471105914439773377145593356,1137490388972702109395104570566861828316807841161567762,5149771112815243830793496288240636690375159217251709598492056293629460,7700005975309907793742203767210634128128216342268571442710,9220241551848869579359932568383515335528316764128611556887,138853807247642970504889163788151425272932673936921,9318321266465089304011049622024261241294244765229968154142,7847125547233033124144605081668413076146860631478198787618,50222797401262746125280341047295309854398265217518695995104803,7847125547233033124144605081668413077032250292825075244581,6130712573396331314121135381125919012982905625215809543719,516738653796310846913150963851692766363463776158506678667714125354,5149761238582083345197659070302430792894103733667696474766124737257003,411425156311144416258296553859442934561935632537393504428080684588,50222797401262746125280341047295280155921858107987926017629742,7847125547233033124144605081668488037959572188881116192303,411425156311144416258296553855455251050000636216983606132225367600,42187652874742490529113817475872221467578688933446232252654267764359913014,42187706893367304086224126365771568581222890914131584077457833522971500099,6277850113386496786672133363960784829671481606858677575325,3451284598551593038133636227692371504708843311439511596524777054854827,6130712573396331314121135381749886733882506174921855393476,91354736289327313216345539414902536983675493343043,748377999682169349868302658905017684630409055885516680,11151701207193275539104680104448324835542196106,91354736289327313378842546678514639241838604214155,91354736289327313378842546678810039348597089787788,91354736289327313378842524917849886178513459502989,28042365962454143065998,93547256490393620752932188122371322845456598982545,91354736289327313216345539417116560621280423468946,295005646843743227984109459,295005056547932869278457748,1125517767559676457670127443602924537800978655937716118,1125517767559676457670127443602924537800943462975692695,1143476699679198592729014322827343108990204295872405400,302259497341730125124558745,302259497017435767581794202,1125517767559676457670127443602924537710904455777116060,1125517767559676457670127443602924537800978647347781533,1143476699679198592729014322827343108990239488834428830,939942135657947728728296358283933077170980300834824096,939942135657947728728296358283933077170980302982307746,939942135657947728728296358283933077170980302982832035,1143476699679198592729014322827343108900152094534295461,1143476699679198592729014322827343108611886534010494886,1137490388972691214376052029752535590049835772537659305,939942135657947728728296358283933077170980297344933802,205541889565299285780225963,295005647204066382545837996,748378000529646682696758216493280426170520209859436461,1143476699679198592729014322827343108900046538733510575,91354736289327313378842522497341483382321190690736,229723061964382549497831345,91354736289327313378842546679547909111545471852466,1125517767559676457670127443602924537422638895253315507,1125517767559676457670127443602924537530756072635785141,748377999682169349869925449788451376567117774473617334,295005056547932869278457783,748377999682169349868302658886876860747908562941829048,8729842978771785106559012969307043156805876282702781636537,8337524120310117558819276130356539824478839336094055161786,7700005975309907793744199556345344017869045302190847483836,374782205314667648484761533,6130712573396331314121135381749915752825101870639724781504,93547256490384980040594770031451652000068350402499,91354736289327313378842522497341483382321190690756,7700005975309907793744199556345344017867910368694591479750,748377999682169349869925429959649788712681976073183175,9220241551849047996210556554838678453283527303545618390985,7847125547233033124146600870951773699495219252428179824594,379620269830417386161758163,91354736289327313216345539411064839590609318535124,748377999682202031598982312239872792172093660039110613,9220241551849494011114527167301509166173078712050486239191,50222797401262746125280341047295309835053681072140564030283737,3109858921857336197246878572506,63078448949738764646336133259772381989789250297301579282178011,50222797401262746125280341047295200916884619979891813614051294,3070215826380479234160023035871,50222797401262746125280341047295309854398855369216065648713697,70711404659968968767490681323174269823498918441708484706623459,3545741970973353268924210733028,50222797401262746125280341046564529033581607689520541539721190,50222797401262746125280341046808452795742502908694971664556008,64283652482933007353008954334836930146274723804946325847433194,50222797401262746125280341046808502314553885695324724942364651,50222797401262746125280341046808502295211072581490658147590125,6130712573396331314123795298322595285430316786499075071982,2535552680640950998165506449391,23205285223946417571311622915186672,18904463642770898426850956665151473,19391231570947150864254851308314610,19311151821751001351771730061254643,411425156311144416258296553855455250891535852692682722823424204788,677998100413738152113972583556671086581818394353443567256453701622,628632963694101970849323518978955523118409734227146751448576581624,411425156311144416258385854854187126966082449787567594021548613630,9367361123771994871636085332601594748847807619588911259647]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 946959623337617444328964223436491415720324459356746289708612715822815039536838358931190667955162010094134120442200190556696192067932411414796078193932723194533669244349336273919928817979072186283038237280527009942687563772409473264858977072221135099115869293418929218301520352372365572144707819974782623003000731114650754407853411513082701067860097930715188465327137667926536498372477454268952351764963598605549836367102150099857102636964453405123396855185479434474490990533008776968176164194122871511933716007973565656114625444791284490919036045405872336195862172015114185314439590207836802837296393903550835125553260838747736859011843463566798068356988102669370029301477233211812788834128767323035685420441235932026500673265991365577970963310268698322005255154478108544502908256190593850465133944630754870392411400960698261334110369966758343314524959102850625705821896503432801655414563686763493565694172871622982844640251503238557436068384884341720131007665701847199098711793461092995010833087605845423631357093843068912242244783139770909441989895988034476180880289372322622165388034272609590340520226450374781147367003882824492333950598038247910208261798211214589727158872316484040896628430473904759159051964015558702603043243168440767834473900633120677115796102732890411947609084536937633211343377579366146759832602702100283777375205097327129482364646004078454714797847436694275449116065880670104466676693240998448404548022947081924897707592579009051744685015955067312162843664117285206489842886912052471537352137891060772760754219673235429519271932998315877355964275890550476711311731384874043354687874787741680714893163123120178254139369865413146248381251036602065194919548824388965752426394316625719063760766123784329152383626155945251551631545299922841567625690388574471777189934576270192278975302630711650427387166174546768757198617513776748972205704643459602768398044167676330722361765687384641946033236750484958083830130070806873818992510293800063784103368308498672022902627366642589130729285783881191805878235494747358483396624429507910659150378796881783883149781388222921958906745919171985695320773869736156889631308501014375133940269835898806263560645649768794780600548106614480500867576244930244295459899569519479550252742418486573111123864917302644129345722841411039850172518745924105488468260675484154504997452245103101223018914128800561436151370271950222311821863813195342288126953860153378086833122253553281039691218920952596160158313284729721043962558706541084162474863848710828047369653710107317143440847806224768972309055950609313439463610091988804141189487151364120271381256443798026967167079081292182697537640580824947086824116373278491845176183894418338935292281748156344574709323474973638545313831276951198432409453174714101571317425402353510707164143198543244720402249229198259388625598516749954506538885577018805269374648438251032142388271240910182121810708057152970734997906488508531019555320975820662404706419775534693147917879242970501476259906809860552475122156355283698645006510931227082404331879382404303560035086064259024454304134208633050925083274119926765140245737274242389808774716091539858753887762701165763693913323599046266175121265888332834992490)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1143476699679198592729014322827343108611816162581274624,6130712573396331314121135381690481333641083760445622542345,7700005975309907793742203767061979768184670642032207650826,1248237137043077713905854451636436682469281337327837196,875220383129613,892812569174030,58145434444992562618383,58735730255351268270096,59326026065709973921809,59916321876068679573522,58736342854866250915859,107115241492,107117273109,3951620676003615913322891599895,108191342616,4209126711137056274081923883034,103893360667,3832797777406804747994717904925,105505808414,864225266851872,57998473091917868851234,475121130313705348586364964,106041499685,58293620997097221677094,111946948647,4169529558678970041954773590057,91354736289327313216345539416083398840161756143659,2416686258943908437677223600172,6130712573396331314121135381749915755186573342450699100206,6130712573396331314121135381749912126047246687992611332145,6130712573396331314121135381749912126047246696789778096180,7871645475886887345878338634102892976928316443207918936120,6130712573396331314121135381749915754743743453266194358330,748377999682169349868302658897763096767088756908318779,75733086048278313066229084736958948352969360711859025076019262,684580118643022976282592460284905105382653170390440454154494763075,4179203158565003618537237102968480501002662528431268157909436345081926,34346541106228397416179212359948828149249232313174816916167076477744603209,231611788749521429565276337868329421154333577282895086555920304893752396898379,70711404659968968455171358186330845540944580281712410815815839,11151701207193275539104680104087911509215076641,11151701207193275539104680104087931300424376686,6130712573396331330470641190426045385866760341214328709523,91354736289327313216553535107185180759155893264851,91354736289327313216345539417116578710443843838435,748377999682169351199477944298220693727899504985694710,42076416124915777743260260798739121950600941444986293282049938055934730751]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 346308338199565631520177131686258864185492041511015527269977322894200489071932031504847554145603578035087106358030656548782253279239954789582993994772112169653201545639269916094157311771388634065029874132824898509522365230794353640100854819952417623048994960865436671541699770674204703687200770141955254840331041082594354110730912785200478075122108886619536371923914205553890808373569450449282699078171565022828015660475291694936748702804861566883184515224808866276283238310362857585293319946549502744985150091734122946822751627021957326694504492211803884482802404014067895169897562866814451061009554441773197635434767614653206704152726767351063512420431772844400681878850398903260896065159613070393212807866091152277620425095293208292619282445324287673114112790784149420346652595038047495298555371912785702249828233865341256832058298268483821420809784616793757997169058467066793656937345645412222260982263900001283084535004820353360832136838756307535540746737236610967504006127696129620869863641859714705490496995732944507872734311640229237017076043123669289985054695566590390054900576345770033082967396589859370623020901649141929941763522643325281946512470039391454260527649233708291303761150775851563406222676931745427873155483801195247636719583791380611467134796593947933133592864620565914602269673984632444597536258491596109034018512484572547940117218565644095093789473406216379151651222374214293517523924498530908877100845317394221930171865112202169758512496691321821833730080015353337966414883259930635790887142870678130920541121648001158379383980450839763931688230707653180708730371038172279533430038154497025360611525722425213679399210275865736651327795896374752163063449249197564731286115177317152252187487254310250886318981330076890986213008971921494184728102989503307663012892416152955459322192780255428389326326394262083502204697408312437291256350255608502708729698455909713770748399421101928110411050134181733420277936884028238985198368316973568544338852369736777412835912859025505351160685462203104296839053635049344317665740314477039457672374248925951720412466541461168752717754738415393048558447960005628247427309776417072136314320034001723486120973177390279578700271421854129129269952576479492976968848044927072420120533636129130391234485333230437197227082001057026136669321335440993298927890762305133482787344953588299460137136720554558921494539193928436363455934753558848503234584566967611747535202140708806070333564123305194924310674164637035102888148448975170708883360057893656119927467091361381355300207251623241008857980528867396053056117153413410524018459780549470256449343517385221914356721012025323646429911559015718767673739329231135186138442359635749858137187530161199166567726533981796682800087150184785049866656826168931592823764401407869029404376197348175624854318360766464176576063275715451594873470106436449402475219862114274550668292500699807954603852343883759966439980307873950221484934902418697273884005977034027953035211649607136894236763286028844)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1361291651268710392957114270518543079367482,50222797401262746125394687887174229815124892623426819959972677,626987459136780764807168538895397837698326089042409122498052318026,748377999682169351199477944298217889624646321481671500,50222797401262746125394687887174229815124892641441218469454696,626987459136780764807257872556585451325782173360236363300215939959,3370394880500895057987965369216557851755857646501222674234315826488207,6130712573396331325026125023591724222990153070668149646253,138853807247642970504889163788151425231153379566511,91354736289327313378842522497340960846005348033457,6130712573396331314135093736227322974150947295761689174966,5136281265248508025300324670631099084558715545046996334265754494919624,411425156311144416258296553855455250802369106587571471544590197730,2416686258943908358509164389347,6130712573396331314135093736227322974150947275970479875054,5122801291914932705402991163087589271169325211063563700821564094112761,41965988183367128722661311281700057573633763084121011940023532108953641978,47820974438982066100084124176658717050911016365753401301891881151179154431]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 8825111891388241048367529364334901264829534069110393108007640557723284996946770882879050925101365092858335643264879004051867941193050173988598848149053602425577294084348097471887196910878374592169426819183847931080122848274707145437257277773504453982385184919124617225037536456020670717871028164065023485153292280123070283346890418874476130289637656441921134914711803211077522588121490284961627127442249727021193706318578611581794352623536088359600897232046275465572364858610792732937130122731033520249070198977019291077677805728960862977419754007211040662253906829079095377180782072482716530889959210767362248602942389719134845656589523273851940344849206504850781393039687797974604872392858263690905049554621935341690070871747480015832002786141723788192703756095934349570186777461205256706393385811763553252413557206635202900620771222749045232349029085457216338039743453686513177125365812075346576035692129331207188860264686327710289719265716054574170228898364843517357894458635365363800736822664464643535750884269177732144136124437827505489733739557507954958462822446584228994011212049692465432545588165128685694000296335515472357718948545382374021655420981417203620691011739498537354750503476177486994425906563699783044512335866911667887052154019184916186009893294730736834169276883095857894740757076234652004767494902952289850434439004921180531453374608976252596142937815969919270276392597435144411031825404362496596525764544630700772646846264775617143349352610136718960334523552415747806388419675527325264791665836743863116477778556579476902205614193078989018486925287669858964720965642114222644270197918577064820170449463982463765352934476674637965598929698455660543652847805563470306395878001146967493317749711921981230184668556459917664384419559796949869382145448546131890128650761920419508021439484736513501218916553835234769883096442990997168335178582141572836153148386508377889846600785361282619586621871114916250576124274536482933733278985587258225150540230649078999908794264877540454763608220439248390549176204939291163546549902424009589638064056973858899600114718728601397391605008523644615429381235731846834692072129675362241055721457012905719015567532122944574528606235895768362691529092064146667804082178524204113813140471131317089251334729079846381521129641880059699678646583923413548929612761364631196747198444041898221710536327200083928656837246903340267290984566212141101509167760699430049680797809506707311766404058074614986986277509788588397113710233466934161821918246424026592527606328788100226528271250914217661019422421975921411312433911674736047288572498169583416279505276407530041650423842648399074945141345717010994389847600842426313152691136038815913145673311617537397029208592180532760464346843212432347370308043106796037754957575234285112761505050631044743590606656417041095840)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6130712573396331314121135381749906076695620008988651283488,2476144861367694173618775680084,1361291651268710392957114270584525857383516,138853807247642970504889163788151425239940613989470,1248237137043077713905854451636436682469281337328362591,286544937588241481199936613,618759936350174734596483026643798698791032681532677274261909365909,1361291651268710392957114270518546301346971,76536555070407808204000065783129559410731471664967267426690217,50222797401262746125280341042264687911795321495656178896004445,3070196483124697587720091854186,2416686258943908358509164389788,2357250630834178825629524256157,91354736289327313216543631586870987694391248250351,1361291651268710392957114270518544959170037,1361291651268710392957114270518543079400954,6130712573396331314121135381690454731664539476455182067198,2416686258943908358509164389887]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 64278549554886842411078844234931755227287830678870649516001025574526991031233111365993528885296029531645160233623401075856171974222569585452748265863615622718529706423530829361840152137215527238037784351792934415409051949249281228543262868225392305068482590168541774893982828650577963612011174181721851369117703490695188372937629691931372836908675552270121449213867276443195220647381045351038712270961189615968193015115681819013226406451570604126171272833865447470377995344389982839042180864876658953669813015755018598466338931414289304041611566808252278891540362621204076238307358018264993385273675587053972244798294829297462326772246393678192804500217457034209395993916385987152416117018622955490788919610717808015980560809729698236615000532596253834509718260970562049100042256321460021063836433307078773243021570308330555507538042929042334377265482996443142758506093867832653145921070445872031759640677962789865482826567593615608239974043359412781559152964388561712071400799018227626222482381298694730688943263582776986424612803318651367103548722583180723696983668993043272721318797114634029959902770790587949154470920230957411109091738654200649342838993075377040656144816694644054505540252440466016509739823113780050052983807144841100002097860562962757852946376962162491351053562476371273086643234121368137496906635742911320633815231875069659996782336995384366343818241281781028149838331959078347196727080167879585868996413802822435480237913075017076661465914081121681828149992040413595851334438793127718381353949874128550591624844828877550486694189684668714151901099647072791954641798662236895107240376024003893121795943943099358370773029472951641844304336707592698300987440614458478644997015733272903310744931697549959743052674409602576123100414804143792674945003682836271740338614777936901738021472856851551410141601300529504608135368280817636566139643883549830226482079073698597194397795347184366134615318375431240372182758792645260754117647461657796060615241434016193806184414615567011305656391067485015129747025845154251091199131455249952643264179586108858212774716424258302743502010057766186354516337117788289957144410025973551842290394282017546895952332103458549321301598958572221906522968912651079104463543039437682645662754720387689536346431425763052503685357779808376121233881250206933007021643136514543060863176312456435069117109852018453427266234264188520101800228042938312509196136620546639129004157939306758391001572514064692917847986736636972644792887970730637669220570972069695207369069299084997777075179363687449165648977800437390818153797796677939335080445859432675712224963099486832219963715317312605120864960799147808465030516686955262079805723300386345160439264361634336003811050876805398721998232582831257982261703003470184544762749551732240014270263570836599787138525643965863876065924805111952148802969035628806682653120971815507317916624906084917991352823323517)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [166173297274012499140272738100408116796,93547256490384980040594770031451652013259267991127,6130712573396331314121135381749916965293164807544286897777,3370394880500895057987965369211112004900228555697864154728050149746336,748377999682169349868302658903804625983490784456599259,152372697392953822498273248490777043204758371460880,50222797401262746214614002234908927427509137736720535957169951,766339125169233756492389859114569641325848268440758057,91354736289327313216345539416230468389594241591227,27610274861063332388669048245954232597298583518372914400525350924824766439,50222797401262746125280341047295309807244993020094530455005166,3370394880500895063983045888478199263119115432466363416680959472723963,89162127097641666363445106740075356754588596070399]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1607333880015864766380645612597089520699093598478515082009903739940749589397755368970002149086796001662626816489444275294867381319983488783088455557792540049422321413652359177732794281168810202007240400746912972344812375058870153908492606124798357431352797492217529830770787544805068978462229846532174985229410354807029043423043093469222390738333148058234720273811687812952507506656152205768227513883510324192961706478610718938344559501555254222045380587302112251995063751698830873655652777407723429989889406370521283095277876266171624985693371288769144981978613804409496066584758520226621921808908060942450813447417087591374046308997854168395402860706547984573505082430767493710899167473871191329833746339975818750099665906110593709447375804510760942710442690290648578506432938183127464879985055925763059469794378331081030465137515814002208582687034914190840207819828566137013095467824791966671933299272962384819449347421898430976097674461120875587383139970135052119331763160709981722728388796777348034587852284612327058256247765398993773236246773666572045623074194855138289291704818518895021823746509370769032770872052932579417046735743532393720703112634816941246702926155473398404927494801309858559789816394078051233408742605566652895080589362365220220221122349322687141715003333451525037979916173611246387301514439445786466065685281972249384950099267440003240111595603977507530087633730847472809492848403753624421449590902577974805029601580048047010926330896003370130405814072819188082842933005199724564975728933060147469917921664814625814317379165527962696713678194822216391228080112716893479632605807332508505804508669086528878753369529914302980597345136534105643802144585637434873377671804681449478480410249057602640368797117255886255281756206085728178651372816732544576069096909315765583407401533252316365066624177343409006015068670997166908607633887860650966923732921313970820586489549962876586509048600992487183727034658910167790188640824177076473418494814765548144652097488919928034314478140350021360747270672990441856040485300803294891542260768328278293340333725025246370825143575158357500733204579306056452102391068787639773059963870689291621036143727672284838731844031590715642449459793578821325677573639680814013391756708824977192510371510697329766677104427022624636635997541407980023596682653621942252314551017190257063241024789082209769697458064751907254481428453026374304891850687696853676762300618687766930235071635290720545720189446172596639267465776436594775672669848779128459593761645216384003813082826932702315078224703301594221927199000793173550885721379564208739457845741814402012493391489123876644808787128070710718734633176008575212744794160452494554477532062413254428410989957740245183236954539016302941446206632988883843205088401354035812889749611704792176576058075560686756175069715616228616986743748041014169855215151653686447336)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [115104405641015798084079285256511826170531710167073,9220241551848869541233684017995157813665833377200340625456,1260209758456092470611779037786057180802291844576340019,766339125169233756492389859114571560651923062689261669,748377999682169351199478142390391332896161804156594315,748377999682169349868302658905019013084294104059897996,1361291651268710392957114270571322859481232,295012140097652765769230481,626987459136780764807168538895397837678516630562203808841316952218,528257185697508402277870387941956807409263039124298264871760750751,5136281265248508025300324670631095098578450597006117938449543813064882,3370394880500895057987965369216558518073528428064770748389589190109367,7079788370289322193,864231978821842,50222797401262746125394690547090802494654989513384256333080878,6130712573396331325026125023591724222990315116691851766092,50222797401262746125280341047295309804826255919128736588294626,1548271687637785312790835218149255979829732674359005841671884486709475850749964484036954876390,1295797582805826939970495713351929048980714473270327674706454061590140263464529393532192318925827418892607866713932176206439534672578476159560191]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1382045156490304549580238033509289902080457186682106576968896858434480349783027511553495860785927352535790765918419765845486125449475007932789034707575117277940105382978037113859341954289934644671546982537578057400283164721312370075562027131140043114961001050426377489382779288049022644739612580459970251280605697661533772858841241075578169111093028389884313180159783136122427762163706069650792860355732899153003419500718372298541381766123653253396854475451824151156493549101941103367344480941987847726596460894892226056903592881504145810939894747990217227283613971893633240013341641044530691678417462725949732289791235734105966940926814009980483733095558647080069687362543134420970297519879466848241209261620888503155339812016285446244027542378420990300196160580595574683401910816742416949682467242867441362310910301260130108162449596755352403291358140175307632041472028085127278179909227520834853467945612471880350506483563436761884741663128428089528802496276683983080975054724900231510882984701436977740368335411066049963680541302171187805248157327833129499658557724198955676955244731154850053452262938314825723541628004609784666626951164112468538813408681654052744712485250666760703609605229921643708117842653891829911043912597878299908224532641634939932056976716333037768933734328607206659589686912537484218577289613116869849464749975715200617602791043188386250832879445559845141529697231121370968333173739476633293528155810977420064246234735520894720531633778609060756659271991784287202901723139390648223943478523262342901669943734584199116151217715236813750796904928857336353805101314931101981976735281612499069376428054003627150675751335876305946240718645954652826360536704330978262466875724063546440236554754115705803276852925144668576518883421038691309153316994566837896102059426847684349762737318591780250840378372514128143603939590197242427669017682080497528475300756279649384462191345137825378970065775666413222455162349331991699726855880949838825281221538224579960669988463546737922178193355941933322989182687098622490906104297174664702011454671771658480972377979581652250903426792838150181026872302162809027928834458381743397193329018844357889615826918256612187379989862940011000260754929902297416848185434265256921038887092864634629764176067727392148013453356211070435248593975795970845355126827254524277086130244701269486893764363252437620825735694770274022390178100918721925879016041753595047581948964403930801397153950104138680033523090680801824973413660051463650916366590597882363916205103124134947306456722510708581886910663042052697493508867365698687083456340428607805633093579437435357551133121867147415858656046780872874681484876573914777534932904026222900374680561805165051671076820868407402903607882440715715841925675498175326535031654321688443496521536003649872535480835544412363107140399136771996953876129791952489)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [11151701207193275539104680104628488600034929316,1137490388972761999091682655736431382247759825717586597,6130712573396331314135093736227322975479166907866259352266,9220241551849627815585718351040358381220584365167904189146,3370394880500895057987965369216556524069513200661694508812223043234645,9220241551848869541233684017995157813665563099654610643961,939942135657947728728296358283933077170980302177299451,939942135657947728728296358283933077170980297881807869,516738653796259959982785603664053649567665855413931303076455083006,11151701207193275539104680104628488601914207231]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47671789303441117576193965368626872979849604387879112612902147140083149732683050858117238826468188189561265038033175675979252843027522388651396515628517438024528199909861078089318657223160339931512344074533405106693961938633693819445298751745023461927780003714734138965985552656447243787819372200520492092820260197793378931346081369252736324355505076760458427170886272494479453204542610027789780682061498089575893777276152083346507562443673003153187994260780319751375950061248277888418347419496195928329880642146566929643094145112884442505847788991395421672254325602087570802749460351559557034289600586215431436889245995015471628773542669772099917511347302657725842807106992670607772039732848679279927058095604030471540733674085765076260295624800416589629533476957447725600951042604907179504352351724252231799500604803634215353287512204543615184019345148634714008605829136239722210430396328180084989796938151209620085188973685930012592656084671145428842834650023181942645763125053487402773617117907820889239751782785158438114289993606422716450371365054686192765711533465478241430242851068013371386442505769468791997907424507032400290621765441575166196305991179474449340997512333873283210449714374706036157003897370196725211724103926088715005718375863828515534352863831338643838978949172669292379637574605021358753579304990903484634864973652321651931295071674245492530443688556321143573979188739381347577169047959055738798628616130965136152933463496620193380420543550725944310813593463390439701221353379506686306751049108741875661593184203174749860382865995620783207081200214697233359507112352562949998870970185144153280314007570985421127655940329251312252434393801133960626767040579547569732928442959702863708012382480604697952208649577739702214751234740483763405114144222137745518868485714122133381329470521389181103739249049728161833973499882109558324411643077873193321599039121633786628397033357620407606871577729679589917510631059662795785372670592358840826321987415583789977742739837496038125399809800275831521854317790464080630241308527217894347354924735617174834707057133138380931255584864892241321767431531683442979442214321183127610351436416761300043098605305487865874194618488502614674010783478902564391019829110894320072364648887395116627322860766455250591906241606182698408178870121755182134206961356452268474630473204395466140918617996893602240975504247732543069413519076994911969126818098712686556705505632458136478677149604418938155350098532880363497726293203622683837699804831200623148553001848936382707226593983170450383192906896592252461520321337622103954132152201965002011215315936395084932569996988571012535800193177805359936995468875384204437267235509722483906446771264691123901700203021317851196383840292894432198667173715922045040960959749639482565349364271775628886085)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1361291651268710392957114270584532299836504,1137490388972761999091682655736431382247759812832455820,75532218792745939281786339475416332793826058628912286273006766,11419342833298947758861666263604937989899840736,11151701207193275558940737609538744300575812934,64283652482933007352992604829028244045415028729108174749494680,1361291651268710392957114270571319637503422,91354736289327313216345539416230756608975008591337,1361291651268710392957114270571328228191723,3370394880500895057987965369183885427944012702744018616705688064912895]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 409103262723021867415696937497847852378415263009357035413298334001550915095313683052824163316309754521475669560313283717112886708801116161417760576280676360143304624706597588946521218775104569120644090327540702923985024986090777615366018333069827035017330652303057909934994436694582332984527419483415093495284589775939673643917057208348494275833952451459735006084889944724559816568286050224229762522485858261911795428281169940461004231651351086754841825419542417183999774111662236902066178350706414719121519209317222018459141670675312830577450511688697311580727177885409123537148461040748587089323487413985205852706516708221539865221378191243053001963663380220415994262633998884748399588655913108825309135455801380944667502971505439815728067990419867865910928700020754646254752107157801754506179614459010128918230832845243662547901323708449572826399988779117568387942321530375004559162940560003536533516533403828461937881138041262832501050189802322343631189840238176427893815467319984589955798749055948416472598577190946301248810373725837070237696432826079108705169317207286116928071181288809110614931171822498560310092189341689568938988388599448927270756910451795404605089099178430277381756413183102586616509408500692611539497380683262629252224180998816118059470229647071185513779901567593424710205868522525391781862877199125983620591295080043942432546640669642377336124654664715321242399674789040143386555876606670952957104640280571461363301427242511215153442268062329197168495934261856337743093907958991809489952675184452075888853167146197882512864473439912568987273878182527779622090222373990502063704431402110327802857580211472753983946716973336120299089922125918947703787252963776125560430177261864229613198648779918465436100450075736494500968606073569863508247573250411089813957063164667750111115279275370012856794486120499312462723512725205214746230479451784704600374886184116488197401707540970598771554634323044630325773056086118723680982063163566630959499690609065816012359262677973631103267913888643104924176732178400549293900889490452665815725908014883670158903731538304498150142859813959415707577175536498023347783476268960875141947031518603502417549852888482425270398197696950496345646365772166099514368874712251847360044735608580446021816983354184615524057879947193524051922105339543353679023431963414772320393070368676466072526803703082692637663010349682550513909105501507348662838262359530572971206193407114305902201022393916611314982565770042661420481203720168205183679873337053075217009276546526780043987763906381169548803009185508976813323950942702065977224470982541618771915431852351355172830821822555999923652620503139578818658317190842954789322350847444619833323480688698586061472710662537317220903258590913847319835821089170181022019348931807260637486192346540129326834555913036408762745327534782310175035735698999234787798895082185282)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [11151701207193275727300582952350472681972985487,166173297274012499140272738106850569971,11419342833298947758861666263604937989899841272,9342841195118140649902351780167189793940229808847916265212,166173297274012499140272738091549748989,280461576396486224123776016730220604272583388661121596082417976875993848082174,93547256490384980040574933973946597585212958994179,50222797440177055077625766661871229601491961644555215262150515,268409573888082134455545716,93547256490393620752932188122371322808061392220045,91354736289327313216345539413130910962260488187822,91354736289327313216345539413130910962260488155094,91354736289327313216345539414902591033468092051429,91354736289327313216345539417116200317915997302778,91354736289327313216345539414902591029070851108862,9318321266464866334676672722008737285796098023611986243583]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2460144649101777687634592490763365704465201143724377163269229532509575760387841047068389300403788938192975970326913084068224842495713220704126279661510163081940645379339642130120699028070485842868976115718937091749304993781190851410827501006868032411641851136090105694096297798043878329610181054754851032473380235263750626537194900043044060713619291134015826146949128303733672385327723568918103668525659650959997292555032390549960025859726323712296660041519284011628260442862154559852327096647126600925506019416006198499582035848832519731729830681628235537462458900971023003952163747323463012178533818380121794556033066784457125448529262367008131344497488544298072780272939454837131267909145828981613408813067150564805552425299914440154101947630135511138636405746906405956995495143969225543938809018679359627279349715325677939923062856735870265926445169927439017505201472559526416540900855327632638221289891067327906590455675911515016926454434985228975819281620245107159950056415019573845923392323294978286720459482779636679821559051719971676960982858611920789064759445669981873876193729030425457071013137886825918946199339434432930246341397561414352860764721376598670126216384015175912940041412327917592870302761129540668660273422065387529953393301998896818374572085173483328356217405124829608941961833953213977463639685790359689578306913696350213607680763015543338646484844921573642758070533357387163899900402278528511818855582569085465041010442248011997519914709508503032699050508065629821837339626483980770307681704988834874717936155901302045830313755968646482179014682295364879499728423891411724255243055719124900215150944184395074005758173004266703763121272519375532679706082742949244631930994182860151846081782502844046617278757920550996886673049834995656976388505451867891510319764724128260917654545325745836795826142744249540759368116373239967440961138969613425291222744230530796911676257564956305061698807919769088876110049350878053936272323686447330775257955446125412540958747408420073995486113749548343655592068326992913061262093055854799361744808280018847531551937196873544851537384603512717854881831532138620319655631313005260851306679023623600722941674052915120096497535732328527672439802912880691376183095438488773755972443432393709028247306323311485199533717868350822929595931724155028431927217348306644271077094052879339860744577544020276378747938950182150620049227270138897713732100412945297625108582551358765858656600412141134109893068632984481931749036678667886293669255975120642578473414567654564674820240275042433191639446346078656297079400909921250247864529652104291676421144330523245324134880948684263380473163180025970082725856300499509081945016375326903331487434993870837099237334476550428926146443680149593062536173714278484416932584177865082975125521658572941013624900450787250307279366623817845945129687442495424625253864)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [11151701207193275539104680104141956904572842027,11151701207193275539104680103349321170326843606,166173297274012499140272738091549749463,11151701207193275539104680104628345664328855933,76335834952415425298653717872386746814704313579090322959004048,91354736289327313216345539407523100763852784497094,91354736289327313216345539416967995876771651809739,91354736289327313216345539415787296154270020825588,6130712573396331314129112210384963111140904200010956960251,27610274861063332756467974765388874608770222857322066384507649481828790783]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 30766310300685659117222425856388128385178341808436832634397836178481303313987445367421349604860720587243284236500132872372684906270915522062989638178726242159408299526691026455192110397098965335924929987468193827330051286016217828900258767311224606992817015591630405496457860302349850022981695750461118743104640363286340481073570023016167815058224389396906199345261552498224555342725816846376030653835144959683622857720774408751900494290988534338771357882182351561950046308534535438211054234735286952893148073521971139011807228418352146174397763455409032675800619673522173920106095722289042260932123126703586165825435797695303165372717481341157488306686158276999321973627723521565979436869410270930249499341931868590327282563632331365882371107114228361066909634554381101669342872301547192194976804871603499781285549910640237333048783419129126247070245969170566526186956155491847863897551680313068069343941015270728080210806206524670004708215982596552182475793373266493777215864954243558012081508797598207487561482532468269604080082628573061568555744074532095918971077712670634787044471297761719630376339720157014633162017614412712633540231887722379022649759251722659479415689330966398460533942246294281332515372231948896737219811092019423114544117536274459221262859275195939977993708094596643036602158008633678029001362517231113514464682872518052874865087275135614865384261773825027526555079451903370715409665945383909259109113292102172920632063731916513951396529354041052897297488393132350205152872230738814192912734161700699122990418286971096265111418938308381246681495141324885386049021674771532139305612690051774870468149768308628788341879852959737652815321328453064109508238942196648165784946432145002812550152083295349026736757012882153873907503148310056752732846157665862869244063149421568937179528268195875129549259420562246183234055558388928584817630679400563346175812947272006866736382122182076516505331368773215574881247001413912751493473626804965336106760940694693950132932905254964412684272476255897894658258459510625996993373455117672802994123629618903214104978111919967796283647668392118454644501144559137935475025438451717226720493292478269521336618829787947580373447218300225214622881460244278282530779180014604055042316213206121505237607307132442947663492604707968513997738820021205792423386531917595914783276619527997249366544564589993424896542868421467871810224863525985342141761955654805065820843165607659465182007253962092727828306828075455673840209733097764529746081748155837764234240742664411002653536001517127092543451844262968910685200243434910208640659922630619107044293971004209629474794358634354994623632777521995736415589223049078956398241564590151265013693084064145667223155031920150584721857050357523974216586880498301380331483571369352681370774240836)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [20284826327394103898959074473701994]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 107 s49 29184 (Replay.Compact.unpack 107 29184 890320072498571803391412185224534628797484720052392775054685242897861212335763715762563453858266682988415823896756343407744524625056526843108881898587899115005880228672536098695100024058050992186136880889385456899876875640893101050405501997492724880102120647908013641536089506869823990106098816191134630544864116903635412722297356366693366412260277468186093378585973021508864627090637272438174822276426157762296765169692846473877134122946479287441392581189381560560753798481480843487219371842950185099371568628845825037750952802473521964860341508496230678816240391431537329027644)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 1837520948213663541064726982243917395127481714508789832856517546061735133184 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29290
  rw [show get s50 29290 = 1837520948213663541064726982243917395127481714508789832856517546061735133184 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have bit7 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (1837520948213663541064726982243917395127481714508789832856517546061735133184 : Nat).testBit i → i=52 ∨ i=146 ∨ i=164 ∨ i=188 ∨ i=210 ∨ i=219 ∨ i=244 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1837520948213663541064726982243917395127481714508789832856517546061735133184 : Nat) < 2^k := lt_of_lt_of_le (show (1837520948213663541064726982243917395127481714508789832856517546061735133184 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1837520948213663541064726982243917395127481714508789832856517546061735133184 : Nat).testBit i.val → i.val=52 ∨ i.val=146 ∨ i.val=164 ∨ i.val=188 ∨ i.val=210 ∨ i.val=219 ∨ i.val=244 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
