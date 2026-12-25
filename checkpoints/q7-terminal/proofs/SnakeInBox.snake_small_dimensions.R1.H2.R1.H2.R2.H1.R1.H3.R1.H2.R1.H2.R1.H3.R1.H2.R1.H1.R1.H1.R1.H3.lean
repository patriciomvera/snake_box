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
def a0 : List Nat := [6711447554,19596349443,11006676996,41075380230,45370347527,45370609672,53960544265,107756703354891,107760998453260,178129742630925,178134037598222,354081671974927,389266044063760,354081671909393,459634788175890,389270339096595,459639083274260,459643378241557,50583172648982,59379265671191,59379802542104,182525104853017,182526178594842,54981756096539,72574479077404,125351037210653,195719781388318,125353184759839,195721928937504,195728371388449,354083819720738,477229122031651,406860377788452,477229121966117,477231269580838,477237712031783,94567933251624,94568470122537,217713772433450,376077810765867,499223113076780,90170423676973,107763146657838,125355332702255,230908448968752,125355332636721,125357480251442,230910596517939,230912744001588,406864673345589,512417789612086,406866820894775,512419937161272,512422084644921,178140481753146,195732667797563,195734815412284,230919187501117,230921334984766,442057099481151,459649822462016,512426380595265,459649822396482,477242008440899,512426380529732,477244156055621,512430675628102,24430153799,28725579848,58794086473,63089053770,178141555494987,204530908565580,239715280654413,204529834561614,239718501879887,204529832726608,239714204815441,459650896138322,486040249208915,521224621297748,486039175204949,521223547293782,521223545458775,178142090596440,244117085327449,525622130741338,455251237245019,490437756817500,208932176760925,204533593116766,204533591281759,208931639627872,208931637792865,270504288948322,490441517404259,490440978436196,239722258862181,244120307208294,244120305373287,31947657320,33021399145,31410196586,31409672299,31408623724,33021464685,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311000182,66309427319,302267762492004626020765816,274910391472249,266113224183930,266113223659643,274909317206140,274909316681853,257312835670142,279308438048895,266113761120384,266113760596097,266113759547522,279307900653699,279307900129412,279307899080837,261711419117702,261711418069127,261707123101832,560817778692233,547623101763722,547623101239435,547623100190860,560817241297037,560817240772750,560817239724175,543220759761040,543220758712465,543216463745170,279309511921811,274910928015508,274910927491221,274910926442646,279308974526615,279308974002328,279308972953753,270508584964250,30507269740195823584113080196436132,398071263989930,2476177510334555939558417567922,402469310501048,393664356028601,4089534573802983614,411265403523268,2476177510334592010144664064198,3723878398533872721526152499400,2287973139692965937119448600783,2476177510334213595614235136213,149815337196477425587878661871702039817880862265572,2535602259293131206188419682533,25475914766627096899847910121705702,25476618070120846589228300695998700,113022570733,35568925878272918294769,245927382807899233248558364260268839160,75975725306,225978171193104351222588035008044044549,103893209350,71143887111,301051014280030654671950090,567357127332110,43491332370,38960820608334628917524,3603249178610241814,39551188485081317937432,3675315566593610010,3675315569814835484,39846372388271364215070,39846372423455736303904,3711313577287061794,3711348765417247012,333671200563628255853744421,333675923362456689726525734,31288488529470415245607,336089347386791491111817512,336094069753274360757031209,336094070185619924984598826,31583672463447323906347,31584104809011551473964,340930363327552033328271661,340930363831959589640278318,353014013965727887468335407,353021097659567380012011824,355432160788891122726408497,355439244338615427194229042,355439244482730615270084915,33945288085635041661236,33945288098829449793845,360275537912893099765469494,360275538129070279925764407,34535655966783267246392,34535655962384952004921,129757137703226,120959970414907,120959969890620,129756063437117,129756062912830,47815474015675051315520,47815762246051203027266,3819501138447864132,4107731514599575878,48110657954049469681992,3855534333513404746,4143764709665116492,48701314078768254816591,191337842970960,200133935993169,186939257491794,200134472864083,191337304002900,408630210234900743977505109,226526510551382,235323140444503,226525971583320,427975384820241810414702937,508035851194714,503637265715547,508035312226652,4305826106662457694,35273327472379380404576,3070233959382329738058779529570,113023684963,3644649027093734715112788857190,295012141214655439283818855,4169644408107663073605275881834,114095001964,88860627309,128159419940173982030434671,3477198968454582640,477541342415512129711968635,80270692809,128152926073697919178445259,104429883859,398962198239209832510427605,111413268950,102821106135,691532202960220174630412454347890863542748,664306290536714091588688754921885205434852,110876398053,20203726429761076817463812885713405,206039913664162661956565979142877581823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7140500198919105492530331143310186950848378406740143235733746434288106768526161076622621409428108563026477600736591340756719907263823556070693575109286935446786614531031383022729711697122661324577623188577297970628649692133503440614454895972988195748061675062937093986794041978093166513295370413197780991856269938548772677411599540691388291566947448358719617628067683709223963972793987654810645390466708989205804174317842676197695486754457185246488060484107310321193758293184841159319750911518092900218402964460149128609214070103822361393548920757600177497084457901587237672818929543780102203963445958509684676255765622395484029794837326745764186071625200187644751441134091425095862842836185707778902388965744281034468940094699075423279075686777263054595902118086431639553077525375656456858735709788634592046806592162776067495117779783167280675539141489385393481961012483162159479336728870252942123711836732867131075069769517443981345474342809355850580470856008861071434917705886522606515317200318711453514780863028107233209750535125114181040972437859294485890369959928188757394609876574616037866990422757136499571836402972933798971482678376001504965679863534086768414049838629880926819148979110894894365125527943832633546512524831156365595526520884671868196837028043056610888166242197804842042422812346003873858091462475752138770703579837818612808420189933465897534364860665639447300935650430983364757755088229007599460906859480177171970213385996853768972894632310157589996666833233944183323966988293905836561708569933973001246150409099093805460648361451237352670657157881153675388889610637896670800137819054631474421241179749405284745271068718834214325136651559996687069492058564816511396815413429776862233378230814030474492995381078196313861023040748107062142986568668754173860983946416805160572921424512944737351561514293626961003808332409207645857965784223765008746633716557530065465810756972758344653849461001706124169475959581704680418173650531068937606724109155909113038546313245358605686418451804707130875333508428171656666383620926358118194665310963228472423440616905397642665362535837237445643168073191062130985749665265059509940716294352691847140255152047861609262846493935625759183347870331926877096822230573261890864716830001192609786472015186122215727981041206612164569412403181910513404756615207654490446026736796467465232699544113453815366432944461741025953595469467793739955280332530428384129656180340832512126257855533776748241299164630524881701466162967632201792328217614530283396882872986950589684503474932531345445039057224572149446671039393758177536505084865319658416315935223318695369717882920864832686026676139606432941998295086459283572487524465998131943277681538507421328249637387307942245823417616194899393751875104908188380175425165360665395676457104414058195791192342265285199876724029836911378440491194962851589343959215995832173595857699559955033589886609488318667595614402931715412275621077135376278080969755216505554976760458524351898569878423471949063797117381285711040911404342786150951784832156437938046040483384895091807672916650299337615719025409256046570486682154164322891377221390062171505686211198949983182772112286525280027387658976570127919450616997489372593668260602259740778176966205880608866170518477990487189370627979359032751953451203136197125719487064256705228080507176834232290430032894981981995500770169832757707732875895716803178591960525690273984536813617996793830011930872590268701345716868258019579808080856900909422120561106849992349462873540723194973216510272953795129369419524977405615627635945582389669138388198335570957288957166263690375684938887296647738854795273494153568578295696881789426202228434596597102960767376699143939801237910169742311296957301584042395775532912392642596544710360475219711398110439113086671519746)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [113021522470,5263591170488516853157416240474555842886439467,2466275198945443947444312871469,36749967911727208600111,102822351408,1393964742534486806386672547391819438625373,19311171596153290128352630305919611,102823268989,3793203041324257920268678075006,691536856232048342935885582100866900300417,35569376273417611514500,87048562582899218348249734,4341894499788001938,3763624253738522702411986768620,16949960307648979379853058511509920851248943853,30992779772593399954107639445525230,4486009690011603702,115170054903,3793190947490656690368984847097,1361294976610666500120545259426562736526146,27747505066844585657975383476114243,58441194949686898070380,25151356648453666738968737533629293,11151728448394579968987506765204332575572235241,46408119009614821452725243974273801693513428997114,559520567009557254837965151278539182570457362386171029077523010559]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 27255590653980505347956830492726786657867083910983619929839283179297744707715027745293839898854334024748638300775243825899894425405697262451944210985326239778782997734227597226810935732908100448661919690424509592805417201996302700992984913279817144025146089908272566440675236829039103948057427968752147002789086795204764454236620255111118471041839710526092328666669223589955955978019753491128081770814592728978942083321193367354072483641183296119207392173719717121148324970344540133550189835052208076654510720902263917065314928983360809600977018465437848598425341386272194648070582630701280988129620847022662916585664877257250149473992390617706819056048303448051262295111838563520009896414141431845872638592475757531669900338799156843731633435108105425081340812672217741181192090702653484904439662387785309299969586263674314628714303192757938507241533921632630022085157465013035204833217278167612561599399396937901463839530427655230747838444365629151150997180447272520799054986380568553043746900908347421425316610386745056734724251072898770815238415639618297364910436814691491806228575816704841878545476790976746466229568000785062564453604196132314806663857042502363173228701682850524170873189891323094881551110493651499879119702290600041528509475899561647993424323380645432527374719686055544856092869750061578040356256749645748920094546016845987671839474809565154332702715903808317775906496185045330672158328625803559208645769222749667505483630240056701063972468013181937837896060962523062018328192473912496212383005702308380628747896485456430972611288527348953729908315302158278358568409882638270582036100643392268401562376063061656414660169911764038001632608490435194193829031055305517310840274943545649157038267959609825203656043705643972117529285592113618791581754744888329342971247172408535559704182509892183766276288188755131463152053167675022649365527357696226703931041889566119673752147425773585038093394620271566513103197897610478535254421016810189436849796772802993774980332744243687262867110465103033015312945052177512129507111546158495408018971648956158151629945883176401606924156179660938524196357988354790710955788463801760522321085361590520200278294298828887361454440921506331167325039618375050987111484354556637882308118992731571338835337653917838532912693784700808897766959509572130213072157514038655658434048096330838546161653060097577041088332821763302898919841289060379721339786837054550221068361634550922370094459375642943570100813783717981441432368754872347643561159925579204750369195754106390928182067223998249204361721543784392282345735181551577646830785315596951219547895115993956626454417416335328920398966521984208385746194270308466620549904266618287173701998207817699355204073007668913809103160734529736279452438717839258533965425444770059728330493)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [273243506459279984385659999,110874170464,1146423081359709051173494930149916368470526892401300589,287752387290192794472387885,111947912494,29045579300823467150449069700650287,29045668442177702254745893687465264,19797890047835876091973598767093056,30830530399284500837764649860339009,2069045076716193450910334195394413316707655,674708296036672460136892583396951092806783653452080185113230349659,124233304204928747009070997891654028650909222737323,3763492480381408760672864867757,112487011818,102822548971,1361294976610666488029958897704758167606765,4630248025539220974,102823138800,3793203040733890052310565656049,696978715322273219143025261026268733773301,105503626742,3477185780220892663,111950075384,102286005753,295012731618618159744030202,36453054331591537137149,30506011840789780536677430304970238,2535573241236033231813224666623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 229291441718703549043991568595102078344503456106085699597434898222490025616357537798082488045404267002042585830712013279188130252299782962923632552138023218217490542455553739949038993936611770286794848075231515457776567603141922840023704543792716836470260686946838695373470131202422524103613981202389886997703512844426269703745426143758877110415427024092868403028766214789226912822444269748761785639294644085425823981051461188493518025569415641918232606608861289065494528194198537285160584412775689653106214393313030983581825301062184612596988217469115935401291983229902801947079972722787114818704645809356025625483385316221355883148202146520497584005630557396857504110425726233357873362665663237077887525942737969779787499510620089965340336054299357410017429602302804648184457665597522840507492650833112961558475714615922119063115441850123110167731428493254365004165799147017694577072050794556644274916926538746067575045360927505800695726520398034453372790680508606682586035979594144484961029376934044586741887388449433823125019023520881157477930615446641468390817184152436158382647568316431662974582471212450420367270813136550531607049841985735573908327701331224293883349766003684193453779100188188459767987182025428296425484882746410421719752408207517563309016315809666756928783067123806210501304750961507637645572919300496694651273160172889177191937624192959384235757894133330032723646172552288101578146484145057875786169114835323894133506989881694099438772996646398200681356889350013150142101167851101812405807680661577265331741035136929566935268117570795653650338901954756974222258285988364059673820816167595846322492463482040013911744961432214868659489618308742496477400006933972934768480880426240762596592824393404344798277202652344168759424902625543169278114903062680687939077921079885525589468144089159491243669983896583981192520265111183571079503768752236543345500933733586844053830710640339647030443204682676095569207451477540727335594407319091241654479529718892413728340705310537941112564649051561214639684048755407270266939178484591761291300364282059999640020820978697337929991371610000155662035713726660818136382944590767836673242543124373800300884810163493032233032897655159751643710155110580832588967539594638934777280507089464299368895727291477758070262896357144320853587259206716527036751663765087642421986056455289323553343575962410967157219663676405365380016422025484217052883982247620409182975155043608076428063409460335974819220752229837920415864083090440666940091830655283559262916977552294869496950408491488257870806811068852343448346963496240862905404691225581924083952125142288143479106602981023687683595978860764436403409476421683552876212745718489671388045749803358799074309114870801925527520563756267357914289455916805182541835585707001206653077408147918411532296562342787449086245580088150200112)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [111413073408,5709682307680071622100935627690770145496962565,4449958882895697417,2535609513438236602528556881418,696982703330828670541331043375582245819918,543220755535375,3724022260706406862396331922965,3783443383625320935505759409690,81092076481532481588218929402447566363,103895176732,3783443383625320942102829176359,123317222723173012348671530,1010230405321830141081739138604,3855347386736612909,3477185746129524270,28485105643288134260271,4449694986146387507,3070233965875637697401241179700,85080734143412216745472401551610254929,139587233524107021005598578586993220588793818060371,10053910126881663160460827010351974620823389091240582125150,3367337155829698741366789117535,36452946262794277951072,30993968198658628869399034602165862,110873253479,114096838248,96378525289,3080137487223749159026731193962,691532202473600847616202951691865775642222,110874039919,25475914766626949073676149126502001,2416724952245188803117626332786,2416724952245134696143978632819,85080896392781895029846871741784102524,543207871157885,30830530399284500837703066202314366,3369077396250105477,2535592586410600569467410290311,170160738040834823332775934248253658762,3783443398825456104031044736651,112486946444,93181390088923672619565805196524728480099152074413,50222871035880880879362474528253822751507720174762351360644786,20040258774735867804634979870611123,4594201648680081076,2535609513438290639127011858101,3109856503267827205040684046009,84567365307,30830530399284500837764638853994172,30830530399284500837729454481381053,696982703330828670541331331641151360603841,25475914766627096899847914417198786,3477198975970776771,30993433484724132335349618262873801,3545602941995052142389607208650,25475914766626949163754738743678668,60064508428173338613454,38223563444901229500111,4100212171067032228439365916368,25151406184192814905302504451315410,2614665982214546984629847987923,298640689669089370341250772,3070233965875691740596769232598,15659892198191920896627702937065192,30505942512520507714423794463151855,6130721561997177841719052066437254780090402783396695021299,3119751561396466806824578520820,6253330185829750025725312590996215233106382602694135093005,419653884987943421630396504026652632761769460587668611105786599208,309522350535486475164620590,3477194561013028656,28485177837239062370097,18554916987880809282425836801972385876824102710,3733781919733707576651456386871,696982703330828670541331331641142769620793,2436553755751270367225032513339,2971342618559463272348664600380,696982703330828670541331277584759812527935,4035504567581644608,30506011840789780536587258002904898,2238414431691880475979376301895,268409573888082166668007240,4035695889584265033,253892933046530587658666920029402666826,2505885649293406934004113479499,472702687369727457498830669,3819318589717714767,939964052963605136430976316860694142766222832213170005,30992789678531565876414271964288855,2476177510334501896364499736432,304684728561435145441515377,15659892203028509762938934929037172,114741705684033830130734413679283952974391093237621,7700185565362701071477117840137249236778696047355537823612,1034584022495970979787321437543640518268851,691488316360064454827177388469639718325973248434935742,411425156605383560836413282963043521951236374371151007648117594065,166173459780902726899965380015955810261,17039816676437517644201890550110716361097058267,3405128177592965084,4558058488493381597,411425558658716561654058188389121256166990589561545630803444537328,343785154382741483031411079522011539581016274022207550019709590464856705341439]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4681786204975392324484107868035426393861182531069163828124858251785999970515436828682084047216569946327818891426814948144211425598164628800025785561575464762191665163130015105839236817296364566264152487859942603471591502970707438572454885737052857867105348679291540770855191377030306307991148748154428373004356894872072212086263183175892787924126716816672037795584722502318664455747270595372723848529006428199128560472487823925990822124384358268123904771936960401016349257772097010760347240668062828650506745089230663557940941150977531404278202327801661901261854995586447684561474016795003380574955022687181145400095282402170183929664928961136289309496263305524989293356189393097765242026511053374398873258268725198604636783573040674199877347548079581498019739760847188767115384905332877293295221709529724089965782351630021445468001560803489071201151503955123709827803857772524762991543830095740807744106879394775729279597181503060761231586212667544555904366965360303235434528955085644484061420881706291115674071852593008920967313225498064749387922996491187643793698460735387050731333548914484019752656067923702582886274906759819650845322845457061819349701725893836720705388113272732829825486991922304039767012293929886841488967232346372599893793022240027559753049406778763631301081838944220604404723446547572985509438651480088973991049302280396112670248407076269627854920158876575134331432759855349661271602580633173344519087087901554564878614671069067264743079509386612699539849537731124611167527391312628606741408918519629416702084784140305436358672433561412812347061748845322592794825585690099432186298174418618202215895475456989736432001519941266029890186780233184334728707596046281023120538811284977316515113672637844240586071357531406814771889479537397109537140800912343512618719541442741316504800644776543138491576179807122057848029334227316196571878463048107791044166695310629519843237399088896140295175657218151348392897121425973278719949757665789790025616430601792879633268314847286348947574409969486883349001494484063792742075797387898199796931944956431984161526403493406154952946000953110664194446695841538697891843539183883622513311477005173134799088653633968094119052000923870530767010984680935933264833753262183895363288171408664009296862837472098572504975831525769677311043756685632572441820962886603991170597155168027919045003476612442408993935490814771354221763796166502351457047344738532445495246918346815779182411392241030594650485474752537254467724753345250230273316182374106033132352175613623679307627912188515444012986392073252915554868833874829143529761068146007995433316304940980464993427370583502784797544999633102894444054049292614823287107321199112526952956876536902555212460882345167981623237290811038308942868863711036661240844727479671590780273359565622099035079399108690020899671924314840983223264395992168997423094717395390475217092357551451561246495093260525183832425862677253106823407445535513325064682732826599727000716473372986244962194268271903408332736646508744464451108281774486811185412973021331590888068561538045580628341732409908034788217304487280778664407340670)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [109264279588,104432244773,27894845998083337754664,110337497149,102821304382,85080896363065286210804340662056949828,2991065041759606170366187477073,115708041300,3179184781248341435964895008854,4161728521779615831,3070233959825105641224507431016,336095398981710374043719786,63079919986804681733871673931985397869485385559955565582325877,4233221783979519543471745549435975883314947142173435961862286287411319,25151356629110853625134670737807575,30993799838813286508164770856638691,91354736240312695242385743817905100213953634933109,3297019801138436470,2436495720376259463445486311799,297423793991242609477622136,297423793991225009503934841,3477194577924462972,2436545287220325404174139758973,848832104044926,20528235013406940764697864905398662,866424290089408,4161710929593571777,3477194577924463042,748377999280641585467269535949058287404388437655460306,297422907862856752688896468,10304672454430535894237585413511638,2436545287220325404173333502423,4558067285123275224,63079919992796474721823203810170675734704615344048158765652461,116242881006,2232337407897719323949993558984027379046901,718444254030882932948745075926472785101810319791692281,4179186702313957073244877824369046943679085689287240419262973382433279]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 324278504102073640528710982977772715195122919142337470876890561572221307997639977030482447348118669807954992874480088702889676739644890255399603010727192917174148334143414319520731664144260516755775410758095248669304195044241544493689228306957132165502815543664589115970615994758769255338754740739352036459187009674444190075008608660617571849782931167903517844060476171673794413754602901072520420213152180956230912456618140059047201065813372209502818244116996104678310556355966998377476736583043245871639655200441585754760533677138405505541918137115306634450765248214038953037077885378597947565587660535011319330970644285105514092047764911300006842768132010083650676516059399493038783053985353245242658403607582037490197157643789660487351263151964515361261105075651091132063904113610880109858412145564896959923152990822143129079840065082393807499949333326339151854728318496402572655169343583878215099612381281654756344442970151454455097869150096442079674140328984359386905547198576956617190019795714454526049214028567698533765888800919751317511856064768364449293141928869069149988151417224205234147808456238756030084946707724882900300168201019940829345486694433952873654258165137134395612863990533582065450507091446684005626153311692228443706045072718467674555945683838987009951494333637118644312336426483029585939181983935827037564859534163676305130310884999256901052943646956477541239178670018553893437792469826997094871466201593303316008898753580052486240570614952568706449763424131771824436744938473496984661865742165717391631941762615011079170823878978108127420959636424715616600801868966276684584472520954477723573334285906730946516464627608615235278118975962930932930940042125284039457284807429731454663021051593326015048836065694439225401361971305869970565709939854698631580880123472414815203259332471758027365758869498875461932014340143020747060117286902974128246992118257955718403701493472515642462046552835594196614075237207403325188590523105231777651803635459363995619415987130184371769958979229534834069529958844088628598980825441272930832288170171323351166406862106952814477206231107350211909984537642464252566784657978460862962963944302539255942515044705000868199416848884710054869751165288397881127580075295792861454294986315311998746406166996946859607215780821672604973759506792092071334010630044283625048536100240584234852595664731535456116055679603573828142886703706208517943046075979932111343257484384151148636425249199789044565001525067102838706252788172368351937148867369622724954769244447301642808256859617699154723873161303768038881353587808886052819618077448739308241617666855600493435981455388508016298282915766281493177185827800459279374932699958490663067946100282709698826219159107632347088874450183122733020095680926423898868353390100273669423682998090195246977422339581347418110937919175415020013359010239778604284210975348)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4558058488493382234,3733767409819642805337719970427,3179184781248305400570537843325,28883300220580402643788181124815521,25962752079892577412450068075027209,1227240468551460741290388404027428446436516398133156625,91354736240312693538485050775031529208774273702759,252568653958692590162164246796788210556,376077810211709,6130718568841423060262149453551036181415486448860338232249,2505862680588332021390114823099,3405132584231771081,1871918890836169329368698067918,11017597257604918234730285728123522866067446744,15178909119771308062793690802763163568914152172091236844091022078080345263486556085234,8430378667747906376168624543851391820825533435,615278376225829237886912341899195370445823]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8845963952008469047427224835735244474391471143929918206173364389050837080555941447704951062099773072200185681238637355321989939023141653596930320127679047536047408722041451638458267626201702287977987857837926675988118317496147630037901508985938329431733751614349101177369757911981618247634328373647702497919323945369226944883234729244242691947129322062497580829318472108896069733594204672815454380701245497171690398381771349538964197562266953731195245365925125315538673168610339407954428007969737768945710540601810511217407181534461051974613485272956444499598324343520073115484348912883876300982362080405224346588967017106455323040662365544534324003748776045628341411961278644638412092519072168410382523305167706050375373489961490294093741867004018645897770858540796453646442383134733824000914709911433068505642040761792234800509749450876345422301457799910176397074541295576386365583199489562586357794873106114040636483299322693766740809093501701336957664174853190382689132761375615751629558466707300960420655573045712538901268186020485590669019554175051593157302233069220425266021470020870624057003902856889490025364262208365713438922454919183362443394610543196665478147509736828074753349260580413762620030656078528424854459320511259838676108907029838823131516687241553568403715533497062465099267240993783856007242104455930295787736454231074347432192985339557439328827740701873755276542282356050164101982954069042955407062984776842891956882109865003434086073932845653831587053554705881788720528908389597802542483439967027480553942941195857029104783083795857476920299306714802934048708391226585701733201923032312561968487500780197075617033597031007655510557030228112374631405972127988948398160469600140428891904188063526967939894587576510761719114970631367867275356707513997718188419892377842106038002552597602038337785563175060034538947105501325652873218833599129062920547358296845557813325551694754888181375419856381000811690181727878829935980019805510715801372288058676680773736356758962367284884936904226044139781212765768389008791607668961178602417556829775491768629245608151210000425794030169618623206199249978280301276815699466194124991081674748990830247609296369404773728095899289211616121569791768423365897592490459158588319237717743223732211969143945094699710088609711890782362037752899513990186479289867422670825494976887989738004209540554280185828074037443326260220831207885083647436196745867461488735741331234913179458156839585024959423545875304102067642835837266584780074641556425913150775777071522151278781687735430853481790088562760417653946704820906744311764960774608414235303419209172313922960378282468221418133540382518053165266190417154510401205867936082013592032266125945495600739811008954275232276295396702229503562167816584684226319912080271671286792993608465342555792137587160389896826444602709)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [107114896523,313124479180596406437616781,4090308651047897095818109197454,4053725705950600335,3405119375596690644,309517775130387494726540553,4558058488493382946,3441152579250167097,13827670832345931437733634192648360555548187970,3404994012746751300,91354736289327313297475177831723260441417221578221,2525703575272458446259090333167,2525695102902987069333284625909,295010370147111160102133238,137392305621217718678003742506512669858378324647416,101210693113,3179184781248341435960600043003,2436488465492509421098804026877,111412485630,20690494350687168196020466346565119]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3275387179721458951342899192360855012758271488069098764714913977746507339885605519031505457325613591875041548050497674632418129791210562787666290113781760899433872462134702156729155001689036738976922524883084844622673015671784790696646863473746236686023066387755506012899882042282357659627176974570222009386590561453161133295406160387691371708631846528971959683618554181093518002549066427234566900833160303383430671084335030556670740386181435514946355737679048217954667181074059455926788921541955908270614134524122898797924648191730757104331347163928628062540065052290463457346332525453879528041087216140481332188789595198902671508551653234873358582844775571754209790403169761354986548080912911079052135241993653835651110091982004856266637738728087860859403944336031121995293337201485875731430065222267392467563203427104597519751839887785966745374371844117141828480641609977718205206436628696370416680186377877097909660109684115239157263011303542779429217453953282640830665710339290344454273601515846607160155092685374354674612839430519521081675325718337320295530533476046029524102128738264229546356942638711366657927010848805149762352509677992581054194892786007700916402435038223828047032125582874057981767850785777753485719401705084286365838828897917283440993184325417623260789812219836053219859480529304061122639982584805098561980891400979571314601782101325912383979771354064358823946109867041397549330245835513597700199738127601669410283231129311733775570439762170929672084469663300577345012630857794259462679992482635516230789450977269054942363270414388759388179526604413448355981715757932202398522470147367362599828768300263219212213323586674789410624460728515185521733525862262773346546245005356695612774280740085400008006192634322912057998586109609443421601195467795178546906987368759909079909003828359122245227748575159447729799676769340623197464431400536761052597603431394500100665841122613201535412505173042329659292574575014557557031251118309841921359609250764711258879937276437980094678853977149479546224027593433351035133245958307516708519708920460629744213496294217553898923604727395125759876854672398318931525140045056827535361131928078530903260552417385887909913853768111037377573080300203094384449667829532207482024402831109497864379992741920569081080803534781324333036064086005697128741022843012740759507899949749226347529489223853317602380627870242024377342867678010007405336319047430882289552708280870926547627722556405418671111161267365899984534257012340841991672833913964963769585743246960634964717625284067104628991590524866270169903089323003672261043630935856692349003744311045903547471970125770092508420058685300917678128456324826125736930988566668872830359402393445753220792207416951456960811978070391449573190259798301896365140269211916724082258441883923516637352)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [75532341398379903987441628529558633796921059410672290769935875,51227354451083469290194976410366631629032529497442297679093275,2436495720376259463445486312989,4161728521779617310,25477232090797299414222280179228197,4594091676042731046,25477232090789476877842319741460014,4594091682484395567,319173093982479522598755972,80427705902265829152585056978344517255,757359659109472688963027549140776734327281980387270338,37635375470912281026244,29856974723800044570508589390012104,1125519594793703848458850729883499245504003105424678613,30507269711186178832010646824689368,4594091650541493980,2436545287663155348335030247146,25477232093217513443925974993772281,6130718568841824588027215100671878555004897492866222694229,57259990729454504124246,57112416776864827711319,2535573237251068084749592993624,1101574350763281627884464444661924412395944817617805153,4197860683362312034,297422907862720413247053722,4161728521779617691,3297002203311972253,2416730996874286876257057120158,9024070130995807882521741159862954990498593718369368055723,3793132678712396568171096434972294401422441596352229052939118336815281325494928164126826920029016236540357131178448166856,842244648541390524245208079279119967059467523904265197384176244494634512096226670202742348684833578196991]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 18858903400701721290685760864379185479507218429261852466593852036673123977543444343779075615834076786771013911448975549171240858336612735583869704645321571237484225887783489520098477116144145479687549168418122238186194857759545386476077232459479735779446417553384122168625933116667420752259855246164950845717435254661498039635540690632947558597556747492431277326889129183231572196118887601525585675868042340151784215977787893454659243455380961504345084621760034274285886855525887986075948703657690333297377867726411455861521687825297732409705543351647898129054241734565993911414602639170860956665921825382693331281914653309840986188652845981186698532751168549353742185130468569879532022714423565289755432434193744825912819593194719304341922872610614135331448940741542174784135417599047556995285625628145072284856057977937907196160887954737550593547868051352895966978950776556019089132979251149979169219567029067698000520628944454479430807488943243945257766983948755699850228954234380292928175875334130912713749454161158112671586183616678001432671654568073881901352458565916020516470468893035524853208746835494033249993297121191911613517573566136263306215165394259202935625438029827774699780550719143853176791823362752933765379710995538202160083181008181535914705100252991269920968821265605595744425146631404082898003810405859828849201162609037276131564673587447519384340340142787475739669183954190448141474256032492627234273909228622595327384370174985651132048309819444934162704373283348729809261542349094557363073533233340432338146694950097488021929456617357322313418732159555690945435837402729890566150698055822651492371314453432331589240155563697107339502759995743801607697239074577405153450421419860334367021327233300424584028374063662517010949438303492551797280770233013371134403816690982558691639231721107345720808138985530756332518707688397729485972119650804931551103515830271930568976182015121192308046489449627015437911663356739556365264516769652760261363292650014128772705209654431827490788478290353225735590304259291247146442888941444695673307320525455514683976074155847488408526072554719410641696744404430083054543831518399056264923896241045280360315579634115235725293347910113059101286490278102004876591522953677924111385761004499847728232738362638887306397159516038413335718144457259468534567923220708623403336950130527384760199283346702337451125835189152220040575135588081129200441167574627122956772438167042255162582705936238633690523733256140157508976307869988056311282556229029734596104019606737219350047638115573984886866231829177286119563114637615650536906204048153278480087382758872489973696335617792299808470578237300457644368217309751703886789973426975882365764574281391191284379736446909166716900938373885919782418849448260987154136594998194211109484180056864151464413964130775817133727647930500566279176018597252)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [91354736289327313297475177830985390678468839514256,3350816675993723032,3477194576316178588,3855347388884230303,88860827808,1119225955967157794397414498466,3842712175101642864535919927479,19797810808792142836257160755454239,96378265943,3555496783818219613773263741272,86178111896,696941492394576847197334737096691457794458,91354825628427037418294177959440310968419721060801,24502240312974299003035039470789058,27747505077725803496247984981844419,28162522359211234857566392367405848812682987431771982128693404174877368820,50825546362267983326364541872213933210389164898735933529432575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 21740406141665800096302444912931670658873992635916199942229421920945070759656349962347888048206808634700296481519055737995980868041983415930282273281849230825431580044399025024282725791579678839565121931376076421917864231639654883454387862360287510668951876501006787167946619272096191134672224623840707652744857609754977116516643303313610521166272014719903434819863440613667174672650321574429179324743090854317737165204604303376089592968237346080971678516404099413780086943345826146261611961696968829963713370759302972394096618270073128321516753062932253820271884214676864734564586807365866029716721188359522918570511207126062624152238238328934175430071996296800891278631894936211251234253204370226945784313576952769339272646968263163310785853130646924132607924068909928587535823082325514634995417351926493449748360588790997121697017566067956086649701304339740443180888811343897285889105200932748323963614800643039943318226373292871648787371738822686586410744160547343155863763210817894947439515477378442921306555446118374448065858612253292185337755703752739796170859666489274926549546018164657581695618113551296866420382909745108434398641822177602519225767946193632596804877048745329762475708946044144139436487023032154537778911925638455602276092874403352614149745015370440769680750573721567068868017382540277834296335864378731518220607113660556265728082286931969470546406312760587473047601560086702598120624010587613907844478006930817812512034606346865483553906045952797275110129784624943477432527525193547649193709977118352616697788554947204848853480148022912007122779717078365788040935904773343447993038253476328766683424770354585166123747471885083702338230241095984170448068319656405348818039477480503852223090208754771939489270399742583251920759892929961057674439798172940928420071438590553259718183616852678264735928959195803945741487077869952107024540708367116087074316506604232729570549410952372953780429265678093745556418088859359403967325916975220191746140258387672333937264736678407401930791645535468687165685985629705823828518045001336062725616760237490667866526067363175476059792070666841063721888699055345080048424061677139390753398391110372694867200351571196497802649063856528853983179390729813485031952965387802572531446688223672638380142310524898405610894478476349410142669945233030010080936595817097444827582527109425503084560960972971141392027937372770952787514706423004211114365402850669409182655480401062114155564165900865316425787373646381331252657534800929384858898575419095077420265830646265689963916569749990976987908121787669124438214659661992580451108724975264479441416211528981799177165193176898305423260665409978246667947897608549234858106694578996621454622021828743676245937881130093756094754480424736274308695689816387790309428)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11151701207193275549008200418803426815984968223,25962752021863400147132925538181664,102284239393,11374681407339315505318090421474040430521131555,508035311673892,163514354623470143546391621480298914344,102284436009,29938104376723827339110959797412396,4594091650541363758,25152713539559085437913798896755252,3110013682957681929533867336253,393664356033086,116243079743,25476934987603656580894705579696707,5841918321912274603036713589154372,25477232093217512236695176133124682,114097168971,29856974740725743986936154312680023,20284846164660977747105090399445592,3783299521305122776650426032731,2535602259293131190792034722397,19959772941322316947979109538439777,3783299521305122741461758976632,139584825702491341021781845503197473859386382164604,25476618072538994457226647624917641,2535602259293131100600671019660,4486009690011673245,2436525944407211570102243238566,309513495017335260598805159,295012731510465797989474984,20771653708129330714904572409160366,301051014280030657087873712,36749823792141086237362,27586543309564863304951944952029879,301056916103073189237760704,30993433484731068329155527873438407,3477198975971041992,1881891328335380997083059921754,229723062540940069832467293,1881891329073827317545064670047,760352814552065477863629554322615196275868384168944600,142242811982918921434752784390647948253,167502525477800362327216208234809533407,2535602259293131100622416815077,17039108809365186159481515733266382246112175085,1571204586333607029994177416926507220022483786370094732869900310865892826438837247]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 31337921904316820561518039101093782964505320926014795881490071145777668751656509121537609646457784085985858306626003420347708217618565360913873061363130618445641993407867108661149162892307646180959346966029495738068675643907219830153627592381358602691987650122835018972136422369983983287767894897698969408928551897093845274517883322479695400872599900875640989590571848893309900741586872302252992443977594912773482834005255461840894149638159047362453652053100491234082367827909168099018298099160315948323395138006146344908764491318208938026440670107547009498175816131633770827574872341785127149690172681422253737622975817774347055641476042604129357675341055216659168235124334741826048825592517696214952543619002309764579744563252228484351712973397215160805074397129991183458756301123466910812321788028770692133658148058558037831823786917967759701459483535082184093314820625817927204030972902152387355203270513655907948223331890077726086871055506905130923592799554952798838142670215042811917345956043689273328310439487868855283075793130663448566910083093249843438240782559205642111918932075677194416826854465903009863301303386844919329480974497139421877308328750800720631147880620594537014505589282918228053031080852563660778313661407598112825977988181082241282420811243453905375340331679225597855674184988447352985093728827062843852687489344055553145246201694493712106770405009000397307431188396814870445422342694318592481678639028439963407263233992095075212248590000380649563694807069023570288652505735504349903548092736699777455756761747493773239793805661917593050245622751767693676511713564019944633376612959480966478761203281832584876888327782855059671785477361206461575914348592965672230579680920465903954000276202387227509817745910856562535102253709384039292976337093873451624083208180461805042664250742953807950786014576323504074377117513293264880331367308644522460832108955238319878539252425169453460257306892673298045284757961220943316678113952353081226926922682032133755484528032882146714596040305748016427397400606704085474703152470663596913703613169581346131932386656919868318879814283327978968030299833852400411293839069229980001664456866222805935437493717488877426089026338997910670380697134918064617852840047051742711038623531410767545313827848721121316894804649190819093180208947830557045544724838638922110677856366845930335464045013980495920772394703623752841270982666292888109940366563226183191967804275241647849157427630671339014124979475677225646000341437144067723899800152348596723058889927533621438248057678616222015282922571126622713482679905151989813803680930971474362416481520026315268875969075218574109176463834952980128152733788716907017620548938871941181006415816374363380821082438429961836973149785761944166703653939203454297381552856265025846152787188050397422141405792338234303383977334582083726159812436158637953834130221494779203647372188825386766969362110371206599665044699080043790539717597064739832372)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [84413118002228051727808036518541370389,1119225955967157794395803690007,104967152664,114094941209,84415876667405124492317482042158130229,297430878405763610013017169,1306842482686674560739834924410255950455924,3179184782133857195900167726199,4558058488492598392,3070293205454462146271476524208,253892933046530586921427729203942368435,39109007160439287981272,696982703006201152764478089066827624719587,760352814552065477863629514703698235865241070698144996,297422907862856753225901292,105503958374,10304583255039891482117840882279803,418008983105954594116650774947952418204793392661346855966993720710,3179184782133857213492353770887,696982703330798934585419080196373282268554,418008983105954594116650774948619060621943432083043116749161932172,393664356099469,28042365962455753663887,50021979260426796354915021662965329788984474164400538967319962,20446897404693249665914106296051100,2416716485041508486718147175837,2416681425749963730719315994014,2416681425749963730699718370719,139944491445850604175865709458556928783376467895719,2069125490060475894263193245118615711458729,2270637118835467033053346847360646089352621,63581030906201957013452676970327085801409141450162,2562386379294401747491338603305148687046836623808812354544305859616185697078221228657825959393477885601131608378638247359,1034938621723096900300699830451211492870605734444065028306766203954767213821192537124002768371,45278691620220838403917648516874462401496113748898780958532318082759206399]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27668947847943670863878769735188378157296824672369270358517830708596646462348080988813032305491774812339946316494208808001112683136154387921435697728380216073602506613219314289177908853893491815849981404238317843624058823574967668523481882431717022765288410796927598662506615105528405969131526005969294339121914220609454139575216422736434811181158017402301258222113463832327350816697994874628123752552656253107480259431544804650415327133271951110928196583350576566455013832104500498562268157622891385589051955190957659949497034750443094716450354890521168808864321601492034388246175242125251604611964177030276911488913055167355235959574990299422027897284786880396769864918014559330523207057361738043646746239142188628921529330364789030860220939564066822241296711455758837177352869752802059564340290269781070344057495183191538025431390662983674678522726037551332661561073268521104140733934788022227560109918702899511067969320964690186821707471880279104422229418142206338359177294820998755250090072951795374039888510896562681704536701280950777509298043770646227599740201660462086331510425859314420789354632708536318756158204354914706607035367353308729740299852378586742080357352608949817730290726084306067002460306364301773876541372523113356977714525452245323239148182587598212170857404895393786589678014943628224211243204110627128776052792821050312578734104344570497458972920791973262151190536307490399899871559407034798216908588057854894531899133039275704871581734814902804865847063709222945207103916697185618639438053780282150681623795068350714616638904603766578022075633104309621393602033508039940501628898399914928343479837593190307706757274481771203329583492945823024580877060282289294076316384545165239299122198326207188149124176543462611610721809427934206894876509021027281408996545068885865791831129179070823814264238975295551953765898311808877732758920333567325755265638417560075971653737801429665569833946783114178905270459946877827072218972459018494154753804270446100375286674607252992237239778925901838683820346604207381567065955220098796118651901183559658905737919303604839892754027053127672541460342090182878852200763360122418391516919010855102400971886936863895379370836896603314145010635423905168414510020472371363746108873466231260355862077860902281621667115985457490307776330134101454029338536983188085066457032960571889207648214199374415147077689355138121141424300213008852573962968972495930419378635599084044398980462013930613714624364388679787174529553683417206784679726931494145894580385019901998467960190767305758486175137406653770017833057824481071393923443891613891789796914666754885514515718513079234206519873295644881974314708774734134899129789674152157561044683256688771070936825790606145631271911503025733603605878590660640937680978521601203139563610103875150648702962285835388521888606668691410269445482921593796)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6228810256810520394658853065621975043096825993494034556516,3138925056693471419845859107974511107034830766371102959340,51026413623791783073045323648717723806625903984241001633326997,28884409418483708022974880880404374,9736121175700384762275386838558629,1882538761768054798216785952554918754080296492094221552137680648239013518202283966,44998752919040983928981522050031649140771956396423842735564749,12750207559274655151190157760212402946788321645177165916540416144290844094980771219355245294364671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 281582272209956254054615562732042357304467872471394713380143716617566127820579556477996137752954748339049974520768553970521619101987648704499324779718667446799432813452154354837843697260931080129866519853409737538606863905220952921305148117431702498742122955169355327315845416625598189801549804633731760708482028807199271368863195958591402656076354393700276682146151235998982516997364839109473658768015134889929270022620313132308653808776873151344144442435349781977776379260908604838368477742120321805887911603047335403482172787944252079295576487617686413991158433176698231581997757095674194313249404674182497988077964137791214778474375698186755151363011122584693681564154526951902049936333672318956418473931180823775523565647141913500601287645407642348066112361012182020069970278254393112607539931251284908329617359980392930429670104740528356563911672376978876686779260290111134625722530702818455146924653179770363739241987919554578083762617082147170476529984010702905846913884355326777236309431861773093517648178020792088591074573524513889602907292456081159533378159542506694242490648809680888854224975539420270020792680514665119990444773107303898627094245647782879624899645147426162088441957836754428451137361625075083944096589936150647431073856744465737512241236043453780686766095246013753336309175290403556170550805313356272954785165645093521867289714389191100339034525873777779678046497896718443055423951323981002618524045793638901216756461725814552588138616318346829533631506503702172512490651636088906541906870191170002212201974127942753571798150964414995678594231625219966660866419611304886563822550533879524850514636046473311060635378644269221210283233749920335271762170819177054059763978634596569134651511494152225345192959067736406174020467475072052849315462129288411281018009584689760335345182145309453862200290380112166177142223570171889710136430137780503101416660990477487375289213260547548258527974091793641509590342771892477949611195739735258133065157509956050471840999531383768175664963241937470425487588586437323274965737299552381319208353310619808618708389132037327069149334845416056162120891103696052571688261341426592511075304178304887166663690485209914985895766627911606275549576463771561349000019210107622326475263283172487990010598632469649466383214616880816792654950209084907218612679358525008302680439856240880331031937086233911716221410814321285852992579414231580219650350639118370326850787049319949340971787390157233758913101456273042557344528058169692728938850098784597898688852664293642941209460364843389647481223761515454644017224545832743333191660033916449614634823929955839196595765949241028615401307313806518262750411065448378636783955800021144513929133372242746345535424092049436)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [116242753648,3405132577786964232,696982703330719706422904815858779738319245,1747775317402372349163719614409106594900373,166173459533265149690030253855944026570,92816505682625180403275087241004411221628167825871,233964330687434276836663131419840522707,71514873682103579785462201372789000012655142026819169768581593,9898935108905744071087423971830234,3855202235630463452,3070196483124643542324197960157,115170388446,8600761843356843481542505494292960,91354736289327313622241366651574714855871644871139,75109738728690418756195016480969271780,108808341820198209905568230,2991152077334816495582800194023,29856974723800044552443613613894121,183036322654162629921428337663922542689814982907339886213213696063453828331141716402481662,15701238280812085242318938586644764622248815103]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 407250762583094269580400645425161304636006043778549328094314675677234437248114662056554520129591356468115301492737926130099944625447421387112131016692510412026487198853230135092709254143041735891966620525081474299699908599558863473677356937765538755091858606892058277971111222052581635402470814794424605821050205282239869366423118075325730407434865645892291660398722963413550472174973591929182240065601733436572410281506336472650102403820926329870632266658185563957754462211779685257044956234688359592104934120737089866052543989896112280744533253765671260179080094346229702656663573632571501909404073276824189984544287681886172043909749794534621245629470664432802291970445597171642189316779634432724288892814724012106129350245255593560808673457997896282691930365528356922056769199460530194933946553783328267215387806175714227211653521935389081954228022022114319885445211433149968829582076075898007588972194185901192804831340562194548259257057653881955355638510845053319652603886996397203585171752320486148295588335660949938801780219061279021518996018346004516066628917722919442135427639582796275554512639089645997307613878179921126099070363629569936410749683160629534686887213153413272981192241799069973308182295407999793220616849442493088368364548501267926519260906805582664833492325688232415144484874810495832425825616705401682090910140890229120369804687446435190580232064296465094009265346883122744624360279576628156008471075897409887810839751511171112207228731897240168143553591041025132705607162919737117754735843284506927696247368115297748474081044277156298282363152440954299912649555342147570463098734539355478303937250784260884632257752039394254997600042461021798760945572531281963320852052245258183070259708450038095763162336475885847113362705555710716403061424734591763606099152656893216010837158285967417765963575713654426291431045980925770064781786770334492067912494762228006078190161211412558201899190018596057224823325983002887591907257315612204209609747069162390288078690561466012657628333416684448851558085382966632844339250190583745798048260581150861440144492081464359565417599974690118506264297943177660970509208430291498447672734798515843062688603681046414483800838579959529647431181324151973319501791559600779773131005523146332011078660390505572583905491092845419535529079865047736237570714247747759700235630613431894676035059473630215741815589503767804445446510082596118642887932989262091066066324995473455391595689592717906750362034650620939738810550112744331528949375974112178954715995103308084343667176050439968853538438234651073045440641191743132590791774884811881530345848472578293601830590637975643467620984542514966298898116466428367026178260912102758087610297771467876856699687879508368783253470653142736969394777565967869946831454240715273643237996520278153015675141322575282853942160)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51428221706615108889237477048302788214211099905220004847495719,459410703171527897864088248,1388518230740618571661052367214966217616065,459410703171552091414866627,459410703171527889273858757,6204290328156666172925119432018291001270155042798255385481,85080734004733911041514707424098823053,1747773322424286366500022733507257425111992,1029134182844860465296489693679186443938760,6277850114118228838126320089321505842083854520663068290042,9024097091318920505649698689729655603434688421993039539196,11106800245709551176519915935280177336177568767]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 772516199021658952088512680977014225354069972587052832282073915715010098152931674982817576528745060995094874229630020862704950519669552297371192609174419346395438122371050681242740578330953298243054771858003190908636534960149459117127490234680580781845332753395101360343091143812313168218540421629216655792036229723534987810826486638919921764650037175778736172127675971108707449135014978311517171726200601842654947035246845835680719480075094117485939753862956752993588399269267871194532450455252834315099761493303236675328886327084538281026477736060018102355999244612677399601332377114128839846361808299226501434171414441736160823158907350889109009198614084319194446726436733468365816404103018821441519145947734713084114389518582873186602353970535091899246257217400311643819764197044674337394550197741439731027911974489362978545035199361234392105023922962899748406040565596840578628227107556511612190384014120599523202127028029556433110525613551481242114441897227768997478438188642864141313529241933413577803077703151711456737935787716755455888987991037779206242238079985988429591825308403351566492934112628042375661530589586936726924548095909376421090374838062038729427510699273739238704921811088901070257860890200140794584061169540091104216496771925557831947832068012627079901605808922790823771262551659557012933229527241637519906227767404578451397932887713482196497688806008000539649034259551695662767020838265215232656178260113842452495499617760778401504192714844284854004207183444907338276305216019625205973519762628187025257707131362236849556801828693172520958027993533147089865049978944901088207111169549613069123929520459663823623057688778408444360697887607726677411207232309872744420688875861608667208204581336983138108849861515620743025723099452151006481635233686342237280037226539935664645039003210777471468016315236473048596261038597968753976613413735281169576421715225708580920370401859640121255321111936031016707698353851648476134182359587085027607069709056011348374329747480963105570317911364314108408719689307128469667710530070838008140719404694438058481066252992928456310880412147220723283489977360862158941716862328920034012961759951722329686047670358021390374318755145711447580085726064668463103450871262808296353056738696652882907791126387543428902763482042240703261208149143320884676841495244299479699208574098755050236569515872884326357047382886887848108513750811179879401979801091437147396828995538213724628762931180321415672365768106350924080099644985143588152390729903472551735864933188898251544839825113203990642268439176978750100185273070789360925322403026494723000333121988390433253669901655811911297925631525310289150309161686719918644989807684419406377636191799198662648173365740118013398745929858969522177933318501)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [91354825628427037418294203349539304382209302375435,113023101965,12668217197626220155342313316212396410123201554,696981374102783361978372308610254248520724,83085918475215906520611185223248292888,85080734004733915321735863648983723035,3773395996563116707419159276572,102285618205,83085918475215906520611240202051529759,20771653708129329976184471011896353,748378731548074290530990672007165665358028151826328769,766339125258572864857304155104951068346104463014407364,115168160983,4558058486881987800,3109854085711353904159242661084,23205196053572945155724280219905259,421299389520744700845975804110811984644706657958416765917670583727,43119338835974822836695080267181897560535141264817,642515589602803595958675721652855070469557,1279407805287889338750242793368288638394305894078334716412880945391748111012300471910930329022,85080734004727866412452671871337377216,696981372966661357008612306674601079778754,93179249293645081604780246942571492957927222291914,1897363773988354099615951827665308427637687859163090179332919093139658600026123775]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 472733171068301333281170770403637706471685896108783433898564659559441630081162910595786269165859430298218176957315346491334777467537072026721935134533488780877689045359175350614382448285412180865934953407678266643641416785063979797958467452713407014578248572990804027320574251379782877720712450544835012828558486420104001149353972464484308647870754710352851700866904326849506304117188296601408887721947250756944699325852581007338785101176737338757513303512889412999557590414640549086468995869321658528280412334231285442009992418179643858213352613058471111426989659535367825970300258792476484704597340892238771787049774833049448648624946307337054284286683353180381297756748541668097665865894209731732700168215523753554353855091194057516653033301870725551196383315579065702612757944925665742734169815084034550910877501579588119621863957364179601430328633951922025327050921632366179458400108523099325096622120237651100189221297389261209138449640815878788191791191942091335016985057129651163835092752693591064315108101692813028756254589053626145245773187849941645845339338932014802986928732921635612606097393736882195984266655013370227955291315347179523724393333392034470316687040578369700877225316196528131772432085070669768815311873902140479284746358997036079840723452316463559912249031670956433515178944710431614221006077403784478066407036013632680440460760621535868502384801225963865868665476128931775483886574375644474083726470250341615652583392248826027895618963827662700310741324111587814476534148004975032684277272209059860887062295329547104524783911038742894239745335316483101124793044145136793034353506451713682335627767101412299885047385652668119769030375890355919024442215068802693354711723856453626182499971422673943230289662601368893119817804964838790907943182482709313666245269004007585743471323123291792710827733475929654099113298501440814327759280859898872776091180252993738138530039258825435000816378323925301497912935551890927145110673811707207792673623853558706104891340925840522248662482707467267975926094453164278894398662489103583139664073150147582858960726571761855563678161426445157329550428638359345458291452481103265783832401258971933755293011524849286144740558850164395357312905442374311365953780321618333325417720122419933616497833910410819452221564933929994050947591485299678233424655270042204030019756972446094265964845796097691862994858521501922793040936905157742033312667692103541808433083449926054499135680601969395758244015370825073022814148935569130140383469379939004503946256612635057452850581398156017151770170559319467109916960792002539897475674834263607775338579890523510222512816226974241297390413900660975494012052578985103264265008042752396225136554086965370822968516733949896824480336640250765450730976797221396903591551434308489894245082535585680803302476797)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4558058452253814392,5575801601938799057626507395550368768130526897,3387117599499919468162947460802,696962762638974782829834699979535342907115,766339125258572856216591807753114031976106244504465282,4594091680337702787,2416681423240629899992465551240,748378731548074290530828412730336451994636573816041459,2608848266306652492151536042130583193655092133516503611883690655641744576804270079]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2181225710112677068870374220124690879627433051635509320955979044545395653266661044066212940761325681181038315119619114466666916221741052056554375768278519290088749329611334842630897749923730113851144368988825929179763168033278290952398538914711026444902167103897294638153784700107439584098648676442498479016696300559345666185175093235830527957051278877394912898358763526269574391272861751791635803405566742186872073565432362177794542087635058943220993335244597200629221820224951538968770450010255014035050048338361072784878186971594870107360672112154475761081667543091666277929145226832230477813369251704636802179657328077877383960990460003693837625398024953916483932618827772513354637165248008335890018111851395484945336612792608998918408370110648849497352363151653169494158331735693551604420143281084386393695811552465452935722579211340132735279673930427369166140387325753959950551625304418521150871796964141891362789866854083528277179898474727953560369272458403560384679349399215408576365132921539030215882697455064934865268969422802766402560181235703873332332573962532699649638072434499135244140736970983321150149000203746652693091476500844567374992628066284096126582453572630860788822696231342361571240675929047983965026415999860527109585279437790614937994739152066460049850040776111449544424004316763756081637579519963631206161528438279910797896643052080508046910545605321503917648971007171328631252328387181433260390793038773320683447377084196534716841035922512854981420278345244126028825571530372330872390466683750890307580763107336429773040425175712535440909819047317428543354691461259931565292922418625931441996719622045270020754108813273849895087139392327569251181229208382144602978659019213773418987399536346425186529306146810625749572840908033874845333229898905448975984169425753777763142965946641499131500386959519995406785162121845874141094296633604520146143102434723443916667126338521479934686177230392956981486973760351124256951717771044429227888761726235142890777866210488077717406421396338089430858251105755515179541247442086659652078671617711549079109186916830029119440153085232182301128266722398479957745151718402922907707991579685796974816735886594064890721323080171786896309712349030987724716570391980008914557300229287137368871735360178939278377671870907665541136850704356282154924390344103957116314254287564645525587414333783708342637113659669562392883496067827183902544145132784092791537246357447497641740216469642845530991164548249790336461242981022463668377766038451031070761755342313391429277503899701243381665680367441711890218311601106840959024016585428520198458968401782076936416094467967908334708112297229110383554630003937475290992581371813535933208627616135152219373078667867488080910586861187854075636873451571271862644)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [85080734004733911041550745017210810418,2436495720376259463444412575833,748378731548145075246215412092735788932334143963312370,28162495493071184253646658670814680504586170987153891808330449979909779735,748378731548074290530665905843733845906910516446474570,567391755514207,748378731548074292526211869537587788302567155334296015,1889953079945855037375601394583398333070554817663853015256586343051674496483635711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 590976761682335169328367702030443263608034003758972247418154538883213057526229231414890113463764559634673383485918194546172638237920418260388718432257665996666344493630417139411232539334486018743100653211736782528410119274090963518930516856403534684043173122899598830449262437634452243702501492531179198295650364573993833152883862190985450996473614218268712177923518813570582957122918548528687389865345483155949214063239616571319358404613381942014448519275359031022570183066666915366532141061148358314752764882359622518318925642505707386193008910190117519627599756510376685246165291739223870988150507006858803694579316664701322738550637731828715325458012414608511766755922566188327341199918968448497930626830364918692920880544023095936731204159862612426491465577906555555246897499587241312555005965585785172946986398893905400327875943082207974355473200730561255288956930496613713361711718580650131789718341712660249880382890179579798715090650364742845739136772042629845783508954305505083328965097818371187255264733547055767951344426957405090875499626007434927437514340708466822164289419640324066336587978655323780233891974431284390997153140502423261602866077251652002131562963665108047686212927110820614237876630143729093201309967153650637591445895188031368193357867438871399147812658628847501674237057247737252438597324310384369254893844661489264992368536382356146741440817421599763495158571111843953339466918134503971698902316832113093880049140181859303621108426780493680512930624348607800917272994147354118721031687977135720333116592698153430469228171322301829206686901854872000896266833432149996782874572172577288239144820574624128290788695228803808977414903652279936652900369110004497308822355281295699839344487611723979766715461339187368558330501960944590761165142654304161076246713608965493599853523846689808223493799343277597349559884673971069960962853322021537458033307587255954124041398667124434337047506782996389346528268209065957808977201337397696753700524570470917418952380984152379348603828877242697147339177344990967425580082438810330157356428482773974571510241207746442297325715399452972871210394849223443964018916344420651387577150124848947567988394876530056329521875319202162508191423666680714973507246975876069369491660676134475659409089100238734017286677146264092846030564080563977800721713772106948983697673379191435919509353988652015452318026166565531517808247184753753393297916480288501168304051086957530685442483543596539274113190361892406459807729472175696174577238151066114699343135506941184420416575037688130845253560972667737462960416252300358195434125237351732737603542668156769712958646992704522888555163514508191650981475578977030729475333688158359396839424528599688053152505415952446485669061857763790589)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [47857481859109981452440282353535562300,108189102710,1361291651268710394166040090168356626674352,2535602259293131225981238653617,29518267666326742807381,20771574454575832301632840857826134,19311062657428357257337145840874335,25476618036262660111165412687459168,2525695109101813856376252478306,1393956766030518872744609354706095440671587,2535609513438380717724418388872,3119751561396466806824579052425,1227286875599762311500907668148751079717304770826777492,2525695111463248951900774839191,190100293683600364851111315795809743769,419653884987943421630396504026652632761756156646467250540443513757,2535609513438380717724418388913,1252323525821113308850080198654436314690539,84413118002231678505266880406065492972,33207742636835680072687,96379581424,6130712573396331319565653252504669294930368895290776663026,3545741969645007531852361315315,3477194577924469748,27585275527174011430884148840641525,3733781910583041524623104553975,3278886627989828600,90257985444406430526633154918093685103693494432767]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 11212440097567193609179801713400818627345326939353815829698643653981011746569799410365737383833776505875356101221702747714305670884416120974713804540684262431607502675874113935899404374337608767204130109514060552000450594713845930058503367150750438172031323867281535829675229585336943224088542388828353804924140872569106881419326591902356068220613085087161837801635284898501212134542899737702174210272215636881376245295683728071840396608719749232371775238291215770957489507785206327860489047359262203984758766715297075103071860031101893500415023942023223333416737167331178619130779496788250013202600118052055237759319089188613899823989955567719675692431878393252909537826992719957583412073696485926167547673684418210315391423280553198625917723305494751613210241646745554426672224259329971203083135999190152438565161587395280835238858275072368653424909028522159404378268543889525706112327720438241886795909766170891188794598037576298574222839841972021042526001323479524895017433999384975184897500537226514719451947923403317725945686954048172639229526806355439070245691123754469157670690341583712134303240601351132368414795517606377918665607723406988614457736287880042971957662635978904907919413494979452337354840813511219375074351508422399548062702425284416429772167663080887445030549713285094638860230709313332119452150481638509178755354677185099227831853313649262007205047966669115050357133144232332463687639398403131111737000022583661106900664671171854196202601808505291536822239103839287099975664290978226663902628940283228377226363197288106367807000220814619469247574285481493392806718376571380651293469161876288707194440900236813856006433970626878623059702692900158044211346820041478027050374865615474409471797581369591663446947034857247785527864168241089650886484253167427534696780330865038612782339256256123499222166717894225641521711847672777408177017970796383819134609101181244431950197329074958192041782081050032570148607405689863114877567925790734184050164504016667095246912602171335448115784224328471080196108132248324817190550687046886574214376826453305502168437458400994376380658674985499640378489220812420970454694005039453412289063369242017298468679697694948109503975646251666776805986111053722697630546900720947321827922741064400352083007062486501806160384000084426505925819788506629754451436723520855214909528319825815472231741253253246058712383723279899438643562311803862161923020880546104030621356115847838002191005024791238068760450800931132031194181891313350125320108822248110220724915737212282613150397195032245841395024229731177213178447305388180863974970648106549000635578621392253871111344806361236564753570269564661944989008988642209352082393929509842348430394139886196900835977755776480640413758501287898657701169543419528928635337641016141563588050589297508589422293873615564465367389915009690777674336512388313391101)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1344917548819014739066004881477118440977409,3440877671008908292,85080896402660028639841881043818787847,696982703006131824495057818981187177657357,4467971070034228239,4449958879138984978,206051029296172733480382612589713798177,3070399609965988300788579677228,1143476699813139182850683373950021993495955955168982076,1388518230091056512478610488508904948216903,50222871035880880879362475193192537335745711817143393745253513,8430667223207046588357681964248145754792047793,696978715322273208258412699375977609835698,1029138175072186824816761927215178785240250,46773628239753619989043458146156486531266333029576,419653884987943421630396487693098695869774641838231943828240512241,25962752060549764298616001279210738,565772500379084623233444815044285068280335824907056382,27610315342123759875878164326776841379200752954752127415424648432869356871,7847305140208205495292373619996069075058060445205958341974,2069078974220873482928548183924479735772509,467952339235442466562087040884320426948742959335342607957119462943389852118311956093811574836190708652134360119260541,57850286539813209781630,18377158923919424915297082396872648060316857758,3179184781838709303914417501599,696981374102832854185859927442766586459554,4143555776949237155,11285521993327175760204038892090601987081549256,696981374102832860230489025515912459892170,49620195625686158399784588353149145788844202241396761979237852,3783403489073273679131273278941,3477194576313595358,748377999682169350534296038936861690501293015352096225,4449840131882399205,739378436279591856323115929128134375670678553785447924,141429916312744954020008982670690098243918251699444987526081741287181797083137068520849244914907017178129719381821005093107981071451067004415]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 720740621387137105640202573814554976456228903263373863192157394507248315892459161393579392823620622419398259851436003203720163592683162157892637723878712948087818175886090161709438799198565086765051896249727361325205147875868753841003739706975427564799416580063731059323302669608405096243523063601266190396838836356541085942229056600579098113392390224855450783733089140731841473128922413320189059636427101476694041747111618595397591454160477084756620630028737442470790846097535573989843882038566393150964345191568560817955652738275097542651008228614726148709407402160816226650731280392782850511837855848550441029110815029625637783329231469992905282147373787045414566449536327134442980470038950182339040370269571485673353707941296958442934833351546210926090692193475135676126012643936961947185720570059696199410737734720630383937220339832829976415808999020362251877934570838891491824431203649782369317297171478125692010348161257772628076491280284282768168982651023928759113144309979554547787001630256650346372546818036511914078138218181646136745591044919597446619531717498830882584504346550652066873649990211417588966247255277357149452048302590361632294415006268843815939930327927205159266924728984162298622101995232875285152145853809859312964332773351589118421422400893414055894427611061315259025996484882922980500125530618023167191427077441651448842925185361470454914689459846109176643132169971285800968258586430582281166389795454900696413075752942952574470748356695127803379803660143594547513460092050066529982054535554590215386357924900609754953062142343404736252056282371128033200547875125369835821047907105910987159446590524842703676348144884585233900469709718758845199368608786606423838411787497217356537378454025312026192189348822205858215816916686631973076633686350069149832221427408951298307634211638041819909118097495067191196200507865566274949166286755754524018958940398564265987592270885909696220656128447167960950005099036543612331985946860655007291654229694534550419716460016445020479729695904841432655788901944257555087459567798856845501638267910517359913952021864134787609544650532069974620028271600940840346419668513647013959549433436449917651456451056482689044265939224797775777890404366802404844422983582601371610539681343633238716517955759259111306154268409500123549804913741704729389089667728989928238318636871651553424565216455029224496587007792789338060074204963021783597904969365142958503180669609476932237015082054014664304086267607504743473948360186476355874158372602338039524603066278996010646340269440519714636488050532946563662987716545827130229767104919175162903741340488304943447947402046872030096229352333729134749710234774230659153387847753199836086428858996453981944127817192751925760743815123039415387673327330699200692470292889583660001347349761245764)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36454639629449381001007,3387186512698982193708495615792,2416750342048872217323494324017,1029138175072256157925132499101254870120249,5841967860068536845107952072800061,3114405127674331008090423922740340088298338960077605189458,2416724952245188803117622114131,748379096923483627245783414159142024227455536427841411,91354870229920758279964119717439410437852329818037,4558164037853525942,19797969280835569518417381255985079,25962752060549764298607202233399225,27747505077726246326192145067980730,1143498617029484713418190698875226301651034113960556478,3405119374789261248,30993393858553617006988345959462851,6228810257175895863887258846558402285588988201541310232517,71918864224110711375746000257670646989541924716346761210771410,1023772402453191560001810512641362027468519193067403226,3188933404174858203,15416364615533355892062609932007390,28485177969183144392672,233350577923548302643279842,2565253571358393237405417879525,38872361070713936705207913507909768136058534299449815845155493769277847543,184030969126866397200855511849249104842211226545093101617028529380866371684922266019936255]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 5601107007856350946164525061605640984555600837484363037020654778649112829206475710337008504999159846259038157385365106852528212354830601485722594237296872107664354725855418253420090900460525676646982011857548372539683494052820295139132312601827903030650595173119804929237282128791347409158296834070065194699243002157678267885433419071217452211415276787427713670099280458509800047593580634275909868373211250363286664205591778236590010601095138187421576467110435924952067408660874425522859961468785857680728513277931315578102905261601578249048178018292024420016491499171998712115695141896800429820966644480166919916649138913902274610951654440462882979306450009977114114251226008431365200534130331715837369909085800661801991940868609821440675722372148444664643616468525440287528563530104109730584505261042565301697014259062521041539812672669156199740231741838396876868082441300882732682530958355384147699060969436436001542811247567854062538635414647060585023752404643617534815394409176542586794839554607059229801191108885753993897133288183069239252415962134591845301021073845050323066924280724527480879979755394037748837249714481500750739017099836001084285604561121419558419240763881609265789315178007703652816490817693361550603659653088479136577494091328697807061509928779900603010262012802219620007559456570048048973785241385500530375294452966754122160278330183331706261432327887972324036398349425733696414384453016761593807227772437009370860718618658810829793461301200282340422287787151429620191146484978820858991387108035650306773706943300980696999884253741868826199369095952144233187299527199579861387979774940251746651999375054198131949885167098920002283422721145985227069456217025276073295170628145171519776381672327195140449387902701002379367951108280017087088988873575812686170689652242716388980910656918856281643199842001100549188777066541986174529201377051916813785020462011932462354830859838243194959923635305597186951693586145059484372652665935437090909604379636152914062876901626905833911609359221122461119337808627577467024879634504845491737632794692653109698492582811485721744294389516783631122642674632443346162115249237090451179999599003097527160987743010041367104206880939948479969415147658425367014618316481435112517545410792406401923885109608571014234570484982874494736020549767204806420830216332453393426701702577742654359013479344053768704568678138748023830925485458219094106612339524934502337623231623980290179711623445193254752988247988819963796660165012830783781861746172853371321935550313861298667589519744026020652229625524542316234663677215188808627854113587721458816740797976592526771317836640179875535337847827241960306406411849458857506673584530426307905116037798507294523221648502610876259427877363609140726745400835099625723653506048422115810344)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2505885649293406934010556233747,50222871035880881147063973714423795737395855679424718792440215,1233270264150564936292729159159581372734897633829337542,112104944350905559836908786412256982938378879242842330768614849162166482328615549468609055977599089151]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 386050519024276279685679224168879712479213103209326675689250719373776623156933078513612442012345068515074385364343247170657244751262027554313974309683222358709935968278921509987435943003015800449064563616489990385905706317021415010515515571382422732152971114159636554400938961762846622104609009183823930721846873650159599210104637221380475545913868320415067999819916910245302691962093402158979340438383396718324275140250655970264951265577644003523140048341299241809792497734898964969997239581630876755259360844378744817219001350181349325452563566241004697313045364142883002839646668378340676216168300632973704328640031423011711815495035096908961421409418617833639591383776115129783982787804965852139287664524071880138479284683708323743723187252704869120995646030161977690864853523350982680632877430912949605326084366095067118541151658774092864530747530487638620402040766254302012919785648292401203580477965563484157081344177601853362149140396306619305532391407809200306489910108517052689429036178901806699009535861719636903654347611607564939681763724891737813470457629057715412986185536508661228768632351560433806245856319042463815304217732238545598504996105858088868353274474267608439026155430446461180790866199266233724405834434647590241836153498568828195760492850725172290897927143912973012359414691448508869098203005707058755110949295279371484328083448648712939106477480664970666000271969988183840022496115266059052767425832222137158351366904436222655498002582164742428384344185969262767885670645936014567242178087409080328706714855781099166127485814389540969298246801116410991739197682608841241396807279486395957429391391118297395415911201867855711875099895557032122823579202367929496736486062792838471696720005416057255805457902439215864469979257851626704156578304830753788236977679495555736990634659614430597394467565126132944081959393293531355708577838935054499720249255571568204494710926901185921064105562446519379349071790696012373368760046427007143420307989461781779546488191932274696929256563882560001975569917608858977317241638773642547055855472953713881086630758396906598326067310537635583192858336131479125460745180656968094195523958757225355621422055560046268900721165806440729476103277592128259716154092929059819577151707880335294869321626394763154767119789866811610279082545464488282260529953653668912092207211215507490133553597034276372809179138815444828340613452292690608364299682783109045957987522815136512178263897302209310945020852323455478272622369816801534646016929622011022429318953599670737914098927918950710744896156739551169610622991738399919310783589279320438919803239331481563681337377618835573383414608052252212675141589639129973288168802731567838277155266430343813432463320722350901318434118611843944905)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [125627218636741555763764883692453640721,20690504193756911240968030996019743,2238410805652417500228116134443,27747505077726246326200942503180864,30830530399284500837729454212954689,11151717557363373813472182582695196546664381184,4323734948028857089,3114405127674331008090423922700724794130872431336231975757,3825489046408445398446820217843673275631968902733861894990,11151717557363373813464926519020314747117124452,4129915469156687636049093802854,2080011867345974157466462842796447872039786,18287308045498117107887414656330710589760060273,85080896432399607639446655659763579763,4594214796112214901,1361291652972521957946740982368209716525943,249905248999749881418699834699969444728,91354870229920758279904673204421466820993447771111,757359659243413287725733347317033689268026514787974123,1029134183088388052799023253078084998020079,15178931382613028519914140793763474507037702145127638922088087938037622795625630710783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6356497432904241846993612592127711914699020385062139171496654902260681589416916268629151117585901461755338704115136098830376394610384322836477233052629552302563883546733354870155250574930005393750628062219691822546343026631736130679467380501461399804873231298765086094222852161208005689911452637107767648021501552745090530042295261433330779430953615838262036987402813847649864766224028327413763008764616082707817246463020622353778461144304341850551153722092482453451603427392665277744084971666840151714485513906457025661334975097696892825583040205200903745549670702173510597635597252310524158695867417253467374791844938917365599944698748985701112706797938564698017511260158731423748115730686547641938923719854020962252049751873712399929378471501778527914801038869364463309840069581214065554013192009958105780241935960224309886669451932055236087447465894310054708412011713757447513103820962267133282881175503442294668270608011834652646593680026742720816694314613955005075529323650883619055582087619857402108977833262561458338422375875564907332859821735203135297486614880279242083002909704624407935740805599115090247035670514200528979622779399491927875537617311549758292376185959049739649212007348226439218762098808568361647720206602705134010310854282937909123331709128942156068538465806679350166466251631005840103457308036362895185261410854317836224755696858891881290190216479866270488641999786179825303985996102415846903205871582645270725159869732118867669939016487393159175253719635009386804493202685601520778636541499895749584293909110555694321573853702070113408081188423440563361145989554146240112155106726268849103880153735530848773621404878430290539420956487433403261923266024307077387580450763365765694120387006722842015716924319431614258955409767789264800033736721624839522078486722645896413313934989980049875023802761666737052811216549600041954891457191356082740633573103341743964395782646796755077491174054994167416348763312894572504378630672242241854457622263876019280479453566447422667356301351323218004007575281926602263230706815292784197087015015514710905186943122867364417509369957056138380187975265453465984413386303376338344372865003220348012257735433505518145474483124756711583497618958356800240642406571124842260901123121583789766600636734101920404039777238428180775016042218980373372509568815913322925211510821156459574885204437177243146761462257374957794512737904125022200259089262397896390068932521910940562265062636349147991930426576029841203630323039071303178057329199603730231310238545586425549079221613393427752416185971761708625166404988069317688792226822094131482419646543897822649794703734240374257658851821645608203546989957984693064196282079761620582640148976732245371610727553617245069743850921274440562442342040276413474693841543825724674076)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [657517080820793,3387146614605051960194824256635,2534746750322791214436010872547017007073013452624150137655623476437612726961388675,4745477212845205175659207943463280641947838735028821634281869312343194,46773717426390892019757148096312840790795466325212,1361293647139083717463980215853772560809207,298640689741153570307325179,2069080970334605964960885904046141680270603,226183371661830818526070629802691921952839699771164065740893199112508722429214,291384773442015392587496735,11419310164198611670426608052209766710247439649,11419337388782862054197054980639127201349909794,2466275198946308741958003211555,757359659243413279084209614444531021760098091511987515,291384330485970442934992188,30507190368170103677868103079574848,5554163730804347777504909039500728209353030356396912892902017299267056,5069029494593612534851428381276960326382807977113519715630650185661951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 87814302232223245788190003407209731048438662412203034073165115408070563144590630476685792706979259841746388848254098722453944035709372548380139697151222698699520948624551522470854689291781444904541548804839434505418093518674605848922178670854568602349587884520292825472228125748994308959436214256633431067102172351212264902996444462823077957705159793286822610513839868024308891707372855018214792527894292922443228106407562354546616896946292585832924100703807005681132449833475847938124830457391470953626365375051064384820751224702149477129227383286559107764792809809718488997887054442573586566827466655742294003792043477957856326095082244861923975673900018513866760891628060945390403062413622285056150489163660375336399721346842820200110478338844943936462514632694810483737636775947130642033682743013215449695421680856070635699746644178477750441463556381763811576790050905483563377861715408865301123406017388402146323340545548625196337353342785523385125416223049552519639527147829356373378504601564888385519548752564393396908642167203457299378323334561270380873576146480739354659058404853747157563449968931228411310377981675720224218500341211277404981815019059643273154292244493495223094666839955375041538545582274415209292789287166698022132518636498464436486612375851499345977727247385678360006048746625334970695887710441801058860808528910403427760428842131286312224729896803498582947327011384256090260619843693840741951876601559730311556694513977213895769051294068020194715351934979883378510726543551698129573302257968955172197292205155536329517598384940190024727176956964632788644967728047447572439796926012414818272434378972600902030052582847833033016562104269269056853637537284278092000898166318909740643700124141809746217472875160078882040264180655692757362805247095517863155407004692767066841884034676990509219619983353037287160406323522926369556092946800339559913502893469812867080756124718116723429899547062420318342418589098190655318352968197748146119676720775561378217893059302354629433869029992914140240952609643104631302655639535951894136540621692680590129588989497218548536684569498853003343689110926330594175142813125927015821438630900852487174147000934234560678482416147535288431420392547323592986834106525398400657257025679301065309029631037116658261438703694643621085653232721570904010858341805969500018561595497556200423498662128370017339371118252738360351961568199264939957058264077955642650694208952770649507890523683183992336675479059315840999551905648294046270517290894105499263592658725253648836259979052358141181559462743573725514984019028076441410098217400392089155561055765924354900875730739925697464108579629423648768070306692227501546803009972016458036839687056200227759690351566038205525031379250662334165753439914035438540866005663280353285508072)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [677998100487372770248726643893466664575843092056334572809365372523,370924477477891714812578615345140087122429426975738020083462671121973371354767,305893801954989170959236752,1099346371967148564908167904915,6056805547795283637678841968809358742809982173391350382238,114741705656808581752764157055650083207239662288561,6130727549405125783158826908866706337292318697587797016306,411425759525963117851053583855366899184850648021884402937196330819,152007945772857442984475133914417482723233639612237,3370399822036469155131874092933098996161970107552147075747823457255314,13818836632459847991107046246547329638741184845058780686961246402854735139482303449183384438226865,1245242880389322186357504486359539926188499116819201974,10053910102033458893395727403383364992814758609892006117316,1227283948002152994632293295029936559470016193272987616,13685223428382668669784664024245668106746806604774517408434235946095549647893875174769548805783533,2742237121242190406894479828341655204421738962471060312828092495059018797435043839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7585592268325192213024230772312170263718787406146257824298773527487239072309976899979976441752596666173362172433004568288732468282144029026798474339994036261140799551759243041161730109030941872427976516232050476674530421905914400862368221120301768868812172055153666445262442101411107394455399905965266881203530703068122666670066329926483461265878585600383380512592261388904888924655363375051036439853372962008334065589895381099583750977102336520336525461704001358570206521472966101880690088744611548825339522967132062135889560260860913409532662353164859488714959720317186559140933836169281086919266068090851670153902433441466230951974832518650893782664311077539243398531570712302093405705479033725040268420069423831924993142417343980901589728584030235385540415683124472641484609666893366813583489167977169955746298881381163990595455974156489841844069659654492087179445711280344997298776586948926777849322894357640509032910544088844847445977768652948214574372186500752521072981081174051882085230911047967946175315415985443142083752009714535535949345076128622063247332726926046169674431257172862362073006344998255967170350338087052401757909174406050232176589066648503595666376578834111716381600724320898196606475667132410423329635449478083103285546977162167651622700029863060303088051008708621725941728189919060105296852088732897378215333595944460334795727058947736690788383596093259498806715748466221159857140017592500865678202931336319779974385195662113643813935925790684846038645357800529443809966127471458752196519585905239499727935194484043161432732814466357083975817821784790427205666672438044074657220577234779753599083284429398843138822600299852249958848244671444476084020345107285055838062989721161264404856279830744830291102479776769931507077570564634581996096619901172162362784018762063050092836198969177672116291440819986616315052383409386714100506531067110110244945408827143702098195611860964701488753893723508518929044437244807566541161771652871610356630427793768922125819288292981815072223455917420427318287162011755577445629943224524804383599177877516194451138370994591987004047205955582586073426680014006718412344850955777556019982144949024269992151906571347088626617482477242434456883539665225515324287165378653331083941947619904312534045872067226684098189620658369474689365958509290397196416671474199215217338384499478268094983759045167195242152902075727766522029066480409662930104785562485211281757106150860376566351874924243046525872668569305792235082987724162326568927780712419029523364996155707273525369893500956162559707029010193401078289746229688953945689429401699273818163798667168306326318231308588691950318016186845683985817281073433471935732254515337563363965475171996568075217553043826197285141551055304432781208342753273447702)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3370399822036469155131874092933098996161970169208101817916653615857714,4053725705953755189,170160737931887636067191939911926956088,27610342307010958043574257989693491398985260990699285526024393170884313179,2535592586705766442865514823772,748379827808242878829036623890559603921411882935271525,82763440000899996368252764147151692453105846198274232545853542,16771597827093312231742960391860971021061865577,3367337155239384912206964080746,3783299521305176830842949812331,419653884987943421630396482247251597247934803824245183211332321404,57422930892181766870004895349516091196331911920290204511200249117465991096899112933620961350449582211808169181332,25962752021863695313052503131996309,3070273862641348312204681232535,6130721561997177841716391581927386117170438195272885092506,763345969949920657437171907498784144841319177873146014,25475964287855740921818967542939809,2416720115655295506219149476003,289508385588785216095649351457512978854981143880514702495886559818102571712679,30019224103154753232419264168444073,230707163092807980825714162015776934256896332898813829036871164332276792606911,419653884987943421630396482243262533769399175585906263388595372226,41634771768466501998316443569237554335861728881915455239500857173141799131,101211357404,3367348040441701879318389080287,20041437438741191216707598042775779,3109852876785534289526578069733,16771505347388952688780022753581781743887466728,113023041769,696982703574168051256404607313320021737709,5709671416650163590299706490205537757142368499,237952014833262274298182202184164393274,748379827808242878829036623911115328054208031794807239,25962752079892577412450065658692040,49821136524823807086298795787279130375796935866459009227932159]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 62097635806605879885731916715656492407123128601332426036720532467275689831209877961986054097532556733406331314392084525412213764514131282279465228150231022724014082684753693731845772623007146766761582875756068348455086573159345880910499571092423927072806636738378691721729635419057875225692306095629612392815978262889598240368717566499425314708554925378943967575099990286020488955334469926484773382091394913301081390864661875196071576314540534468793749274183152772512596876175088125497631728919910729668901653861158517117689827548468257918324607510060439289504295501145299308880498922936594822363172993981144274852626872470177682535293208715788359898353221315210724448104336201089028453755760284089979032476994850548849805286917479239356529164348341480498536873965006278596265109626013633613812036624309496962921882507210231469296940735902261423283552602128664628954149450428953036802269402875174479670645600308297417981081838711475616280393722522890254510583324137474758273960109384556467891889845521805205983250658493502130380048915204020058025161245373655838858207665283787589734913422557613583769446679372605611808734413487336349228203686593029710876734200920198496415368401069827700798626516818721258174009948618850983868547656081235680067414360023234051483302184901912727651706261103544073588212462184928442322879859798554470310006832193832279659143859006801069341057959763642355698836836571268634022396809122686912658008423746307352703289801891567600500139990082823880449050249242554832393987907493647935464899255818209842068584278705922240216383553142783241531637489549519426115985042794089227857295723716885469040067916925880479687521694606302537464226819758353063580687930832531894662266665103302291564749960309702029451952978723086546253368914134142814646431622108132237031732700319928614828840009134081491395064792636990376890628131879762106015974842123009612460902343638989900437000932330333942854333188384612609632739318454726985693466340355914653293092284366942353960477995193290425617494791606146691406403059823319830319871779652030577326145033091664454417906420304679207275675081254786512930550312524416766354293317436882843740805141084744865299449052183374425409146270704586066898534117920946891792455508858601602938431598055143388402951598406512812005797531430772277898976920532242724131811214293268318623050501594964999893792122338177249196180173319367366241561052672805521416131448284690355236224108847065830934080455663138192559810509198213052207963623345456215198523638043669886036383960577419742017833397598315063634767175387139115062582228601785007420211829469908619264984423573671043964350880715463032949247451107009012741673243440829548313955112222860874741561023932928172763739709954355434106740203817840440006988266049271989519304442494971218800839749466834215857716290191121)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [113022517766,3152887019799790087,16994077184107133940060226876098524341631664660,16949894952824680943031769307264198510180745934,696982703574227486887171118535298458206930,16815458861065705349108223685051515636670186209,11151717557362968076115781443676887344416965454,50222871035880880879340691138154998883746693702981019735049143,50222871035880880879340695127218368376669390645092035335963640,10250575419099698926398866136753342945457794328033030194175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1619544685991901828342455576411823155571465440608712756491275880810909117986304874965779795226972927655883062148163439904631416422874607511340871637680018954807313075234808413318120141232892853484005509192424333509923034854379163491808825377695041220173545404040650940757537266942902841725624567098590713443599844895711848961099762988421923045785051811029267719890700575764402423414154950996618735441980344101254849511609875384311845492578361284601783414973922237628040443185572099860041114746550066374977024454771414589956361578640886577886439353705131024645462288053629455133554473763512999522033754658887805551099430213121371952354634532150450700224635075628726584607963936949121826738733569606578185058141683798953610842837583176389028054933036643359458638919540883332454582991203888962999308078440526352411073151698197187494637396016060420169893688183283927050594486258845395076780027038538338813560272891466520852118253340982177346652606138585800002897518376453800802635747758014252290864726526616975684181182815432433216440120849871182968886459750738939210868485181239380988371657223638914108335826154955648693504691377049979590355668150387594808675086180034198445925313051909175949662318115339809171853407199256681193104989674381970038301302108680854446449494289740419675241766433233388513925459417158699573372879101997887972305079211978013188779954886089296408732602204149501296297325261554195038075660544786934074730589170922363655987632808306417263569200153716003810215529379073463010690539986415536365048487058862370219666597201583206242035723359131318341376740508246082353543789639992445835943309089671839589822088632377640968628630051636128113506833292155384674076666843765632367756976603194698760446580073608304187756983876823416288196319840191677121349321203420337529218237308760165543435775707315225299660567145501812316372670521410291123874403562601118483484669150468034315027188454768576101279999442997145324039118589693218991575253838826322597447999429447179143902404331498181798634891485011842921758390887141652258087573261405098918123296422508012193778558479719023848940730595730761124193790414661505527801231397114714206486561414539243717993422536496866230181932233778989204681867874755349549543002528156528194096508674905761859685136995160898805364619723666916882450687444949019202714287853422814556295958597982841912437292124632174929329260856596378657485776260361587762345810096601055444447953606972542928005990185135921693935174253037339259524241528570678371816923667818984959264480500993924503012606062647602062781551834152529480651338253399631467469894279285239283857168774778122620774318612628129044299018834066843043886955318081711683013386723745772876949228574543359788857727718911590253078164437821228828)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [19554471412359263558652876796740726,696982703574168051256699809261694903010423,2535592580064073812629827601608,748379096923483623256395625146552903708021248921060728,63581030906201957013452664874280451804993821263254,27610315342122755318840318781983577548755410259102466862958275190387787263]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 20821681795330427278739905652301480691675255874369997092414009311919955846889911631584834235379812060972635497842045739843483685207899853696215202221194085013833589252905871073333836647985414634267644162697696309194484753643529914290636094957261874938251144000670681957397871415606871236943866620077310428445196224811119297200892782986732894068875059425581954781028485664802771489812569201739723268075911754398755606239882608714159133537840691159757617279002428443823322005236587730941122903577149013279690300654442070739586675544706278329715246253776010823946573966598804701282321881549977149844695345789033655770782309289482351339507630649827680688495351799526000928360091214355668203272309793527707868424970274655157991265544383350764859738836221392044337626996836161500702832351143603793262835497423134185286377428254190104016503334864897629288646549388929983321698940336163353230000341046053303253375223650873537982994723875536863790409662422578080622132176640352129335986555541672968139214162476102167513020927506813229752315858689762741265596218046753959196058315316973701045747656941822360147399587176700711537863668900030312961696987608855824100933485780997555977783350397071532630455318523413423317938232973532098531703640562882410401926888986564163426891854850584185164532443373392992333846959283752921043775844460460032435811711723857366403040216522651433176660997290772408427357276976897023544409787571961911163611248708830531377395216676768127951896808802451352313246574508568599128023324070029818937913925628502874115571157848171780062654945783771653195440115130783342394602974051819970439383844233066795033966614446720263911579642295030379718901820323534211266979607731473329043972565766626731542099913797976440314821064756265822767580171236169011402733295876642951658455268987476790700055944705211658830816862352894132178786863845985099043306530850630043729773066988863087856908799642050286706409863951331745727749077208518777805386030481558429161777911558045559583326683180088922616331470821862592631775771608358625600202712946711292646183697675876402801402360019187990089826910075032056756442761187725992581238325396970889730320866167449056914789491565471267373526662575333013804422626319756354904008101859742588622119860861044988624976944422020793159170087924687130224143575886066310171897239415608289452722321579290417965903915326420590792642006500300439998099095548187084060900512723618164952598053441698483227328698869667556811594703244888382921035431569632017687417477541688433127047251790320922587941333738661540072298638378229380679866917686424992560228788385278973748560435488974828224401571768418537402202670284694135770202672447093382354050206149211190255854684231514008539863420788753728956900122409346957445124591596)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3763492480381408725488492267126,91354870229917434479540481585272571253420560369477,50825546377239972589677923292314134032723909218755284277577574,50825546371252565623187077561531075839327507890385331674564462,91354959449248398294560134754774658149943353165757,748379096923483623256395625146552903708025629250832330,6204290328522041702055850998690813393059688781584558344147,378161814379491833983454200882742492360225915011394489445223296320644094511072,50825546371252565623187079555616488146134333338679670977742822,46162330856871561765558374131194151899441640016039366387338345012677724136,92451130278736974329499429730121474284076939233260,20771713134086476969771711251564526,4697656369637070672891605315962770848397234479357282363189172142752996688832050833833630352172429135053768703]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 588955005233250878980050896783371852885721439436435567550373273262061654210247373874739303617019055430506865601955978694390252692051514223213150159563312492831102892854384265321442737866685648781797117718096298430691886950427921552093430812852928314419396578112822506207020857232949552456741645384926696088524778521205862195699778071419905271540026240802346765404036922963394374593789243292554708045500395580725972264331787650764958012272420982406380580788906764472505684968783729698557203112788622280793652667564592123609354955331059972625153562096149199150280771413100182583356829043981319526302957448263585816388693412997321701539820105556237150972066988612423015764735948149014972279542802080820490331510457660318402778835275845713590929161215704874630083979805502333532085830332972247372484322485319532100569757546928667862185618827824041723025559334223548286419445215146750103901077713196100523351174514274724691277335302151326995012421901206659082215363221038399409895018689227793243494131586253646423538795897203332200914547506579396976084693368139998249569461422530584752208850993489653903000997842968675398658545250948237896820958465002706700550083370979471375480401747519683246120014077843171580036737602007233270077530216373200741065214918243661127204696650286265250407962310373675919308846598196994326957412392426986654172716537765362966315633787317271767534644459469925415744862448251728203181411916579315030019821409982795435431884245724575987337432319666723609672626740291019759548375823235966617534052752012492418857512756939664560314036892414954521839883430588577710352839092305129012560337939443936409148758758492985312250958900219295744995523076850265990966741188528728650332410156125226144109356962974393466452677041891941227801672613300300241983450560685704807449932663530754287913801417019117713581831814342688365309929042943835231718922874187657097331048559342150309632326737661356947257051361200447926086072963780002075069495889336105838112816249528854716447604997555744061380367757244847589667177852734866731781788211698747611727612216340825196690519024197525068909881903388501386765313715714480413392342999483538693615414096289312013206866278691492089132613487859926378904865642333238597173650634677807078483664555814204689847125651970365781395241842114028600228827196128104364398296750176480013835664221528419548198275578293805148822418361247204288138770995421724566708969511133967679121615177427068837189457691755070373357821438257514584405745833957418365747937040623854929032776638484339692738730488767112618687832941336896355165243342100928902599823541349565683085669528677041230757053744185883741773154862136708189049571148705095086166538355636221334222584643413932896493842575728094618468940)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [11151717557362968076115781443514718170581191107,92451130278736973355844722668266889861383094684103,33207742581858219575753,6204290329252926341524718025641720267522139458020371483133,309520579323717061575231999]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1831577373773200208727185596466859246641885592064870366519913496771405898012834674087329545002332867476632806683844277771427212980205240320265367874154703817707821337755009032164695590979039903887971588082233003603369444855090620806480203435188767518124191155761147194423742332189637319821584346473066868574501171277943858610992313910213366235222768735948553706215545192295913473381628179642443232649537040942495687460793984719720071985697859737257614258892880104619709896603132657104177015169077092557046648180808197672331333360505455309472089584077690862138979035758631457454396253622122516578351353557402655281229462066422601413804609812487751422500568279860421295110126666438082739415560085384589730513053576809103677241765515396705922010176948016631287674269595756857046476273020769369849629924107044996958235575459359284335178102906947233783371559672410630691739412385033351134965530021658584486437688579160842391013247109708083982073261064717621896455427098264709100293663011485952299914038429280780421292729558972366856127799891374540275762550621925961534994640647718862279151244913976116641552909981825272446277114768488151932624062293342934324760641481338226765955029859889893642348156151120524624438361475267396367898661324455975987459986927640998830998150740073502892138638198185540364109223779566009077113575959381810675427019948274597649290816396513800562942235559416828081216563933908558497775422582147820107404952016441519175162342401794271555614397509135420508732777777198007310220804736039839796911287572894423973839269269941908311956671605531364578226154677190108926856075844989268587701496429145853918979604343740822680857530883086125276193175706817118315184759153077994148802038893686005080695760394145824615106795986052895683287261009646053170139751303393020991796428652763366799872202976998474057798657325839616114562572536479326076165193554303532595349303642815828903748863695439954305306259631955911864351049007510792075538865185276782778497315843433704513358866885321097012634267284192646563210985793809063932225856988783101505435738002905297607685655700646050478810170367382855501660463904408715523369281014477753320470317515362145991949187967272225637380466726050334236189263612170414987024994102679102242861300447643454371467364595297705921653885565989837141789033699583096227390714646474115828212003591057994504891691625715843306882947530925302845199526452786713872570433761717512410350956243422742442870328946052403397703366023783775479596461656965948601717041662267134287743726166338173559074066308594393405285195286394777483886123012663562510898297038998116982096150167794820444401122632729366086055117729305925036119261447345611640000514816701519581487270603923929046504)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [25151356648454109460826506562882297,1099418915043443793822948608762,25962128096456822802563098969950972,25475964356764069755843485191031549,35569520432581857266431,103894141696,166173540910526634396847768641010813697,2525628602831737796346843482885,166173297343348024919707921688521493255,2535592586705838553247386487565,42186844066464426763874190708453059444594658527137739465372697496148134676,50222797401264573983701379458956505949776003629141891965668122,30992789678531565876379086517947164,99601337119,295010370038993982719675168,229723062631012060769274659,766340952314025494062124360270343257094360121153833770,93547479530520690193130415072063367806397456206635,91354736305666850626666650311533580729783609346860,93547256517624186529356439624106249458654971054893,93547256517624186529356432367452188694504170736430,748378000529717475388487182022153933522885216386566959,91354736305666850545487479786917032483392392416049,1361291651836707020142247546713554701404979,91354736305666850626666650310204964765727459003188,91354736289327313297673270001477687424371851414325,91354736289327313297673270001476570531664263531318,766339125392377331396189938442911897913177792006736695,91354736289327313297673270001477687428770971667256,6253330186560500964187440253436996286239712424841369504572,6130727548308865734357898522785652308527839849998559365949,1355845140690974540594698501302446861044544,1862194608564346372147537093860866489568072,748378000262075857922796944763390216849913377051003722,309517775202462680950524747,169496124072522344049376725302693579603,3723874771756449871246980303701,170161873885478352181023139169133579095,748378000529712027547546457548075614728492544918440793,19798018802064361204399836962638684,113277127121055538793767369857340445254305074105187,748379827674422082724953027351775481769999856433777508,748378000529717472065417192548980524649857949307128677,6130712578146925428103552571501692656434778634969027169127,748378000529717467412388832554311320390328905346206568,309518217924302857793489769,345594626592512786958140575388476849244565403474234299494371023122545224862576,3783299521305122776637540649843,748377999682169351199559272045733558933038603158834038,748377999682169351199559272045733854333145361644407672,748377999682169350534539566525573593539027382738504570,766339125169304541208020495001986191087065861977688958,3909388382436477824,3909388385120832387,3909460959330716549,3404862069740555144,3981454775251782538,3909460952888265612,3909557724138589069,3332927624226425744,3333000207026244498,3333035391398333332,3404862071351430039,3404848875600497562,3332927621542071197,93547256490393620752932189331297142466671569161122,3332804476239760291,3333035376365947813,3333035373681593255,3333000191993858985,3333000189309504427,2756530640375401389,295005056800169633320160174,91354736289331302685521710966038913073945941527471,93547256490384980527570672137255026001571751807920,91354736360112029333967261474593405064850284628913,766339125169304541208507480836629185214434411376430002,2535567196016494986795332619189,310712679785004512639503290,3981597725988637627,3405049010607508412,22433925260088940874686,2684330109825862593,3441027209422130115,4629977526081440710,4017487967631133641,93547256490386974612953265964548116177108355140554,4305718348078336973,4305718350764526544,4017487970317323219,4017487970315488214,4629977519638989785,4629977526082489308,309513052187373504032689117,93547256490397608436919545291531346633590597897182,91354736392781130643759947794370457553836636261344,393664356240353,3441027207812303844,3441027207811517415,3441027209423047656,3440877673156922347,3441027207812041710,3080783218087513072,302259497161586142177217521,39192742898,3723998085879579574934149286906,499217473883132,3080783214866222079]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1386935981605351182820530248372311314289999111271715640867083882125862437167846885884665219935214683313915347249985358478546177824384334139394805303190137229643978544240568079937202341701887155794021431264170976437371426007599823291750135347686613434312651105057460102671665055792739179420376209532333272566980560513188224680518052833445544292029885826247144693737287483881386765707399865200636388765727106592321724119230753997748603260795969446535070626924941539656425844770686109987335632836697107266511777378081472372417364304317244452696589943341598701222772692135742694796897964232773223307945233556814789438075326107394589046300287589692471814282891469392893576890831900056198342277531947961042006648671710311160221753235639886484260107417046254418413726457312156747820241402130665362779502887757492713162018769119801598263660316334766849262202610100197623247972552451076019631323664265350116040465819640635046984312840994376181452424430245026403598999398417308490276712319916242271150202562486020748196557157117604756563768358768102370388291097604602147037740982283312727343406466236988532649776397572384174213196052599229573964118160694869749069298812581885243401554297035377691222750923712847628540393490169999860316923040155306894510049620165032169470442718332977548622645613874601063964547368621003143193134505152294899036871710963901005240123966042615988384803737196564849042152582080296574669298815779879935187991821436337457678278488061806038574339060078895347499554482276191764397787527812019791468024356701644648484629704387029282577259878205284304690254232267017082888955572438704054099194425861369500267084948473126710933843538601118978530303100034543483608794810263958119009284468722705682598439752052904390886400889492927780759759104523790098584784038113079345000355916721564644610404400530539778573440629872938729330448076060718607096353753662158740107953828585778072196058102927591700496278171427648757540946088994201745497388741394435347875180940192609177338758639696746697375961902499984399584930343565486948222107679291246246703666291720407890436171636092564626371304191350197578053687091169020289096221819629986388338051581072598725864838777901645592348489565744506231028175111409588387502028336314852091465412965520199903397724419517870774251044092435410599553171948956433090786131978577892951737414897823464827549347111087882346758563800572670164312538819310061206234045207385863572189870937433079215762892703457074249882162747996559483098485963160188099086430986913579838070737435622174442317174152464399554312268046292239292763304048925485970189954616908957660701575291230472662950060763630294460819396267518153959856562004646952564483796236745510057838110466697457911711936341498581186450598648926250835926665025189774860124259291308854180028885393004874549529741178561147228373225569948958951675418474514580704381571932667198795900246215410777501321702727066167617177565814313382390735934731160642338774912214883160305112983166132008282136126245209598556871470029459176506490494113650719835286969762545244624876382001486945048026532962268600709296003427705733337908619013146095177145738356775994444572139097855040811932742659616530871770141273883804333)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3008725622975843329,3008725635861007364,3008725635860745222,22433961288886496775176,295010370147111172987046921,766339125169337210309817273522948962266923397728062474,93547256490397608680397616396696331393333844397067,91354736305666850626617118201523714170369198410764,268414002115584923433716749,309517775202462693835426830,93547256490393620752991635844314725758186798337039,93547256490393620752932189334248945834830589479952,4629964329795472403,3909460959331109909,3909566512447376407,2900529283440004122,3909388385120898077,3441027206738299935,3441027204590292002,3440890865148447781,3188689286016158760,3188794839132425259,3441027209422654510,3188794843964329009,4305718350762691634,287752387290181791840160819,287752387182086604690246708,287750321146750349220465717,287752387290181798282611766,4630226034770267191,4630226047117839416,4305687561752759355,4305861302038252604,4305896475406650430,4305953672291437631,4305953663701503040,194659489946288528196291652,194659490793035626886122567,309517775202445088764480584,309520136601859309996362825,309520136673969689182358602,309517479982482315373726795,24795432666130881694798,30845982844473566055504,748378000529717467412388921713799737954764746963700817,194659490792965258141944916,3405110588628552789,2900654627765570647,2900637035579526233,2900637044169460827,3405075401034058844,3441165773926583389,2900458905568955488,2900529274313133155,2900637044170574949,4017564950893382758,3441165778221550695,3188794843964263529,3188920188289829995,3188867424616598637,3188920201175387247,3188867424617254001,3441139388331281522,4630221632965201011,4630212836872178804,3188867424616664181,29517979400753062628471,22876592883332922920059,2792359320372530302,4017551756753849471,230923574609438721526713476,230923574609438719379229833,4197796888599612555,3909566506004597901,3909566512447048847,4197796886451735697,4197854083873393810,3693384928871468180,91354736305666850139720434586090249941261236194453,228505427822304281140055194,34535385497884392082589,214004665090040764055342240,3711282790689393825,309521907705524752689810594,309520136673969680592424099,309520136673916904034290852,309519841453954130643537061,287759176700890805498825894,295012731618552189046377639,3675247370293922985,3675377153470549162,229720405633275511835413677,748377999682169351199559212610104563399409857904397487,91354736305666850626617107317501736622385582984368,285332469507516692287605937,3441165780369034418,3404862069740031157,3404862067592547512,3404994014357376185,3404848875601022140,3404835679313480895,3404862069740555457,3404994012746763460,3404994011135364293,3404862071351168200,3332927624226491594,3333000207026638028,4197832090420268237,4630116081994845390,4630177654647835855,3675377153470024912,262366420385347147490118867,262366420385294368247565526,3909460959330782424,3909335605878344923,3909460952888331485,310712384565024142766689506,310712679784986916157443303,230914424916282972291714284,4629964329794424046,4269685155697151216,4197618765568101619,4197618765568036086,4629977527156755705,4629946733313412348,4629977523935005951,4629977523933957378,4629977526083013893,4197618762883681544,11151701219157057885822327137288735151028325644,3440890867295931662,230923574609438721527237907,3440890867296455958,3441027209422916887,3440868874915892506,3440890868370459932,3440877673156398367,3441027206737775905,2900637044169395491,265987294922175630145375524,3981663682459225382,3981393199377567016,3008628865952599339,499217473948972,499205662723374,4197601170697637169,4269898481625091378,3981663689977646388,4017421996933467447,4017692479478254905,4017692487531318587,4017564948745899324,4017692487533153598,4017692476793900352,4017692487533481282,4017692479480089924,4017666088514833734,4017551754606366023,4630212839019924808,310712679785004508343487821,4630212847609859406,4629973125888494929,4629973128036502868,3711280565896334678,2756535038958849368,2756535047549570394,4630212845462113627,3765464516363570525,3765460118317059423,3765328176921726305,4305962468384460130,4269924875272473955,4197726519855041893,4197726519855435111,4197726517707623785,4197726517707558251,3044800624179498349,4305962474826911086,4630221647997586799,3711405951026449776,3711405951025925489,2720363305428274548,1361291651268710394168106503919156214779253,4305878894226132342,4089706112112348535,4269658764196859258,3404994014357114237,3404994011135888768,2612397857966017922,2612402256549465476,4269863279804304774,499223112535431,3441117392730279304,748377999682169351199559073936636038765843765057768845,30506952683683298844723240940555663,32911261507815740493201,25476301080086993326602535302843794,3109936302112919674937719311763,25476598186909184560250471853772181,25476598186909184488190675033968022,25152079633250167951996918132886936,50222797458137449100318440213920092107104842304032414277193116,273242325795597270055013790,42186924956182477461860321593311897257950365563918641706569809132185603489,766339125169233756492471186845156069370765717855161764,3404994012746763687,93547256490384980040594771240377471627900254571946,91354736289327313297673270001476372349087913037231,3404994012746763698,30993413601521029469472809687666100,4017692487533481398,93547256490384980040594771240377471627900254571961,3404862071351430587,32026574447600938798525,6277850113386362933186323962675154366044985530427930987968,32026574447600938470850,3981663689977646532,6130712573396331319565653252475016768034581390710327725512,93547256490397608436919545291531346633590597897674,25476598182064921902456563477433804,5149761238582083345198390044237450551667621925874922571812670759652814,27586226269962689858565979924745680,233961733657476848923948129604219096530,190097696554569052744184814922351070676,3404994011135364567,22433925260088940875225,766339125169233756492471186845156069370800907059088861,748377999682169351199559272028805939974163365253565921,748377999682169351199559272045734592202908310026472931,766339125169233756492471186860874762095602811016990181,29517817290944800509415,3404862069740031466,748377999682169350532916696434528534804529581179686383,50222797401262746169881831444275416594325707242376221688581620,748377999682169350534539427852105068833438893111660027,2535523666421118062492677787135]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2275050475702158155980331171786598656855271606815905239767063744650299993242122302628912995678520728506129945902060688646532685995026881614953842968206403958074600554139469221464363272001089174236186939235491484272256411013421144231171092281699008388003406750152690090010503736917192872818760377690246130473298273299343498068798010911131806110969331505331956899003863765691368604990022603430011281355664629306314676272079235491072762113080917626452997745322999349357599581998902139775883596721701951746085123758020604398876210299487841227142351055672864765865053293372488431073602063411424001480005310227655135078744105839241633952184219695261477159315912865701435209827483028637730480984639779450334308719420442269216555961786382258162153991220139587665049135356430775270192614748224160793550186885570774200340908835627839082576313178725414167958523778748748642313283343493398944334610944598223984802573199677844462431882532268010807141626327877064056034672474104661739298203436819458791915780967448735753666939419050947830219959937005082226306629530738833887001670831224557511763097446513242021797772542717497188385610628983222363700424631611748272995241376595596013971703869589738951764041760903078285268652923500400945924093090019393435129730055157330165394268969505402905446959179754782370698938051463277988384090171203438574104246103632752516971727170647199061256348402479372357283897560094931135682544342511426858307414269239068327900200065965925054377607393938598377652027636243184183360385771486055998171861728086031915723294990264333849406682883142167917555105409965336188402377707374450108822335064160760594722958597431545127354687871809491377235974300926302713053490446279456271491656244108683013306767786314176779697210714540636106656880002368321593849977798535204145287333117992398076151129013647028948692311802652698155460429947498775895040299390958778175406686865435149658476478354121572591895327996343304810752204688379287347527849626691460604349652297635056649238634792885121480347296847540542722202037604546352087782281133356899610535893348780001360157318002674878807208050056412928552639827919077555085989145604938566182323142171014371785465613076472282762839815695375317323498738065615745479930352193425294674980449549001640292709494991300268171980468032855981023795278863981163958762862378605159073908510096578363377204925548363801642207746476627143670534718023871220498523410947698333889536486059212119292515055040618097798053545598437990750096451703603345953683910750317029983035427739231147782703886616353319158889216957844187795430013344100530633370056885643190162018655753782591400053648336587895166205250755135995396249591671804524480972292230752873303302057677745132711773033681696326071090807961699427613571476914876318439359041048647017803787421938288979099728875422182308052959058094753236518599897524286815786980150219963035316584657788624751673811714841268581979934867306940771584111924145259878225207073678726878641717439792115283133299861416060393614687483813284079345218040571901028125326828648204412592441651811069511130877892995028589703103023689131229462898582885277572696366172477041320878445393497001972971206723364325098270356661062212230420697671372551302392633773091041508762136206372292787553826691684768736301977391849846850156571048113104314131128308327228352331128224022395564028422541009940304256291632508727770879435560591074476145716823204608455731568406339469072611653185366218542110722455525972622283794168341549434216572133770422816575468361793621606723934270334763684745445237881231101488694898620343712439880457446889518566122262106690067638355727722978104110009334371469495745114898377562221763413974679313115994366242041250890)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [91354736392787776783738871161414956064939863330304,50222797401262746214619460046763709159274092620408423894896130,748377999682202031599063441878287251694205420829298185,18376625373795758843743072913312354685219163676,17607013427296508956954656413601312,42186844066464426763862216259270766745229998618459918583231166296561962530,29517817290953390509604,3404862071351430695,34387469458657462341161,237950715709142713034498805983782063659,81122975822927058014492321048814760254728399900212,2535588959633159713592530456117,766339125169233756492470988752984100415568273166978621,229723061964424339798052414,206045836355585378224356339145839988287,6130712579608114805987058005872133171032160052006109204035,748378000529646682696839346131695032834199400526532167,1862171343747461118648444225442476274470474,158852969029199059879975741917513633356,748378000529684800305164541331868196841577894794382928,19797929663123696977594531801910867,113276769737390194680819037449463203127264531697237,29517817290953391623767,137392573159365415312520490496597586887562333539932,42186844066464426763862209682513398756166461043782580226614021648736210526,1301394643043727155786519339361888696782433,5442024358653394169480794048155268032884624998,1852894180653718067012682585203484459818825648967965832311524912935858743082110573,3763566225299181200210796924527,4179203158564733899324237940354319433012378666342740641032199273533041,166173297274012499287846690690889830003,19428586286030726559571257381397760997759820945873448521724601850294115093884055768694,25962752079892577376419072032886391,4089589551531871865,2052664329748755115206653801986368585322114,3763566225299181200211601444485,5575828793952338749215623386406777285230939788,115168235149,3119722547176363657377157435023,2535565978825056846473212087958,91354736305666850139631272678050104676545298321047,11151701207193275549008200418947568410862177951,25475320552990240451914939197476525,206049730578229280672846980363557883615,1361291651268710394166040090203559521046248,309520136601788924071300841,85080896363045942512174709269613956845,3723878398533872699535383088879,766339125169233756492552366001172247575794083086094064,91354736289331302685432549057998767822424143187697,344690000895310052478531093937316336982109243108195622212793948827692975083258,4139814153767620153341456895739,11151701207193275549023919111239815820029153021,5068891272813791911406936723089872001152711271231140989714816123752197,91354736289327313297475182670229975572009094631174,154865366161579200798224777933210767113,262367748839148635733118730,2535486183817751905401205378834,34387469458659610218260,15543204031986486285421061427789282461149475847291378189077016102632530735458430897945,374782205260624452956704538,421299389471630009537886730181434508928108910229633800066442088337,29046718226213709979128291342667689,748377999682169350534539427852104183245581769034583981,2535581701945162316069750591411,2535523668783165995058103537592,91354736289327313297475177832018480401994810544082,3451284598551617585008727635446804655702233677487329089473493974536153,6277850113386362933186323962635518523827520029970247864282,170160575613152197788638419115398025183,766339125169337208315244905094478675157382131846107126,19797929631686312068552430937886712,91354736289327313297475177832018480401992126189562,387208071310707363097733874863932801045425933323402667502203452427815191531519]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 118501180560866347306112396759960627236892519432362236796554990914277159256291302970663314720333696408761163660035067038038319477385022833875719211695352205146441398818198053682046327827153412462123317003432502358522831391489600921595537776204534751474989542196549980539642185866909022299668554122381877494447185025118960240479169553763238351275293222027251530990055932519303340526760067143438316019438745720627200267778957083467208410783314411848487087041844772142399849983087064511114809321802332053519743690962475904498930919096794779283005708757554133086429930498054344497933112482893547715014763746276201862653994906234295667642344146185039922292412456974777124667198768474451629706858304871533202395784023253663525305261769388623365261141899521528454761116250922908291675037379040954357807601570178554713454716229487943653356248802643605691477723881797863315420453297781219025181538996209757573325722644140268650959118463488974866825883241381991525395784502350034539365983771094272310234591043260098227896846492215051912896846801697707296075020619385531512671919119427550608231606856044734520990994170654883754433783816610891829271277416527939542457324522770541436274009535120936699181638426135364458569522323403060341533883076651253835565363569667512079410738079625629215494687587747780607680451782939973508223326025783041654057529317830834175745245353834907179157708439841525593671287143651973400737688573284299447819346815388887553879929773117161521197530511469663204282189202928034951438149321012032985887979406620191828987080440795286623166670964279140111352219013145338536013986827093886565322348400800634618935780542066038721351113484076860569187454906332616437198434194160266933620511701858722411544920821070005007561320549621963176060095171100162914762509056702407351488593356801016176234431546042461644398131481474132730010771478554237697100480856772653156152290645663758230979906192418264765489332292068487902496911847489358904659415245462398380966551382195008516324650185169681917183972526307239979069823454301653279476916710920266285433250256611543609641008062040869433996029851344728213360938889826212521665348087166326668324715515767678393306469543480132854484308268449228705782115973529436310425262672071393729929995230397596863222545353495470414390541178357252209528681836963101876913918827299672054764253172282962427540418627404346091041804366171231609263013370760290286005657535449087759401509139084801779918506333604929417598311587505940032924665458302594706804739269796657018225688315923597369309944017205046735470696330589414278175030061118211037668886515952343071419253719945847959364505107241472036045250432340592608096996946145112253946577798388968467119820993218467081589999395115092908682267868540236979723801962227800967989023856225501607953275314526167521850230969074738925074224795149233469555022397373428637628952577740410808923149921756567224128161404483911352637624056875595746670982641908732248212565092908249054839418648430244507411576760140976939118347522422198795889088570157334904788103066303399548430377392545517596417254844934696628929610)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1897363773435904311345406814708198167832611809908714181325699600723662339611185159,237951202477067261623241014717791850540,170160494612290982733039075445945356470,19797612675508432251159261955674308,766339125169233756492552366001172247575758885291512124,1361291651268710394166040090203560594788769,1029096963892536179085395807007558553260451,2535586537648440792181858521508,4278475537019274897607071060389,20771366469761225126838818269319592,6277850113386362933186323962635535449083133606086355407273,50222797401262746169881831443869649562427787922959405598003627,24339961183164980852353369560469933,3370394880500895060981120722437578593326170375097240291970899957010863,766339125169337208315244905094478674058514817346425265,124345623679639652649965642753079785321890912034879993078356797813753037213047297183502784,84415876716961412427884176111985217985,231611788749524720574390923401691671202445226364712838876381783750110729916919,39316580294611234745291945947838514164486813084429395949630858384580203007]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 12267095882937292779231481365035738910607588827923338940520058779730660961397174922304779608897375796166209810229076182549796395371323219571145957378405986056478100992492991716078515561300261143514148077987171625368522194881902528924218762326846999282112902906764056825554147162988300654253572925581967616437226099591642599075926629678388244404386881778818226753725841585688261923441700837758642728028930315252136398181949198008098903227926683469921519605931680299336956884768304395271909157782955631875584328698843880946067670061916822624648778540907271769886899555387933230107110787424500555415219425573169026117993674761431714296307348316595724911194440460677903622999545761527890978173944687975667984007072872580037676519500577934637797576638134020406068646549776695636605685050172672950374608874011313867771539112402148531163680113659303892595264268718602986319917240839901436358703279930734467151167157269120479556830774022710593139013304416723286490706215970888688516638426269203058062559340985491615070075902983995225317348776130336665123049313603588694455181963091863523585344152640813497902032168498962928608589110355574350702179538319637222060296822356115400033957883366545670198067605276148596789988035322161336492782755727446507157274709303773583131700176837474420714399958905860064500641322057581520671026423072841830344723246446998901468016980144342891127010494034054922897969541161790999149732310131618620985110013198051303771199753483643886994261293704628572653968848018237189513931947965456204865159882762967684504785961449379120013729852864343945502785743616825778707206461429482548483133232566275840068708734906600554002448699992074664619584048194364423344408941405714173166828668269588566175609478821032468055660444896645258310055027799035527402289396854406210129281865996362611221688830924097832160347385945753638115058101519961366285419985193433390168770879137136072600876428954922606368005454009237589999085659175553851904071118966557850586867080070204206304466240870350451379900049053226696877258115707626777023142796832337168537855703549314225945155066449397659247074664422068728018153174258992378201092615157051279160666037205611300983226235964134530661964535609250728054240719704353673402312531359717224475662902211925801396803306529674142483248304165541046262611538080182016616739289016359581638728539559309377121921412264874774667301796716085615447783259500715272356673704818552941787927052844969165532297840674165319503360264970560950511829147438006387055287426356753598862674465935879087975686924912879816245449866720874188664099350409395379973107026751314039716326674493293244411843263792259842533118189879588724963455123114951411122741243310965280950933556749617070630512303944241742844731690344206834735112486054219953062306948575578261785412411029492746441092498209628503873142003900)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [4799387242994854250441876645915673097650252139802295813759539283415557,231611788749524723185885987545833163444803058384552991873697208365220948267587,696941492394576847197334719088890018091589,4314002891900413511564077951840272404425096829536618063676021138281036,421299389471686882778869264078260441596286370226438320955337921211,2812779912781391136855169585852,15334759557361694083384915069489857,144231542195280531001880487384172188356,2357267555795653296298357347014,14006555869632711227569907245027196160460477127,3370394880500895060981120722470249688640334900175919908594494687171287,125622431453288615953561247110061871841,1747775317402302949560148850773945526768364,748377999682169351199559073936636038549670992071512814,93547256490385645384957479836059719633118328148719,25962752021863400093087530717991664,748377999682169350532916656796266695244683558342054642,30507051718885703715301507660010229,766339125169233756492552366001172247575794069664125686,50222797458137449100318440213920072278299859942244354216121081,1852894180653718065362155414584015052820466119591371195949048296068398300045169452,44215152809978762990677700075650505004337710256949,295012731618481815470363446,35450739631996836507325887229377272974142149805838663168600792410575262554,748377999682169350532916656789013140399123754666054492,231611788749493455385200110768856273443428329189520417443565882104389659743080,2831111181045568186411235264575049996310955326859646588375798966955301634453754753,748377999682169351199559073936630134546635523703657348,411425156311144416623671963192169232574976079349843726870596506531,6130712580338865624652508248049228172533865386243097842597,6130712578511988610669945260103762152725578066350411043754,2416724952245134482810535302059,27610274861063332339557340958476290893858439433140309369032013625598890943,166173297274012499287846690690889831361,4305881101839356866,262365977663489378460881859,50222797401262746169881831444275456156416660715057038438093766,47266529377702281711414189265595545974644774103597697754184167873330467799,25962752021863695313032711385404376,411425156311144416623671963192831574338824989750745399367186699241,748377999682169350532916656795058507583132631035433963,281703477394408096768480242,345594626592504559435353969357534520562589264531612060791072394194478637241335,1230511979330551923001056026601928076113508328023733711277333978269096408836087307965647639551]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2853390715514835895969504996844443479585442843332756678885840737892941484341513847661836511765655993412633036027498562950525599879128364099884039217399540042326483211894321981834635544419421900217771271895467824411151280309908782466916264526111002896869397438308347798921124666779373957907107661371194082071246980992939906713486897184244171173294479810216377617850358711002569229694930295517793288395683639287524597985152179220530385974570413245302091831365950096756249715181825697034342377987459587258726834562857475288397312806621583471993637077754348108468233311399151370441425436328627441380854525699366244411560547692696177709510617729546194673434178080180327170193286231921069690773956423880477609145279384450972171776539030119117849645302969485940463545451231548792444590030189372185483364481119726871915033114232594101337414302899775453489429230242832238085210578025421977707174756447016161921856302999520478910722126522757058501701959529810351078438510305084871896814267670882498683609678264112448601934826036162304512511174257603471762412916044854330808446951809012610614375228571121016101598521009084984755062791400232531710959949011739555889327106689921866730824365055421967653747326229797850427027542472656053920098700455731579526057639475038523870396434767252056829015518607473193022412899289996851821395363810014062519336116590459154670349063856855855027592861128156811698890615507159412334967077409016664629213486770462538662316123550002526444220249092899544901702431125427893360190429719056043166461146865729854119161208312023605326713508044516450848492038236717665389320992287292652383721494247925847641153420319170461095595393739361243328580029085928044540822188324492304992979885892744583726463645979501487614951930817452405412624657578018471708946967627764156998295139787968585095535297230275515942891995055026457604088926868562245155459785149139906491510796790928053547599372648904928541374491383901181851130602386504524369755084511456308904394871653365219759168436433307489042892653895591261882050873975260644693124182533572379186119332383183001231515635215836102601802467891778137936065702283475713093306549275224424781803321492479918792854161847717680559144274805358119209654044418421496510157387658774194304499757557686442507896023894887341344730377333823198614769422507134400319418364944732281188138917241792159917135261115194517672024900806479660279673361173460801815646645336762724149600949111609205109888026751067697947397510795351385962747270293678510977710372153387590366862417249724046384258287567603201729094317833499666652172116030347611802829436656791088303577986079080149069821972088845990416476151190534556205757163009499040984348713463536483574894374418699383698794085275839483676436941507914799922576906636976164581707637418595819474645614684664796055704479246335008015132534329655294603877999460171707044466930450965944612532477528423279515981830805766641256789265)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3370394880500895060981120722475654324721723864926203398801698199622696,91354736392787776783738871161119483803817431684137,748377999682169350534539427852105216479464473210016812,226183371661842341276380463723751939077236373074282473460831411912909647762486,3370394880500895060988429033587179183963173914380522812471347042571353,2971186667866800910915966489690,13684710035633837188925064209142877189863539340022117827501143955951883778507301580425272979575930,766339125169233756492470988752986167333599059679597692,23192507264718076877132048589574943708880714528968815311544622655224841280150500725973,346499914938213391759966042252827265030115241246147145142132736405992522044661,421299389471683889623516010402377700939159995213819548588185736474,766339125169233756492470988752986167333594660021949724,748377999682169350534539427852104773685533713758835998,696982703330798934585419080196375429764385,696982703006072368314323423970137694262562,159655937796669427390269148432285786449474094225134849135241990574973956824801783481062722,3370394880500895060981120722475696198405714543004825100411495846434145,35340311690448187486726938443891957496398011492584320946877728626781902182,6130712573396331319578948128977498877680335645124397585767,769332280522487445668952333382559017066997289290487246,381798208664964552334189536760421542054053082869789731591321749820746448688639]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 41913097250804869733278730052387555314102026376638965969255306692940397824288593581227282262319985740294561793592888392577860571164117888091730279098086075921401561486772090436670166710738817376913392935461972736926943044474690288524020243637143035839087421824214127204157484786422834414193444032615124177735769513546378082711124653424532457091958872136925083599016867504093983517514829474129980719332816889684699367483534250936172114314503547979084097624968881731110518519726356429816186666378573239259082180052450881755856148502757887189925078636855135227780862734604711659145765007653443995475281243025227657349120201029800244252223193796865592954305892973209157255677274871275030627075578573344631400248258843897123269508347562524960372926893507692636456354991969074983629243050719407974852770973666568230008272417762498477668410363230302569127203637702120125400641566196683269225962185517827400135477604841597752250032374914977029404049481609504744581289111713125422364801744141603211709718120973943935768300551835243964079958280378541217611499386150464418632301404361736498640985912739149640681166462515282531893083219936001592832158301067172397033926146516273270173063722610433429368153557533567364365945611564018876931128502767644254422260710531885198563120318931072868833464103479426753393502340316585632619802899246912878317940280275511791692719795239728087547867076442647462688223178633418200947804747140708230145137478716953005657392824380169867809149271051393587240531257492015142701146201231148764241976877472778170251151308103594855726298420446295983525728718540213375457933858462217196561041893444420492881639911073576997097710926494302841187563764491985050275112995919005897132173462769435099272940521527435255755986600407111153055900759789709976993406154278831560933034813346100983516273067133484137157329146320675458776005678858529106597548756749526601445990684639268720356930476379529749251312869635647924292401129807274328361523472574171809266634828305385741174809217766864499780510600004500874454211873222211410454646802073786366815055193547955753347233566400461468520407172980868596458734904871736902342398290247288427907748019932914476046053806835953021490395600255097438044474050479018910476096713903718944617297475793177964608721956303518525768847774405119237962184606123625797339885094332080977792657407152860467724858770550069271203388128627583201884727551899243018739790051743081414874874621704223103085042948235791673894240247797248992130743521531993795661551294361199514631838564621070256715844565749161890970389315647064489703090321701867655216377999051465418189747145057267182076054950215737258031469786877919804359895192570181631399074150985657027495488801041997792508464530678702329146579875299687425972760992690709617090170209403619684462266)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [850145280131568377443076365597656458134371478436501048,5709682303023148663088691133232748903168726711,2060125674902756505697456707272,15543204031988363681781708880448288960098749270247688304083091459748782342779019351757,231611788749493454179481527358334291991989311116993124816261213321948801488631,3370394880500895060981120722437578593326011918772211763295712869635844,20771247559810670703081429056575239,1897363773436079550998743759820347773449554354278282263682018000457588643798341389,127329927430048675281155759148632383161128954021869062587048645609673068103035380632082193,421299389471630009537841992566126004731811760519065515162535417682,26043228021892487259820856322217813,766339125169233756492470988752986167333607855772620734,11151701207193275549032381591977250165647398847,4327482865233988831460679593451633591662505876372556988917372539262924,1852894180653718065362155414584013956694227233041189059650536119189282259764991955,41524357306890583755111358457609035206471930065669098792709302918317561816,573443013727010247681954453184693730292375976866783399671632072770205909453378477417028173165952559929322,51428148128861085148662355268086260891411340111554778096097260,84415876716961412427884176114132703213,50222797401262746169881831444356585869791309202871355219859452,187012601225948515853038633468575786163701111851954614020039258437649526820187716312848383]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 53560848859391164341475985253670824307944622231852108073167938836985649773794194725190274091893350342782644434661590588050206434174493683522787413878945462201679575272512005860458631439966077577769809035219111076528161964148068186563386480494575627579865042760227591092641569021150307645954253501939707649135258097192133783503489107191910882211432745477413813716768537843773393103180562094988259169833796495071194458858132204521801784216160969690289935314774654982621544510058448068463585925409110765037545893514901228174277404648970035479672093248685804910268255268615117847814536613546438364561458632256012014456483593436119903697423992300805490908246834236840047135330077251335417866568101821943683176968867744054782054313842625535791582513902871452353116867416818521488220016565996366326422518764254368247544185114956923529791121452467937571473848854736516081872996713700180677699135659055277699038999002414755916887921885335774585410621476466107764482330459594816396655817667118897452846937536619800848736339992917719622232393707123555380606632705710211517459418107097163711877943481740726739803823637757201579716906724783540922925265867193898599445650996345662928579457373207727278689043423838379976061130945559957906848203496026462157464847545569761282288908110290884562846865606973948708227674312748245834402739756350436709795028593022147246421552507543039820102332568734016656400360784747719538708036610117902679235226308909650927192982443631151605747113756003752824827660222470006953436653420473104649143786101475715972012199173943260702122893064473895843717306535728185065172178428557435156812239911080378141866780571372785569266644559614214036019504522948201472274056687238165505068704070250599194329935445854118320165140463236459310905459739685498067383426080145161292837179955510492745269426560731078677002074641357522116606293167743132228513311420011686363667256798366431695251465094859956549358476961232424688921789057695986328263825431740525417546866575098767923526199271697313601966546610675676271371805056437998885454610184171278619890777787068156230875484045231296836450028410586766153481473881799891641685206931645832859107789585390468380810172053768923368459092481730489052765595175607698137622535583895184832467957965374100942416786182809185274993166948986502385438949466866619918894854876607482733913289945715019539640702299181856752634452013601849140793322554895520632148376565776433394656388738919479410660079849461081937297987237343098511934396815386651440679054821167553274736464933758728805739675767515071338034113597279081171362405484348668245690949122164108741649402902509209927875425652351710555710588386329866994982291949421411363221205271354356692364640298434312236956072485481980471212624260137021455021198816098957416435559300151078264602026020659831429256605881272827476643251881653573315860202638990659890452604)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3370394880500895060981120722437578593326101085518316802480600230418643,229718043531108428878305599,103972638541730896039991616,748377999682169350532916656767248637894533999273924932,748377999682169350532916696434527649342799644611729733,421299389471686888990652750499665194993388272164767721470205516103,6130712573396331319565653252425499167201864609393569913163,4327482865233988831460679593429842892026768564080209473092918910605651,25962752060549764298613802255964500,748377999682169350532916656797476801079455955480631638,198285382051460286934047066,42186844066464426763862216259270766745229998618459919469269356985433348447,3387146614605051960187308071265,17364456118448107289408056965730621470191593055948105582114985554045604674643797465449,75109252228188723651690083224048458096,50222797401262746169990733766364741080363063553789774034557321,85080896363007256885965077524765399436,1624353849765598712555223013773,85080896363065286210822361660052199823,766339125169304541208020495001986191087065862514563472,166173297274012499287846690697332283793,3169280050826692272139925969300,198285382015435887961594264,162183666086173889083430041983551953307,766339125169337208315244905094478675157465703319755164,19797810801525452917984199697127838,2416724951358573955940830992799,3109849250450833332205639358882,93547256490397608436919544078915853901057555585443,166173297274012499287846690698674461092,344690000895341317667721963453623764057671884926417901871592758178680667036099,76536555070407808204005510301000353876288156260163890542434774,42076510494607162457945964913105398043761463745530021656787647390158871039]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 106714193547483245017977082921792647995395521699835620644156061722699253576475582391857004355882398430853440002143196061723462485955502915389192994141981488394707863469922059789291131951481807846492933429676335123353470559404041730057017576417207819474685385128198363706701331296512614489410977165848418840624386002192625169067889829059866153624943929311246361011612106187935748922517808974723633257084627656444553387442328394356648664276079130210388293507345182633457498613760938665647818977093681866507725124507698000258019416027894485879203671649637010690617814299628359358334361547139118212587929136387913849119617918329593984353590788312059990505088432967087905436045632129630126953882437155134752197610985973706123410599880693117994301440518421317772353961725625389993536031662364234340424069734954441742438365338096496841077257442120746195138815600931805965307813829230080832415258723364637703754124755706343150368151494669923526158382309236162253982944959164158603537507775604430957565841801846897226415802108799076454879405986245653691340254631762467795182800507461395051753946533115417119189690848033199231813131631468552494441864134607787359192894037111922130997648548140222667231641307965787983329655233178371929339687686270713924353627811878186822992697899855100172054161821432233265625278481441604681542011411064901856316299197051031787556250840423653131087464236402288831761632609579923244358417995019263862663568512033854960003102245373160060872195681693399421985512449814872647499863956354245975469113936590523109067748392546685029066465980821152900173650576445635323805032059302410564437173535006736974753651446746453819077284190844917891538615119401825273338056182693940493875793200752178264240369621979704473936524369622693316332466774681958882148601053504089295864398259868821129947417768039488287879143875413136432100232017634837505932685223686602645255849508004669724271131087248922745572546015885713533811931867725065701527757755430739318053762121094950340034116605638313966394204447935881245803941328770505416340444296498608747386379877845440245495941458820332681344643218533394419431367696490800156494836034294532719414854938068460642505150868566288048813841312036012759959105458144443152109483394362698003090820219939701901835989009732726188743848909843252011123658523238416391105448273686220794297373490966540580099218005783578868007442421704143576123737994953857507042871630528913242245415695769332829379835506816213325973835742264742493102771983656626197284888567655661031524583879650387087725242371535631373696682627286688636155392345407386128813139631005170879769378796068875067080508884501436216236848591368667074847971692230150536515630597922874402334264819360724344477382471951871783980616558271120427102352824397427264128992525430294071465796817534767671423274097384536218566812862167989892421187866554545310279390757586792293303890392172551034273428013661052)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [411425156777088921427987939973886881218683863212097606150238722567,3370394880500895060981120722470247692850714870646215065304534235404919,5122801291914932705403357430624743887949997696158265415026279646681748,50222797401262746169990733766364741082780915174993638758210323,748377999816022840333247343144973635033838057629375257,93912631899717705770135758702440095490916335147875,93912631899717705770135758702439554986393283255142,138853807247651611217246419145501916032035213433708,6130712573396331319565653252475016762869637171858140748705,93912631899717705770135784092538980818314859568101,769332280522487445668952135290388376817877682526018558,46773628245196809362216833052715978614657667488767]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 22050969879969983620043161164233142456945596241470594525792971611011500127124612081191070526650940948505462312708930881682727109854885804944075660250337091201196466799174594268701329512213455021998372815269031405568702268586677621190440246367479032281870252350859633706613735599575241385272032602226075566590866552589796585405908405314719993135983818964148561381013150351593129708961013791562199232693857492175290496917813192126253209387749558717740317730126513169606512069910266120583345536004475792972079722953816098206380045198345885646866796856923606572157343424440266556869300270402094272703271578554230861901321580251538290460339281624493209097608829538073268636627516830440712505709238137220209366185515565514383271796001508844453228747846124909003056278645674888433194058639436333545447391256937708972814237549908282768360870339750770625740878232595799876756670928534112646096194861113257349566408262373945396323324830266185360453937113946005653786459546667559787553637594017850808978000745232045409177056057747167852544981901182654942195852050768160042267589017559639789842587984996121808510948738010942971956150645932151472701573716263434419153620420958639779462721339141056967640622375916839473466886544300020827328885985098488225586662161151514679326192224638035160351922403647502448190512827619772206955892881900964550484518710592443915703013960725931176450354199484200703498695700943465508475811254652202396298500079475281377935124104333333064691300444547573158459140734232891470961028411325119632480649301177771514697236444716794814508698722051853727567384388934195860060444338723093505548795517755048698311509538577239349399163744586953860725089657056896045748674774284067335193829654851548047630213578006029460555191179049652983958978663121388073967688384729373153908258835424202521094027512466841277626688046325587739577108052641970362383346842885548990463274951154258688697680730086745222654962936557912199290039371926669448970917308114993294591641615683958340534336659632109162298682455328450056892449082511525590982627956061932707543160454083181465016315724044801417056123432003322313603355779644252720557142948307154856724123094110683823034810539181136296808804408320937825920512544480212944119355343151823045264618609882713005552009741567896029793071340251218491670395118628061407141318791559017738048736005245357891751650790550571420574612146824551279227380780368159898705341079283998298132846599265959794773835011427545953598820904532032667408723039069402273355803939535324399972275318461176041337687132904737484566664546787141690002004232346948118946137751804665909653688041518419800233810959567371808799813521145095179057884724957316668854888015776542249188154061253842467815378753675688772587398529623853029410370454350923892721819207652709530908907580129)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [50222797401262746169881831443463892384476696371481653923470341,83566909014040890659501596450295455530340484195074336174923074,11463944323696009005143525232231390986328005959,130815280589789915461141297103019863306235851300171,9342841195118140649903016394165082260288397009989611969881,3451284598551593038134002495229526786103285817349581643304489867763055,6130712573396331319565653252425499166020606458130330475908,1361291651268710394166040090185966261263749,1361291651268710394166040090199162011409798,11151701207193275549008200418371037280150904199,8631763264156368219624743373567302527330811444018667347336,9220241551848869541234348631993050271602285225754899406217,9367361123771994871636749946599487207374933721611048213898,138853807247642970504899067308465708315140188429709,1361291651268710394166040090177165873274254,11151701207193275549008200418587227645592133007,11151701207193275549008200418659302844969672080,11151701207193275549008200418371037271291780497,1361291651268710394166040090190348738518418,9220241551848869541234348631993050271602285260939271495059,11151701207193275549008200418371037281761516948,11151701207193275549008200418298975288066465173,11151701207193275549008200418298962085067808150,11151701207193275549008200418298975279207341463,9024082122618035767364480212517801023511794000359811734936,9024082122618035767364480212517801023511793947583253601689,2971284597203671494452746542490,9024082122618035767364480212517801023511721889989215673755,8631763264156368219624743373567302527330739368832443375004,8631763264156368219624743373567302527330811444026184195485,8631763264156368219624743373567302527330811426426481302942,9367361123771994871636749946599487207374933756804010237343,957901067777469863787264367146765812374117952263314849,957901067777469863787264367146765812374109155096550819,957901067777469863787264367146765812266022764039658917,8631763264156368219624743373567302527035591463653090549158,2812828269813671312266017529255,2812828260959180107091223666088,957901067777469863787264367146765812374117952263839146,1361291651268710394166040090177161578306987,11151701207193275549008200418587240839731666348,11151701207193275549008200418587240852885233069,11151701207193275549008200418659302846580284846,3109933883669921653864525028783,16949927642534542297961311927302912116793171378,138853807247642970504899067308465708315135893462453,939942135657947728728377487922347241058760723820109239,9367361123771994871636749946599487207374555403849186303416,16949927642534542297961311927302936310343949755,16949927642534542297961311927302912106055720382,411425156311144416623671963172228297332191260725249092227230096832,6130712573396331319565653252296735263325230171838393277891,50222797401262746169881831442814736434916514171193727757770182,3370394880500895060981120722437578591054154258568775913074992065469897,1143476699679198592729095452465757715671935269249637835,50222797401262746169881831444356566056708413586754130941730254,50222797401262746169881831443950907932093761936066085418720721,76737422325940181988448255562542999202815457101465509138783698,25963356136602866506544865778130387,138853807247642970504899067308465708246955434368470,3109933883669921653858887130583,620405440907495940638593263655564603953959621205714889277042515418,411425156311144416623671963188845594628521239744937826628372717021,138853807247642970504899067308465708308541239614943,91354736289327313297475177822572558354007397948896,3370394880500895060981120722470248359168950210902905196352466992127461,25476578302488006037503495057104358,7847125547233033124145269695666363563850891676907285765608,1137490388972702109395104580470382142599850040354561518,5149761238582083345198024445711763518623654654874989507330349849009647,5149771112815243830793496288246081208245894232667123592210964585012720,7700005975309907793742868381208526586064668245798711614962,138853807247642970504899067308465708315131866930676,9318321266465089304011049703153899655900926461018973298169,9220241551848869541234348631993050271601942949984195993082,411425156311144416623671963188180980630636032116362331531311603195,7847125547233033124145269695666305534083312535008338959869,28272923431334650315576185396588900566824747146190568145150026200963309054,50222797401262746169881831444356556137469701762815419007065599]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 252160748852458731040826765052431756668075549879626571894988656267239425030133705707765811139612905949539716630538597196465344277410052247738596685324408031182475761678821101976331055397276510934101363496638922142623787571313603964678222589979223029019081394836049229905871196286360257682544413436050203733122646208068435374664808668269922888926911620461539198560526652434893496985788394304662799920353855235757910255596040087888478661217819795526575641459686309547784904418856942653023320411518192715028668253648380944563496748467609679575160069649689071695607564912522830111015131200269289435925499166170882512258196093605982203964679402548327287215313677752684545211503001293633433890864236932505809896912117084227137025802627839886453326290664328476261533312872195497845838940476784261898100715506460142385576867090043131830142631844220731378221569559519610586279820087866282569667367187262931484141399132461266690817254592972585966169553262574580701102023966587751535417939583225488801994349629783484246938452999777022734913183764709951049640093472030423178476724791001294972674340768729495700062411905548178595449477013819231278421964232862615352574575024122517986257332665240495649101053046247491146621119209812022993008062011383962188883890572591630339164215525533117468712322525179662719596662597156326861199290201817661548345160604454274286764458663693083140294070465176236104395873282168650244247320934164089376310259113380305571398361822208721872090290943527011612331956410441038629203829702202339796557132704914833324766252485035162808636736662938106518585046561937622549290515460757573880529110326337849308111781021585502571399243738341895959202253604027921422275363022063029418324224079772346608428051689791965212408086666970901433578310785108060049968140992943594360304739828358390637093123169599340337512587472514779552185031578639980641574410252562718423443754818220312826216545868457611213117773289371208582335399125051171039661514750000817321234395862666643087234590092532688230859442827173773314536113975506227628522905017632443073808301002247401839947543308342811783826353905356654969404064636196226346117264318513189345695519519846185807201535227700622271311228009578470603314564383503736717436623146696467107552549418613606726220762977538824534236689003998587118448241513019090746233282041686052408169388763990309498098996140644051229348315939169399128171952831097574253942160005006287666312972354583679809155248683277552788722059911619980096393193554851312713511056952629868292737457953266174503898524644756688519971390370000040639288443768443839225972110898924770411738134496058203994020985409638710440723258459228347186321805394994395440668666446086672100142416764552012104120236894397448695231513253708801787913473043021512681882054246175977572004627031022306960873427446629852834224160403168904421498042494579578600372421819255705029978349672222096954080615162771754187282738863720004897303177396589393942604994344175038409029603452580471625758623509697344832394439338278768619891674488184305188529356414440)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [7847125547233033124145269695666305534968702196355215416833,50222797401262746169881831439244774837427399427066834157755907,5149761238582083345198024445711763518623654654875875545521038720392708,411425156311144416623671963192168664112856840716464259342063820293,50222797401262746169881831444356526438993294653284649029590535,3169355006294408417527798947336,42187652874742490529113817841247630800304418484367440431725022678343048718,42187706893367304086224126365816170071619952160414655514003130245983460891,6277850113386496786672133363970688349985764649057870569061,51428148128861085148667813742850892203139328011646754555387496,3451284598551593038134001603101704230438394232647690667279691037990517,421299389471630009537841992566126004692186795977501293361266351734,91354736289327313297475177829509218679464498487080,748377999682169350532916656797475621082312586025688941,11151701207193275549008200418731367034735189871,91354736289327313378852450198828922284037797207920,91354736289327313378852450199124322390796282781553,91354736289327313297673272421986072313927682383730,91354736289327313378852428438164169220712652496755,28042365962454143065972,93547256490393620752932189331297142460085773688695,91354736289327313297475177831723242317069428612984,295005056547932869278457721,1125517767559676457670208573241339144482674444942860155,1125517767559676457670208573241339144482639251980836732,1143476699679198592729095452465757715671900084877549437,302259497017435767581794174,1125517767559676457670208573241339144392600244782260096,1125517767559676457670208573241339144482674436352925569,1143476699679198592729095452465757715527784896801693571,939942135657947728728377487922347683852676089839968133,939942135657947728728377487922347683852676091987451783,939942135657947728728377487922347683852676091987976072,1143476699679198592729095452465757715581847883539439498,1143476699679198592729095452465757715293582323015638923,1137490388972691214376133159390950196731531561542803342,939942135657947728728377487922347683852676086350077839,205541889565299285780225936,1143476699679198592729095452465757715581742327738654610,91354736289327313378852426017655766424520383684499,229723061964382549497831316,91354736289327313378852450199862192153744664846229,1125517767559676457670208573241339144104334684258459542,1125517767559676457670208573241339144212451861640929176,379630897388925621103943578,748377999682169350534539447680909313019021304613789595,295005056547932869278457756,748377999682169350532916656779334797199812093082001309,8729842978771785106559677583304930778596273760780967632798,8729842978771785106559677583304935614742328186232921808799,8337524120310117558819940744354437118561345629891777421216,8337524120310117558819940744354437118561345629896073437089,3109936311410168766678024249251,9367361123771994871636749946599487206784547762291296690085,374782205314667648484761510,6130712573396331319565653252484931168239095589548016164777,91354736289327313378852426017655766424520383684522,7700005975309907793744199637474982432474592064483596623788,748377999682169350534539427852107725164585506213355437,9220241551849047996210556635968316867890208999334623535023,379620269830417386161758128,91354736289327313297475177825671521286398323679153,9220241551849494011114527248431147580779760407839491383219,3109936301521596900923434524596,3367459261470054914375727865781,3109858921857336197246878572470,63078448949738764646341577777643117005204664291020487573561271,3070215826380479234160023035832,70711404659968968767490681987788267715956854893612014846795706,3545741970973353268924210732987,19392152682966056951115399513923516,50222797401262746169881831443625775316653044234817264551681982,64283652482933007353008954999450928038732660256849855987605440,50222797401262746169881831443869748597625322240621447954325441,50222797401262746169881831443869748578282509126787381159550915,6130712573396331319568313169057610700844310505407366455236,1361291651268710394166040090168359848140741,23205285223946417571311622915186630,18904463642770898426850956665151431,19391231570947150864254851308314568,19311151821751001351771730061254601,411425156311144416623671963188180980442457060871753477737407340490,628632963694101970849368120469352584364692805663692048171588542412,11151701207193275549023919849434018264710275022,1143476699679198592729095452465757715293511951586418640,6130712573396331319565653252425496749055077479353913925590,7700005975309907793742868381059872226121122545562347823063,875220383129560,892812569173977,58145434444992562618330,58735730255351268270043,59326026065709973921756,59916321876068679573469,58736342854866250915806,59326638665224956567519,107115241440,107117273057,3951620676003615913322891599843,108191342564,4209126711137056274081923882982,103893360615,3832797777406804747994717904873,105505808362,864225266851820,57998473091917868851182,106041499631,58293620997097221677040,4090301396164705704361229639666,111946948595,4129915477421837873158001614837,1361291651836707020142247294472369527742454,6130712573396331319565653252484927541461240406900902715385,6130712573396331319565653252484927541461240415698069479420,64484519738465381137440794608441634353739248393620067274186751]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 215507957008821282584524074335061574481079160702591253013230500647482748224299896374554810913809433465849748926919713841005453454917831885247492498196930574821665553091478184240700381552231638907630420653613824421932665697878077329457451095927288522884939213445763834419849878601076198051769829757699206143687465821423086728661081961051832136828336267008739019455662404867441445551992863161470782417710130614424910865806879938989127002697076048586631460662945553489819134849109351085442574837668555033951678686349992340301191335431484854490850414779268533795058436174262533879026253887004547812007311296228908886903581200385148099410205111979934187145450212841680463187087910253546394610288165353099650737231011043204042754491636403277289444615398367318870821701964052212440461194319145729513650383595061331029304408040706542367735105934429168599540683775116542039279489057614396899360271396491837496642870226645768084416831833915308057145448231448701578773120174664431374321780572697769225071849653883163301499670301023408814144503876396872253198869106614811384912314343026237786721449561698982752523136066995474590780496002058238825619316854315153425679727917709182424964571001001949147371071871642576758776325569088877419207412728811383866038689553467297947645820601726421123562807932566153415475261016905885054461013783185008505940161572077733043925187854525346907098364087108840048314761962988407981968288265076094643707067462559279861815748246442513364538904375244856157959970351491117306421686070687652300261552074152688056528296658200158183307939619978445827812260360311444768858472652639160820053447650605182819636613314833245631819632282197873413642088759004943184744558551047556261576835669940034172678902041203903163678810352462414052365193467404273792779399864345795562947454440955170892145209041367912315401577304503562305371440988172684778835948599286889613296245303640999278621458395834587229903859675282206797263229775516483835571928699401605239424434061422933841012554358046816287743085368325371836049946389550533943621152649065344915211941534820014705205428902137364876946897763608717339961747591352765392886723095151668042202968147847992209983262146206628682852593527666172976389449054521113369344413139576205846964871061433439473083444773991905948743643007855460111750627711881733091982601582365978858363529648020400105532556020380509447111257717371448769683746269178376330290124468066028675521036181003061680617287538311435787534769592484257572034736064346560490407681032833910064274268404838137324571176352889014725663209156586934058489259490496904464113930443707911681841407786015348894876516523257280379328665767803960574308593480105050118407473975075171818430391682685524669443685607402466240503538911256987957843882875022876107611766152314963071609878211114486487505485779663281617592334104668199183276047343838643264388954239120911353700284139379028411780188138785060141114680597772632329671900305894966499863724275392765337439885884045337169437684645524739806102791615378113477458735155844004695267843435833762811156775426610987680457540632521158488956080710244914005942977606803160451383171334595121365034521397244499534705627183034301930729694653008465573606764068061931689000869384034)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [7871645475886887345879003248100785434864768346738059108352,748377999682169350532916656790221033218992287048491009,75733086048278313066234529254829683368384774705577933367402500,684580118643022976282637061775302166628936241826985750877506723849,4179203158565003618537237147569970898063908811502704703206159357042700,5068881398580974734757693314146734309431704301543932457655279659147279,231611788749521429565276337868694796563666303012446007764099375648666380034065,1393491766427348742648364964638198800511725734032102706507428514403025010958735923095286669333,11151701207193275549008200418370953708408070247,93547256490384980040703709966786388447044984004785,11151701207193275549008200418370973499617370291,11151701207193275549008200418803391631612371319,11151701207193275549033590517796805421193683321,579267826974465789584719034091630598376273192142707533096665768314,748377999682169351199559272028805940586747472575914495]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2302217782946629252791640795535521123081519484056781017578303552351353532842076975210191912025984323908379034277486955013718371270566750154011815875253696322652992243194303050007146942122764205326368421524584266005172110598782824303497438958271128389063351625043230229687990787072955585635480569192606597935640955943628569863385463412990216130534883289303610481859293738459458469653761873952105198868677671593032231551389650629169005985009557808473101774036275971255696603087470221889439589552351743120403784934230461837177652153236563520154801062737848199538068122415995270250743734771696805060102097777857575151552657176459207726241608031518152368883034658782602791838608951974232138206304794953705982992675804298154422230760202897864773508921822260485025201869793732487841695493228221881494730114443030336020271536849687132724558374959223537686351361280636896302239549361075171641083228127286680590223046613042852892679807242115446345700024033340527913341624461449536961831484482078614856691168169103046004638122860547794962598979868046247770576143624711407138147296424143034500013070647324852721059593498766616013097253788192965285065016386229577813372737586445921035994575696387833838091261978942935097386223788093934611390240201174591654015754497547210467988476791039270481156266454248236908235463317153125620927629268408934609793009656526392182196850477433849392370512375615460938146378817450994451066645329155834515573859728170577273075607957554107124731169099854371490964790489711210056256629564847081382010164835082289691178678734208413514433699918486264063576938419915421230197414803625125707310685425369380118369854209891673300033527847175351446275749900600802314996079666624482864725730950269950251634159037592776604396171913664451864999001893609011164876974815348526879244655256136304807867292590655301970273842470290986787284050909794878643636755604543433207859694576211900135851866580010897136788272188131638010324346264975961051734496500497188385021611122666194142186434475603363073188525548653522289316819844047193065379559362299016932811727361038521506372149586964831149199450025934780460837399168562091485589453772848349297478933472296688708463227395500953633797830994427669056514854206744080645873538929382382024933112965185345465183501782500551221704476228254393996977531042354531806258168388712426889799950530287145310148257847922864305342597970015544537313443436395308431968794500481939791591936278301821081276699641885728522795010594061533207699881461590497685655124463153683693538233434520555492120675276118676062617989282346748159149785931569216730288248691414738671919158370729883800322062273266407279871298926699226258568745499838552263292016661065454637000342568627419975236217552002978620480058536460657770543021558284046006474431621817508289954689737714386367685673007132441712032413583439746722047077702919424178038627934945812)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1361291651268710394166040090133172254073477,626987459136780764807213140385794898944609160478954419221064278666,626987459136780764807257878001103322060797588774230082208507323050,138853807247642970504899067308465708273352572560096,411425156311144416623671963188180980353290314766642226458573333246,1128510922912930146846689719778742977550623335637476097,91354736294777814398161241846631371086000264209188,138853807247642970504899067308465708282139806983019,1361291651268710394166040090199155032089596,618759936350174734596483032088316569526048096946670993170200749055]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1840178779797338406262210273911458324065016761257867860409208881756694076526501124039866523183580383239786504779395015247070710348051457849548178169394179685129939746030516563863506259338156068735893169165821245088803073603038756787803355276225302420987620790995314421773259411676797529182143719184295398718689182174865238587311503858911266244704953278060552805691123100756585733864595367811402078041368987526068941703919368061041905724974686199497549224023322403224858637920219317944785991577018457983519969254522263489573125398483646092750249740128717779102101847213211946417164957624115206736200533127465622944245702548850488003343852465017285264523124025215954350121901243952457131369575665609596834920661221819475917234494405497035486720211197486040570203226986237800198041533116525810151167526035001802363954814110244813296203915585254914023855106187895569040674957732563407945852755113828012247018548743950428742278065092380476307260214649023403857018908447009537033256535122542166756138501117357846592777964565133122301427330273003639839517668343730364847824891238012496485870753352721186501948848034484275025615969020734069499515295971838785692297123274568931336792345401655245055880403927348046740100790845184528866881978709272587542402674893872820362995158849691626241077424038385207801361283048252536812564962463503832684537937683336217230073913085222443213015620888023640944435283876765247324931249445658389517988504669450398684679304371732308247089713645092784244997094385211278460769080040155044451358286978171434916601351349532266215926858680788533830579066141270699677771759561546761974004832550266297929325220445494348245730318347122137993312954403042703511075333769055653405878428583254743574087492344781706004913210780461247176176286865296103653578311599965527493297258182068524673570868334269748429110878437663285242947747506130027900843501558269464473704835243243845840954840960719371323260441383185934059021156957656347623966524650252730620409493536681654084826361884177542799093633757134790896287638121912444854718254383402934747529278550426739321241602764571222885536491951371448454472223468967295275223596033972164509295780842733081440734053026113852001163669329979724940686056917034337029309729246894339420950838849073994450141527220606984615006532084024747058913522204977581411784240763795073444460675194402057484168598244911512505472889812932328558872803786670008596551163797534473030264906187030987694210427167541873597053537125921872769105600139194632718241243550931314125463702807416004742339413252595961321305690595809082233814103981674529742840783707973266367784429644636622557847933816792202781649978423637486932270052009483806609664083728569949676940790459741533555809371486622744081436856101587223859281770537108141166598292774749466706410488913334307996522151928935569255402966170946944161646044)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [9220241551848869541234348631993050271602051067170168398849,41634704358721181660867428481977389754950393283184541189739268460052898840,50222797401262746169881831439325934194866758040952901907965077,3070196483124697587720091854033,2357250630834178825629524256003,91354736289327313297673270001477669390180253394183,166173297274012499287846690690084529422,93547256490384980040594771240377471627888442697001,3370394880500895060981120722464801181381375093100811778983399997760827,748377999682169350532916656796262562435394314596771158,152372697392953822498283152011091326246957564454231,91354736289327313378852426017655766318955455538522,1361291651268710394166040090168359848142171,42186844066464426763862208950959649813739860140949084661536933194552042872,50222797401262746169881831444274861945197803750539485367952792,748377999682169350532916656790217933499472751716099538,91354736289327313297475177830837150085383246734821,748377999682169350532916656797476948653393150920517115,115104405641015798084089188776826109212730903160316,34157786409918319600251941146060287]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 463950659164791103152445768816552276510457477572204288559170417850364672282279651921461647963771249997579672447230442049304705782432456756769794986209778581092266519604552842921541397542966516474385578166259172080232987756690598015515264673800599837156922485820478272119703659948538454742051902079996491123018578902753077600718070743316702476865932143636673468848605945945735904281843256536295003635381934700020648348101596640332002201024863840220011939834481565911923660536206738371957290359274461220308258627872046215167456913820701334614538935341333419884179156359116431662752445430085379441702887516213709856476882983414851402448663888535297011062544438137855877045194552204684133039867423676809213102741781970788417970292866678746940030742668859860684583040132687805395374343776480390927635018713146416672176434766749990745612927053133893332423799514033868902321705008578696843978082074645631629545378290344323036840087375614437340879611329579065074747729628104831823382407933382627252145555051000331675339573282542907989869355051161475171013173146475164695592689672653754503694148986153813198859631754291541970313719223277203916985651911869936411700504178682349046843712093785116468068516233886681202611550884351760124379694969313077587875891184576923177559046702486287365289764916712814942070018107311419448324865107938929305206310076610089227238774672723275436567686467567703693536024497066797548728691556409148182630820674323629523249714287352107941887144912724724591111006613192148207832072082038471052364591348758024757591220104248217101507537753623902780676336587713398401574467627133786242540762010946350757087346528581684735229769655572525542444689330121663730597423156016837956525615170735845478881815344575050232999171643274464582876145249658929565915169382284590827924884522904729283302046993626937904443809442262205263123896172646155743343960965138873612738742002560901523769855807594253745739275053489231615730525193806290088930211615072735929399352767561359259618759714687480090239564264914968713778534388381896817391143342226475601857420533579228413044200548043698120438108701795094109379971449405553537953155961751323973202639740391195450550459036902142603491135683523329472432167200128498792216765584193875376759262988565415383463805906039584229384573275040400076152874301788547629694842799200588089592988690331953853161953962215484740735520552633528731414702497112476125812412463768213639367656004559218973523053231091664025270939978732387335686210880364274321296018352338229325083577868852653142686883381918878190570895937156227685873373665838775530616113038410633961897417251757410125327459641500960437746832934537548994209140069239620149955495917175755968470944561235706825762992123327704769001505393001224220841300078876101671309579740427014859474924440478919215585497827844908696871816968373262822725177552920504532561919609781120068694742)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [766339125169233756492470988752986167333618851694405148,516738653796259959982830314056774422681668730692957816665540585050,91354736289327313378852450198828850024133082703520,748377999682169351199559073936636037684898490628892344,1361291651268710394166040090185952034186946,295012140097652765769230019,626987459136780764807213140385794898924799701998749105564328912601,528257185697508402277914989432353868655546110560843561594772711134,5136281265248508025300690046040427824308001518214297009204457796200177,3370394880500895060981120722470247694554674965467718372644939038123766,1018639349365733248584754139141108804882751768650466274014425571201028701901647986311511860994,7079788370289321744,626987459136780764807213140385794898954513889719057069450483099434,9367361123771994871636749946599487206784367624903271638827,345594626592476584050025169206146385365254672543661509421119151763245440591692,411425156311144423566919875787834126649013629336845694871844841327,50222797401265304734514583774111444552813487592695696582502257,9391881052425849093370483499033884898839130133386405275511,295012730393388355805144953,6130712573396331325026789637589616680926767020221991937968,49015632055245890788897311031980366924383480707554947204835260,19428541816438275832438947790715998248441728519178436165040817624816392100725478320113,7156580327813276206970183257620418838763826526380261892671724061994373225848799722418292574389239114984515583]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 4691692753525775573224622827065181767937553374076714929727077179246061835394818419067409585365199372582154264060552083953540004055850204383013020581058697177745554521497997583786205373684654032670359431351856465279020243599638970659359814359948990919381170963265067179676049761356858170346617428195261017211381750702917276989993537100462346447876482068547825952371906663988976993594962939472055576044689206736923115451547076352706716570342218480528743561344433959938110382449973765805131813309794096040562275121914922118324103589226359750877737358776157329785062069824974983199594570427907880178636922456328531000654167567359187704666764682393634272455023637175396748420969935097479356381040067414090519495950297268790919211567602559203573923279291489802354467642976101067380486730016674833437826173562485436726325845335064571376976927290493625681007993641654957950650465584752754253239113630417243708982141372235437951093012424838611791308266161093281654843926230041430778185077332395211631974047622410042293674648435788213081715425123878800649489680624068167319859505169984269032719115227282404369141846504510145413270152556273485074765225550284045523052373281573004994204750347897156163410567931610732648920713732215427469254652866701626019698038351823213045569970936975650146629757763172109973351322572321301705947170969019684783216586689147890591512537566505001868104170290704449194572466095619546331443705293660829239121782524869590932457844113961635935706396698332311271527396679341982796522207564664938501578557486228900705255797526015102032198512165750387784260138966869137100353279306471575681862321506005278090565480011871408752435713622919025987060646302927479648963778720061382948015879444287185370765780756187020944153152439552037346470479958871461740114716534503922917740700808659766682804251430779031522579769689798517279613762452327387037447062776073046624408539940164386573650378930445044444489386254387909378558536898270239441726031065294731699810295233486600523477303407152876910516915785876149852072628350733688253010426220586520001190835115983035751784653135970118720378092788315252806252459503665375741157861683031940477680224265236767206542066893468648261172317957430978446565586084816990668989674009597998975037975279696657881159087337891494294020310411853026737657375360639750156669169426539133123401346914502100869085820374569404997767782364053247858466348718156234765438583450471448448251229336395390762870395510955491694866261054831515152190192393155520731053939937714483669282584748438949037187886620998241290360240825535626928062516176006252051338415732902038838010601435619247424824219169353635657908917052761778012026238341488287208304431079415020170394401855046476693573823899219039842977057103913152648784377105860805657169547534586150787570721161523552263166958719628626400747780809265205986807965932960034857)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1236264515630062957200010995125249092023851114538100909,91354736289327313297683173521791970594112513960202,91354736289327313297475177831723260313873872775471,35341174500896019235876788128887668997213405002368360730715262189323610420,4233123051898961592179345932753096073123249032689369992740978010515772,1001888332163498608682044671988550079605073,91354736289327313297475177831723260322669965797803,411425156311144416624564091014059958950102570601876505039714839039]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 26828540484371355276510946180370816278039796557535364581758909115403862281635309486300229056910537132304984160874553012688256976816521769843713822843466687779261688065426093031177871992341013563855856788257798784077120800998593752723107742062470906175179544244775148767029418402286104869044841961750432716776784975427912952913371019561565758203073517891799730384155317777697670240423433235735904454535334532815816148232243604478393189902527671901379800199723675030948328982641321131100465071773015463489878255605536575947153751024517941220760181033122382827137827675561383743114133480170619731830123890903089574715540645843487924162799146425136433701548386996541478152329322049813599515356895211515295348358087224732295876871381482744256655482903611270555038884366848495514207752775735804829431174328081168414292980470798631426452749435529086370910092706286683676144913031611323235494608609823933347923847096401853645222838824360557168749148518463216836431332552430979326117828834095604246630097028656566034700465975624548280287511350120256907251225311405443787745425863338831496008361240385962174444371239614656221485089705137229717965948160666809337909916174246196134352423156367503760849875126092415099448048859027105410859527764469679018323290839961158854991028812537998712043795995149338388032162419357329513751724855844377674399650538030501638452559375084483258931652130228297352340921691019757467903661805127757147714657196654057658300656821205622134330442534636494588912996878926636133464145895170278288953719915774614303253144377074636666916116489212057624641649869155747903711626303669592265630835759353733766952576434527574549259781290908201791409252777360667015004812336458692505774733880432648999807542278857936581575460608478279180870446406654582372546999301007789102919832578483471817738817051979011201221384074089998187436147661726135838940668918692348092054162285577621226535307352090880785630457097959612120753336670767866313387275133315783807094305063139989384693787169043089560028329608755899141515191076445018771255217540248620950236164233900185858256395153580939800184572156579928119116544736023443019239145374449475060114480555977321929859521432670863520000295044827057760033641327480588727977904085370597866185504696153321658344678003721466167735834480865892026852306952607808248930812270438224113387039448158561079330324713497534957150223937645880733993514898226132403979450502096984264941186156778679112813924590647813039389403057855411897596409420532555825366613804205012069353659468005704870433560969742079238601868841966141786316443522646883096906814668852602483440510684021340312202750358151672525335260713238710235198204656504479155706814643626658951654849129219967690876312791065885997992996561197954495507246559051132028354421068604)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [11151701207193275549008200418911530799227922949,1137490388972761999091682665639951696530802024910580230,4233123051898961592179345040625260222987869608759842211388563764374063,9220241551849627815585718432169996795827266060956909333066,91354736289327313297683173521791970594114393238213,5567640411922918262015362287432745902770153469533811374523102524271316,939942135657947728728377487922347683852676091182443386,75532218792745939281791783993287067824963706689874914905648028,7847125547233033124145269695666305534968702198549943217053,3370394880500895060988429033587179183800924566459951531875302070217727]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1452866585023143949265951639471880929225695773134663030447415829771278901678409669908313673916579064930459058304340904875284000697064109074311811230217220269557874049732439777659360976438319486940647954562558526068896588229024974302858193193640214922411937808706483246717227932801361657668994585367475840026826800633191994273707168482429165356715768444907496975719441663609151339843391261763993196925603585308635676303765965163634201869599079308864323871598174897305811451849971369469524793870622504035603115612194215851876486030782930866707883650094705456108421574340287290337717332030484751125971871806909537881983004074321831975526360232874532369085804786277322185040360474147355504681053007241835944159968615489660724779791561852389114707723195244765963960977685112776617402985147494631125642241494881222582197606561641818075309329076374883888763124494120423297541260904858254825164691847012110426462727613069877764291444752696079486702567260999235056169230544782461856483360560043318898587515992412180921785878263357223847486814790930575900246346934418972186841187992393342727810415831722719252828957306622976840171194863730031633098758675467173922596917498635293318857583707837504043239228298074350035537250308055426904540298117173186860007482997302208400629243724293673332320706792876844161589717190107322491638628492334790648149476131909826868477101641814286142399699918711010824619780294071263530815273370682437889706792306242309328998553487926370023880496195261167281179183462465420871626882963177590934614402489282548019151744843853593026602009700979913669787455012923647778559927426289979211793848493872103168411105192057791052130981549173232729551852090329339539112880236039649128239030408372837415313611764772434493078522888358105118394038511068418498894473792321201446279492933238342994144685629457861006341598487779005258719704218820941755681451226724156162683083664655590083250258161404115378118333874441975468238468948834246985770268486110590328868716973095884277648740664859112340946193993018707528511026517538725905060013783842839914797127170734868164096021589447222430727276294829788627915103154074435695051372685028632589374116652641583110153806916190957322130611839734462404408766371657832382033506085366136423678842217192960110431877760432834756423872610109097263187678990917095528705502388675021443793440269519096252321941285461137815094764971841243946671281537385513422915435181193296936107613935636771660956023240770798891559557205282286144278039293126414905614946165319435997521995091960693115354430635066177043329584054000039538025527972044340144092406281449060493894144887123670458566068762235571996191740914274812137857983646510341888871757821216132485354058060488873088842712166406803323693314498857598262915471090808404498555367207645458432173950473671771735122337036739624)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [939942135657947728728377487922347683852676086886951942,1361291651268710394166040090199161474542603,511802140124296341856365297606779470625099054073898618296034323490,1137490388972761999091682665639951696530802012025449535,6130712573396331319565653252475016762869475035669385375063,11151701207193275549008200418803308068728663422,11151701207193275558941946535358358929750519225,137392305610312067586695382475749407245886341180861,11151701207193275549008200418893377862790442435,9220241551848869541234348631993050269093167671191368822271]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 51223536005512437837089733134276971650695234784144617706300151517407417723580997670216302818151887326779482016401559507115375471346470175806005067438156217953567443393422748587644780278673707907695928929318079269705505280160018016505828631756009438288515579389482872881446766746868524035999842413865961167955937962073902546191380831902019861051173771267293110172942603840270440351609026524204386383121137103352507626843950887327150013928424092487049696104927301540359461017327385525804583882009058174990374310918177911356984418914228784177360724764544952951107614261274431746468622179697906115595118601816159437808310181171107513973757900957192065815543131620085871559799220476051903091238996356489556095453906128402609193281393938747653202308887534951132446797943096081628304648837839609632736187556067552558999748544125576588422824547424266525843026941098843029414160494755819025735342777655879409275004785826638790645700785725557778559491630441204736404829317762586745113331491006874433138962202571266708004323958680236872183359049424702361009636308308519289098277590772941099238163408187943743918020902191403166549100851557553490608171966587093038254896598587973352291035837092170358020317782156170582447731315711248077411294885378531824092645877029660287024245540409011120223977981614599685192640337513349871666558354859569129992953945531337170465520623446517358648798806531337376570644190920656524286809686846061657129968454470140187898355651737889431469234602406096712800866593805488044700718541129339462253953988082862735355634294998124103433662792411750397538004906827602876511369781255705683537456234338811626603761317643601731220657482650839318505728452109218626664412985949377929586091078422858629010912476693440182493420682804743158185819022469567192735369846489371270295734474940582863533305594865930645539739941648590933899906547600664811618772637389243838871835890124912808856695163451677712584126338742313047100481693011532310448493405340041464802985994297536494645849978004721781707995644341534520177976270393528997268068006596935827353149321340554516407464398370896479358262300721638563233396279706456280952972464734960412060059351840380150948929752666974414244020681719384744720376293708659745860573620643059034784842278375887664577435258325702020037871564648020949364916724598418136582124939494738093815317687178875803901699889766923542638866336822493161309834960313675072319091821445270073190984011673233621076186312818249255222964584086882671694614364250765785377885781755961251709903898271709902251487180209519734000664731692130896775761435242943851557441834248785509160756653676283160575445089529067479765034721107004540427318224777734180165094576381789466795617715979204259819150598266590175356500862682943995239524053098703735907238001340713871435851820800840212023151785496)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [166173297274012499287846690696526982937,50222797401262746169881831444356526438993294707327844558040863,11419342833298947758861666411178890579576254241,9342841195118140649903016394165082251876681712378056437543,1361291651268710394166040090139772545822505,50222797440177055077631211179741964616907375638274123553533853,268409573888082134455545758,91354736289327313297475177827737592658049493331884,91354736289327313297475177827737592658049493299156,91354736289327313297475177831722882013705002446826,748377999682169350532916656779339962216097337547845624,380893470410020684203521745705252287339166134720679563887263322074200917143551]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 12280393660010055555105073161234305305997097351801124196774887971375880494773059725269265907985660673549664171251326275843388911995658567791723835068880398080568023694958560819008885274065561224925295108295295554810015632018088879653202169378896545212193367856322250493346104813540986215370260319372256558825699518309625088247683466386276546577132752822558536264330956989613250604481107368768325782040196586614818034482870325406930734669198117499257774523677744145257680097937235837504242589471804901869491231816794031448060139882313685730094177011169929369884263806492255294014873420384396463399151000999667370788085325143746482821457247278799673304426033681004236444932745925214532074200012736590255042938403559818807318407100726873783120918111331787216677925345245370021666283189461533856505611499892988961945134201934999782491509309619352753036966604442091960707151453893741543338276695962172641377679052273520405551640744627143686797398587005731259481450005955022554685834914991741527859839371792762870981102968707047615110284774488756325882424953672350131709503280786466760553043200804029911129610396497929252680909336712064616605041693245784750488206051065961788220108712901000383464936527359394974994599786250980646841682255736707303481176897532500978193489695964916040376334698370560782305409470706748265568923732474078086497807874122054857419509736881475684759580146616853827286098537745094311735389131771992514186497833241963299916321421972563383907815446619939292935823883830649236336355792046984711243345199266924888014895478382820056366831861800445128821341903865087506616893199103159119605845519562803469011808866665203911940036460696766477332888901801024629250145964759832457245579207847200886364377478739349348522337072858355337243237329088690453313563159803061380341142541666736181694137927331901156880846137396375007940813002447728206512342589931523357011411999981052587126956689456261060889375754852452036871755602453289663552057512797050598298845607466644457839369140248495465984050868501594054226284584616272794711075634940560744654059259011976532923884884694586225769951458631826984143519722825929053908549573266550134507945345665959015462455773505942789843321760014983937901765540453316295754712699569441372021334485258101512797197690707325424517476816168656128627091611547214134100866403896108170900074675541023996906983151104516436128554388701846618266632568069532953449235585742412658392512805528941923202204166314859031657571508556440860156847495738760743530262990978184664922074796492866986287933158069108925994593129443945034365084124627825280226088590890416102498482087081049550388278219850626661087152988044109099000996190952931443624647094963829415446231278450229998992326956694423227419770332752681788560043303538842089536727970647587757282081047165475101793496424585836340463953258824806102330177528627167606517)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1137492581492892272042876269074795531307536689529254074,11151701207193275549008200418893377862252851589,1361291651268710394166040090043013106659737,91354736289327313297475177830985228441130651775399,6130712573396331319565653252484927543674849711140823003606,411425156311165376385143579179842961961610332290156511185771885026,91354736289327313297475177831723098190884894306796,91354736289327313297475177831723206396023743869422,5149761238582402131216595836480943868762381896415210491272158017712626,6130712573396331319565653252484927536738819889632896348659,11151701207193275549008200418893391057466847736,11151701207193275549008200418893377862790443517,93547256490384980040584837494261006635843010064895]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1894920864271149384204832758512543551162744378726678340691283232728831049952698350579685777816908470091715050101376581349415029209088224747896033528339095690322668579192244958742468214114287306766683583316423786040923311390459482306964239615317771466383553337427922233254811286385714733618778292009494163589297351952077972227296705048614714766356868522279056254710319289777469820111369763148617729362238798783520598150908990061807828044403337682458269384728846581601015567614657019361791869836505441377322872910073059149342267742766604885073780862898237289092769950995139577483317295621307816688802130866524757597126172775647143682659480062045007013866566259550133265576351323927360927906794843049601686029052131502504546356246042143000873398133209582784847944235975604657096466522224620455411364323804487716915662423848845035935917954850471090215683354195794081295183344309723455926732880439863379995707210270919531290242354087512574386394740327774798603422553608833780925150017748813841641405221093022128242262526134649576104000528182443576041349372180721694466501268799879727926894282825080117632684566878353819060500789787507916020482035365991771480453993669651408666381906269585565749567142225476566989470305872359507416115983073678488634997840012159317733581132481383828015318728357782271249128399810180072898585204182208914337381035660536700122040801048767134449931533203178860143663510493559933009646430864817605670370566431345205006284312848041209891100286624440018024247172432041142059939560177583233111594172538626477470304504232269217157021580458387605891660964356582821627691059420988214231842682372621889064440540464408316228625274597867540042524384035827758206227637982497096555089506208645420765757790365208985003606604123632129898083634147586011008853594665260284879657189171107549053267446891693733010781961741614395312861359426793685079471815178410818862346168999928587299731563017398207428438067399510879739999569385301842023134498008379836142565769421579630840786484727026377332857370374430709232023481848279639056732944748373700969704334605430987218561674098780419456785065119399995863017072107908999560315914019732978962598387883767859089630009279345721199610718265473567261757952218955977275351409649278385324471590028149335951647855505391853481889731952041726830801564097808031857440185627472956050205897106055207145320879352659909876850595612174813142234748301302236306259836423723162550359725686697458753409216493751932917864898620806629092415820445028727805091876973932420410363478254216279065951924822345655046054934338803787761331804571069149780840504889499524070777102723561944600312669288313219816069961967712598487022440983875750117104183620559773192412150670269383902029592595029100159991220403949191080507369166146636559531035299409913532017662272069239951645408850195607761586909)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [166173297274012499288225032654355591819,1361291651268710394166040090166170488566552,6130712573396331319565653252484932379378074111067756163937,166173297274012499287846690678541808514,11151701207193275549008200418911513208921158622,11151701207193275549008200418911394459786048500,11151701207193275549008200418911394459785556991]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 2385269304259446454227902006597043100277982100145220488087671822135772956698233401405137030006837794832767874665837318966041143108577943319680941854657257947246947446433332139892030409478371210791744567208732891478893869207181474657488504238317798132245213334998187198791920550465969333637742994204440233718352775161761596787407564712912340569747883556488426263479987603519376596571274571630913031773492929707624931601673307664568946206668688593506644756581801338278352864562947847665192560798532051673072331712037874277408716388733922544949014895244991682259653785285256817080808723361096152526081778075755998517160841418703692405809121946303444915855715271303093391693140564324076653278411645279182794916382221832180635501570809816411161269238894124703161212449349209411134138088209225768573470766228457495892178506206782564129026569549579467716714037059921798768689973990787704030246238455988623611360146105979388594221341627497398812530063378541423238027223366254991143001150660583742689688252434210611392799752765916985714509087253335413851351769653650349140050657494280764256927403582940326736308025497887082340001549755874871828601660707670970883102268690293758254097790671019665341026059413605941487167121870858425756408269177448779364028062606721181204315104190147192538624862971218087343167659863539197745901819633053822895044619027475427628398474883236287783132329754758270623477781672871405625726577002954364520116740572286716954711015405890621695635374280147592982584319208971043567063343898876547804359335838968047673640255848538981331896914607070854364698710698665268126825181723459169585154676223525532630178532002378532248313768576218338005465442005435247179394807398419341278180362341376789014656244979015090650394602977605018420097673948757908762209476900474901530594771964272014025899527491247762973212616014879299975061804744231447393281041023052873874482455355245317482696616172151135557289395133316593506738820453433365865198235099518011579803924692417668417873311205029371608171091952406905914190231061660548241051840757810381577260988035000012440038870109341373599396444178126364068398258808229955729580644255618923162805651374357918001178040776330564379011416046864009148172085400743308321848912739985101557287303556257523985920245119863746418785783036150280969157903975708393211034037954576122885661611993291954595116107424604516877033798871975571753392468847734401752711608059875737171340523830956040636970181764515911107549391154439331283151181740387212261778189069684126830963201607023277006557518852049349023398962575882307557899017777789305963984957089936603290548567180089469427777664565302744133172808127024811896711842956960999266727952905302978260963488190543940733829610464869648973834733455245696060222641760592483743741043498735028898669983005675240205526787097305196772314188792216771243705375887273840)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [20284826327394103916973472983184500]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 117 s50 29696 (Replay.Compact.unpack 117 29696 2749956039174721672910227727483141745507714585763402899181517403479416669020972326648503239308066006328988950644287442554217355601694643152014110440433085785036569482489721738924192967618992697379474765712168335486487042335811300634593750854832622551348693208508455492194084175475445089139458636824131713264073534772986070216161100036148230308683249060700704417976858154907157842290209345824585011465262522114077513424120094742288648899690050920690763770811835536960258824079426811130474796602132894842234276263216613164020690335053233297650858426450351269645595826593511284488121197738995454152946146657815893355959854008052154783250176209574417643386237284932485066)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 1837520948213663541457045840705584942867218553459268983862914761340737290240 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29812
  rw [show get s51 29812 = 1837520948213663541457045840705584942867218553459268983862914761340737290240 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have bit6 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (1837520948213663541457045840705584942867218553459268983862914761340737290240 : Nat).testBit i → i=52 ∨ i=146 ∨ i=164 ∨ i=189 ∨ i=210 ∨ i=219 ∨ i=244 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1837520948213663541457045840705584942867218553459268983862914761340737290240 : Nat) < 2^k := lt_of_lt_of_le (show (1837520948213663541457045840705584942867218553459268983862914761340737290240 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1837520948213663541457045840705584942867218553459268983862914761340737290240 : Nat).testBit i.val → i.val=52 ∨ i.val=146 ∨ i.val=164 ∨ i.val=189 ∨ i.val=210 ∨ i.val=219 ∨ i.val=244 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
