import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [43759800321,6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53961068554,178125447532556,107760998453261,178129742630926,354081671974927,389266044063760,459634788241425,354081671909394,459634788175891,389270339096596,459639083274261,459643378241558,50583172648983,59379265671192,182524567982105,59379802542106,182526178594843,332092513292316,340888606314525,340889143185438,54981756096543,72574479077408,195719781388321,125351037145122,195719781322787,195728371388452,477229122031653,354083819655206,406860377788455,477229121966120,406862525403177,477231269580842,477237712031787,85771840229420,94567933251629,217713235562542,94568470122543,217713772433456,217714846175281,367281180872754,376077273894963,376077810765876,90170423676981,125355332702262,230908448968759,230912744001592,371679764320313,406864673345594,512417789612091,406864673280060,512417789546557,406866820894782,512419937161279,512422084644928,178140481818689,195732667863106,230917039886404,230921334984773,442057099481158,477242008506439,512426380595272,459649822396489,477242008440906,512426380529739,477244156055628,512428528144461,512430675628110,24430153807,24430219344,28725579857,55572861010,63089053779,63089119316,204530908565590,239715280654423,239718501879896,459650896138329,486040249208922,486039175204955,521223547293788,450852653797469,521227842523230,486039173369951,521223545458784,208928418009185,244112790098018,244117085327459,459651433074788,490438295785573,525622667874406,459651431239783,490437758652520,525622130741353,525626425970794,490437756817515,525622128906348,208932176760941,204533591281774,208931637792879,200133397287024,244120844341361,239722258862194,525630184984691,521231599505524,525629646016629,33021399158,31410196599,31409672312,31408623737,33021464698,31947067515,31946543228,31945494653,33020809342,33020285055,33019236480,26576785537,22281818242,3664450022650534889795930886275,67385397380,66311000197,66309427334,67384742023,67383169160,60940718217,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312834621587,257308539654292,279308438048917,266113761120406,266113760596119,266113759547544,279307900653721,279307900129434,279307899080859,261711419117724,261711418069149,261707123101854,560817778692255,547623101763744,547623101239457,547623100190882,560817241297059,560817240772772,560817239724197,543220759761062,543220758712487,543216463745192,279309511921833,274910928015530,274910927491243,274910926442668,279308974526637,279308974002350,279308972953775,560818852565168,556420268658865,556420267086002,560818315169971,560818313597108,552017925607605,3723878398533908750322635641015,402469310533816,3278886625842204857,26418385896230088249530,27008753821368175268030,4089534573802983619,3050464403865959064571037159620,411265403556037,2525657627678480807669109723336,3723878398533872721526152499402,2287973139692965937119448633548,939895361003846468067685514317195322670919913877410009,2535607095586705459667439325402,2535602259293131206188419682523,2476109802076023349818413682910,1393966072005861603024280109615997102526693,113022570726,35568925878272918294762,421299991999875730985894114056278372704679270280566720515528003830,34388334222364423721210,245927382807899233248558364260268839169,75975725315,1851213178413910845215441182785897046577421,103893209358,71143887119,124232813446966944188149453422171183266167672803609,301051014280030654671982876,567357127332128,38960820608334628917538,3603249178610241828,39551188449896945848614,3675315566593610024,3675315569814835498,39846372388271364215084,3711313577287061806,3711348761659150640,3711348765417247026,333675922930111125498958131,336094069753274360757031220,31584104822205959606581,340930363327552033328271670,340930363831955191593767223,353021097515452191936155960,26566410312165589324089,33650104151658133000506,355432160788891122726408507,355439244338615427194229052,355439244482730615270084925,26861594246142497984830,33945143970446965805375,33945288085635041661248,360275537912893099765469505,360275538129065881879253314,27451890065298370400579,34535439789602838221124,34535655962384952004933,34535655966782998516038,120960507810119,129756600832328,116561923903817,116561923379530,129757137703243,120959970414924,120959969890637,129756063437134,129756062912847,47815474015675051315537,47815762246051203027283,3819501138447864149,4107731514599575895,48110657954049469682009,48110946184425621393755,3855534333513404765,4143764709665116511,4143782301851160929,48701314078768254816612,4215848693592887654,191337842970983,200134472864104,191337304002921,408630210234900743977505130,226526510551403,226525971583340,427975384820241810414702957,508035851194734,516831944216943,516832481087856,508035312226673,4305826106662457715,35273327472379380404597,3070233959382329738058779529591,298633162640810190536872315,113023684988,101212262781,3644649027093734715112788857216,295012141214655439283818881,114095001986,88860627331,128159419940173982030434693,282921849946846213524394374,927921278401404815230977597487212844559156470648508830,16950243427896386884961355425422411064659317165,225279077585519535849536928590647389032669293122374950944547083746281522074111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1318768891161479648035519540788852503850096720302837582592376935540417265286521298521529635678318699847815683154465248706601633445665712393079291198075437882156251595652945196761304580721190605731923473210112768194582581087459385037532897708664713545598131671949515092835239729198439002736924773167958249494346135184660857119242492022487041580213819103654928039821544977225080427708565727094828809058027729918168861946766327977821520665827238179863813834368424495240063868724764317023222586234192669389990008743745867085241780980422265764928900168385383672702944024551334558235370303146311155179438079163696022765449999558296181096326258972523866468191878384957576700589657181281927147776179711066960013106986044976772587804303899001530741180163645695666083366223662576678084801136816897551158034515146406403327743854126875084322938324106085327868035405016797635741399211334969614937038895047718227513924933638925953421728339043459561262365161282724710414349654381563031618906176023945163253711666646455716383672195676375793517176994839798410045456321037549906467231078249270674700386858642689484814830856730929312737311319193313969163957901565720596250265998965627816450007911052049678547828538793419634556726899896435935621520653181322944733439800953380708962656077371787672637601800554600155194372352070092613121719069728240205671398202470159442142660843219076630419511035200014416917741832275511228953460609583889612082994741331703594897194002441987642226983350674349537328127381937683597387084947945684431261642438383487067196760010721700091430162873430014558380597037856802563008390753574397996268526307776736493218298671485422753835526140061876172517560818317826017983297453335005200172659159517673012122307434415279948742823609536304237633999958708300883506499289980450799610055512128719168312957765448432741856091494812088980919652987235950418324686749311193063309252515421003919217203794653210016919455681678362276233700359390583069026120317867259759365168282939203327598916133892086632764488574196998870160708471845721351107366840924723281875414856288325591625142224045245867157060865034233793306448716931745771061887918295884380182691681897654637869387573900128979371322823665615865497394365795808749349473413332164888729013028647526624561291171817157972192462271125606549762480655357990037028443420915640918387326553228716306891617127989233386311385722404637581004549330423640411144257615870120927327455735173274281768844467927957662243250208801231240448343822780695623585057056514296843155089722248068232587115801794571412650767122907449319446108432861065490722040514271519957570696779323873775546925707904952657384380210626449336839655693438950287886702085487749989827251474553531518545159610135660290333383236099340044964651438861182620450239862309592514328490736012168847792403204364053792498526259413965638165900347371232120857742665627479873330682289875799670814023250452500282843562360781620946827542093723983402585679843564291814249457440761974388440317980992314010180555413756974318044164368649891861642075329387529563881829413973699236945202419929177870909975907966431930878427934803943298593816986459916356311636669817923382214984848895570930304622934581502448791523731141523951241937776549057176963061126249271470608719691597955059310702861077767928404650030268295688336120529246536927463938189857647341126331683363468907773155224368575607655352521289356263059116628838574818897432981299767429677466019836919684102486278914456582116894479775509972041952191200487107257132127618919212669900530749918734044984527055126788846749999871034366538163834518065108457468590518937118635609400414163907845012529075511283391756423757698023301478103766115559948419534324813891357279022327936049620551212736911370692601941649931522573696768893446815703328753296212784714576386258203594696895937265875887399343778432314085646947280271476409111320511871597805657940789242273726466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [106041807371,113271640446199185986434165831369732838181170942484,20203726429766389551700286065250918,104429884007,398962198239209832510427787,309513495017344052397380236,309513495017344022600520333,155537931874323529341201828037962338968,111413269145,102821106330,3119762450584397507533415060123,3119741889989765757008772010672,664306290536714091588688754921885205435061,110876398262,206039913664162661956565979142877582030,1687928825927061061317168802061840272659154,2846466294286095059,11419337390776947090125353261803477838547456756,113021522677,5263591170488516853157416240474555842886439674,2476109802223759500190706930503,298632719882923624488342345,36749967911727208600395,11107116066966717957808648679756774071329493846,102822351703,3981659314751443808,170161711705452658319556149254280450918,6106201633343769542330491076239390757228767674268512031595,19311171596153290128352630305919855,110339462011,102823269244,691536856232048342935885582100866900300672,35569376273417611514831,87048562582899218348250065,6106201633343769678445432173376380483713773490101055001555,2535607095586705494856106382292,20771693327046291413861224790463445,139584825691600975809045932569519502118186385347549,3070233959825051595829419381726,630278267457802266306559021899830597679920468011718493082873631739,4341894499788002300,3356919848703433330536339751434699589466628998396536839446215068095487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 77678873899568477554146659183013880185149710670600507542938667936920316187121591394216030078664365630452057350470681131090909119027573300070477361830207089646769857796065004391988371951319563133608467117087673468207787528706863394111881430815697779792365969560958473255633694860936827430249280051808278377554682769524995681137544139869644298528982690658622719878892264158449813724632210618119213790180509030071060806862696983591244215251130269249063038648299847984905990459009424890813600620378136666074354516993184749820938093247135365133973522518069109861656711578160921534340626999872975840286944384872159077104860713366967065527421761380022265110692088338821658825568527538768520097643512129190745018266522470550999797950128917819779865203671500321931337928125921602611098783678890264147445952003644040597261741244923493360715501610223527590410080698977610077673050124199859850877569088267256677101867253452190216681975923501560996698402548905195522859854023801873691123909854016312601755044524515928953127392941904068459585130037466254252414433450586872361202551445507809671661748795944907618436766168700832113811713031753495064602463463824761466053691048670969399630261090743264252840421061331978073995639835561308573901082205507704699782976668401008717228372625259297090299999743390258863289334645583464982445050988222996563547354721414906484262566461395934082399888387303861315167857344850347541679433143859339361697236680051780759045309035193688387653727800468616758352375061242239589742086747982765478979163936927180652444920870865432741980049619957015359287438076668205800421644880841006454599871209796501609887222020145574302014584491553101867717017215604135062848530904584437296421627754701782923611046407473816885875412670998262902759010539383061553484934339276014635988450573320384170309672296142231014181271110061890491802787743534892029716199990661352286912646078817580465737695304743547399064006539743854499442894952602788054340111261704224550980368020930317993623344864346661112440735508839809652012060775165846538972384432621204399124413033009032188837002891483328094461598908040080160075539952130387755787630763081256629097036140724082813063769457953004116973397784711538363395195898566535305002811010380001522829299909316020552873164411849377633557838914134625751800417715823965121615044361029063820409827202851591278266786272789235904013992500100830674915274514262639633465990271190801174211153881485524080437561172300201082051661125215782333951674811091554176565050250794432991375534845744810477829538555619301750314029570590194563333758372660397196848301421259472241117231057810142171547224905412203161843971610709268941995145758400755137090959397953724582899367339408941350189220976923161627740572595405031049695608895694257491709092155784367275119395582909445871429940397605299645199751720736413615524020)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20771693323419513955017337266344996,4159632083584116938448679408787,30992779772593399954107639445525688,1143478892065595193827948025131277740102664411808732351,4341991270772511937,745385941570284384575858370063454159641444582888969462,115170055415,3793190947490656690368984847609,90989494820591355539045217232687390385375911220613,27747505066844585657975383476114822,745385941570284384575858290824411016951950221945738670,58441194949686898070959,927969149003464236064694471806101821811470682922292668,50022003780352161205955650784929453481747946852675305861748209,2327189436991468296201455574125857526169739209469690729740643814422962531582252543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12022701475140678023047208202959947202274826590136719908125471088510442201933185404577644768628615726050609508521615586584932418830762740189322837744915150063590827019911718864734219567335768155516538332344679445281607130488305729995470794241895749845762341586018778739060664538317756735465378648207021010460358280462271165057517891584691363784203185204334378980400112529510376777278151999667542704263961918334626146605582569699134931801304989833509842495691574102226660990219029934436340026506328598435398880145081857349479784922049258579878933228477549691040854366220398665152480305642855058517509600359511006805424744171558880769973506250082427901776762680180724190217363849329485078623759267404526451873638124678705021611312967981233972268180366617945791420435502428973730810489477827750260129459328800030986964932670852059752681078396637859629050245262122027231735791688538633683596527898629446279055921786404382275852528950015393262313161935321362470801383475958436920274270234606647363450283186055164401924673446204196552660710769055425242152719959175964941000811685910197880112133743948947334267921523497014527273591112948937026299881421848021177402731364725669065234191292141521746604882412087349106847021335004702566485427507081022336845396976522410359660055894011672442240015696244826277973911503772059828444175758829209697281496710526016330192969069498436014304479290987094743174931867207667837424652988594319111276796677285193442057969742456338507491009002161347262167471743724384305353676084891610895690866624323161322906316532758496298193928407063228711314929509579450229122724444441894325019159605556398288396382401600486909057868913206631945431421116216808969512297824219567843179446602807369738077340958213076245814017699834619623626033215625902556330990039323271018703836945493288741793741347681151510666323847977935916590387285704968395388308569379764419027011640578931829485471027503694395137448423627875606539859640151292940005414346908586026722359551438641207708206638864553538427211412732486191151458886157515067695315471425214153239534190605121574091291285332160490783354258463203459271499556064878509221683106198699639596339048968678794800887734954412409221688172031167995784670553673284864324974057011174146038079481660320204695788402790474136584909677014412766112376892680253897331063753617771819590400394393542457700618816475623946243692305171039216181411386080705508502177409202738474887580427084301108562606506470319005224250829007650839191459897261695861576739309814199480984419810736517674723643315494826517105019059549622385409734305021134326301735645343465822554904210216410010455590947631115437740961700644500982509956499928316167240007986345278079621151087485558443260821997757672979190726206926133791145)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [46408119009614821452725243974273801693513428997710,11107116066966718205449849568656267463516624586,20771554662043051476821303970764495,110337103568,83493557969,3080135061992547499192058255058,3793228427437187229510511695590,110874171111,2535607095586705494845100037866,1146423081359709051173494930149916368470526892401301326,33207904797208590686032,745385941570300718131336636010518240546299135096919946,678014171755499629683932486713066645998602629731713846127071598483,111947913108,88861415318,15879524546096338133801538844875281154643728290,2535607095586705459660727424931,20771633898668043649855447486044072,29045579300823467150449069700650921,2535607095143983601891693959084,4269913877743048621,29045668442177702254745893687465906,3050464403865959057973161629619,30830530399284500837764649860339636,150546087677538899263795344071179902791598500124612,309521907705524744099862469,6106201633343279051173327439292816852719406069657371547624,797434986351212815202869200581544619647617973362393885669446890469937917885973814566029710947967992141823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 107396343389751719971551614529659215790701710362949911330087066191184497840126342351369760386118177789781956605488331025866935174686432026970430931316451129615677672481730713186585554682201504229367688828974990518057146007961498959387228085540740727156670682975797072114739731493011891136048104512576538568890271006726096967078382351835477871026581367010884997809696750769507494096711550306668611273977508733575356536246901541653544652119499115872787642112221539647477312525356716822244087245250694684137128982225302586124604273088093534922333601337405704473825951694501458818931430963128743794026823834365162318135083736784424493409825880431935271139589791571605672159114652204009153679157098735900640434304291681405745710093013502815831710708772196370600044571241178468037840335396768757762751011209051423784950887567893585534967249366932836186683939926358185086476085613311646994601667029678812192648591230285333318545874038399315231820078382031718008012113459715413121841232367030574735548577927198945251805372754913989681736713463290352936797451000214675788831808993872944186615359926386588425657343808821176204086336265206675945868327975721358346088549428082433502622374844859465943748110131074079930804656206291882531142549731252221470938613946819842224860034662338471640742613510405053898655404489902163757862057626456179314437748954983232844555760885786112246340641917918335738477263806987398751391541968038445051157629161543249725351894815559485940693970962244838145366116153972641709281504828103574238346642172313100896843641511467091793844596631088725349499398681744357642920864783462493511693329137338275538565913670206097641578958942257386767312612239665249736976938627867213751267830745018939173038256066212995049519056348303679060290721261774291411965444204487922285467702240122746574710726026292633700293263820025818345834902459792436947704154951313105512482379967906181406770129507081055386365133515471074072150018284010651640655465931859344548447522397570891401577927863804986951610447586337046909358899517976149101299836782344706107012619845618038812653238709886586892134780631792237816265310302962730684894320162112490860474602020104201958629837731459152817495893319336024922703311753122844907807707156265397456785299654030742258064465519361931915582663220814191105514285173929972135451389018277510814839726266750985046655041937304700843432560095563447830063634167352881149063336297007513958967633596169975822827737528732631809440542890969772472499421394492034796480688972284306926044350944788383731168891403972047982257777296051018014103900001520155947613978732975635499673876149849519242626058078404466751574120814294574812904752552087837194201961330968596321998998097206474439300336250150922239048818539947457126807461827556357367452699340327460219282328026584793360412724029283769880)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521907705489559727773818,149815024779071211435846041416216009612302814353539,2535607095143983637077412976828,2535607095143983575504761297087,90989494820584044136031288042829687421715629349172,36454243479822439192885,2446396823280976503628763994487,90989494820584044704107125252900008312029169195445,112487012790,11463938845275359539659228187863378924284352962,27499887400573905430997806588410046481387177485358161701054922567040506367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 56058080270539611965604778060726694495096503240388400385670431541477784172523871685700134179850691680405867126906700386449901846457652420547588642070673251634201486877812875052191289852213127500439173581906937610421301745232839236127417100787499393528044893371638576040409386894694113353524701939554934777435871460897108303286272187982408181613322281226746324806009106490203023704880793036787000452335024256096868058309732704340198424008876293060060453988039327611605624066504765009479715909644464745641223048905443170515733102337687858841210473463279664530720582428606283824980526341380544135233423323143970822390208999932645332020500859137030168879600935655327771956659110209824530014363121926569413002344128243410658055329620534730866757391525472540061543096241439335444784033462256510170115540860489308216715954724647068962574604036804855386978831859083429771042834548018409057066540919400120693642808468232195650422049157904748029263134677275140259849536855679603728725905267931815508555301535283874618963840214643352461817328182905386259128990588492574540797444525845952796280574366327891423640762944312667700099370465394996905558142325224798686238388505762423309806656553736151570273865481183756577158162017531876211964899855574487203454307473207201637899625060127774842329018735357575130204149730696087300871358747320080205432271701378421726465802554979327493681452537332095690731188682020901817103834306628735245106539889279304009469657901841307761190914972856996626996739277326883517751572776807349169233325451594261217756813878197283569176021562821471333990096937770887689540232485981733950655079565856441907669435989269237675110065855736228903579569576854565026460532537479338379725318600564465844650385090314432385876714274433101050793312643133286322482237328066482684130155106982771738797681407347502648578784446323588751645190599685469398702978676422137859879747811551937882125605548615479561337707868594840495650056353513775346670124009984702663954226841741364289030114281504137971683056210777015081639632065938972116637453588461577363865948921942335111098356202315753974768440048624795895426360000233119949046518024970323615186226645355004256143367901641933867672799162638885816119770090995244808628505395681508057557655684578892667194816030376252321902259102614416853806428357856508889493435298698291501176224063654345304603956594938707828378588261894683904065389259045062664037686618028212169905900970662297496212724926615820208670041378121509820014168599148965539122209973579582022868703269870205323322029217636166133589183865437949224744130923570245518671066618753119147650551151198922102939925341911141867160041244363670641248478046527867509835230960548009019216602979841721106409664035824320332086464949265276050868688)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [642530209001119204771914347996292357757457,11107116066965825700199126380893276190916090620,4630248025539222269,2476109802223759500190706932478,298633162586736208682523394,102823140100,3793203040733890052310565657349,101211740935,84415795587345972134682132478004566796,85080409585238431989793608843868183317,105503628054,5397422868257550026254447765783847490593233688,4449804951267810076,212794558696989165735156509,111950076702,295012731618618159744031520,3654553756333927461526158711585,30506011840789780536677430304971557,2535573241236033231813224667942,111413074727,102286269224,2535609513438236562946138282793,5709682307680071622100935627690770145496963884,82218076222093279770184800738198660456826944265012,673539249555000254979021396260738522033232052575705934,4449958882895698770,298632719882923624488344405,696982703330828670541330989334585740630871,696982703330828670541331043375582245821273,164169962141981975157975204101801614179,287752387290192760381086604,1236260128716436345514581411448730030123252846247353233,4139814153767620153341457406866,543186127362997,3724022260706406862396331924410,3783443383625320935505759411135,231612120073799163366196684609419519127159648612605589824744439811879765679078,4558164021478562791,1377627200182420534848886272984723813571566,231612120073799159348655363647975775596791913295835659464344480428919064763383,81092076481532481588218929402447567864,766340221429402344126227748503299586765732518552280061,101210364926,3477132997756328959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 67506292304890744350053168069641507828438648740280986577054906676082101190373692568657726489368866841389728355326729667938541165371305051985121460059024169955196306502913122806100863368722912961129284952836325825969598024716044052197436477203597206961845221536349801478645971135069064349990436203089074100582393127615922209363243097772119812854874286914871614895906423512003186071467019651214710285929134046676551241189406652355392918981817221960717299899058316476969945302479283479808771715340500593327288855446656749299958652590615018908667807896486579309107355505023738074061813353409629809168229573121237435105777661806628361719581173509523210708391727683827099941516613827975051389746713743294557856373288088207813786698636720219659825553620688460527592925792105049417337591090924991755552806708188507567547956303383245938814148785458850675637581858279150895355828437150179229314659294951122025149153536445477525159718283213388971382697432451509940883507114049767431889412605488358056556069114992717145317946774852494264214214870727235401206928589564381660313162912123183721261033512311878713104780287719150097268437558827307508707327524876358943351200306339625466137340643881103058127176355803853112460983798515285791820648659552570979833897935724020897729769574840845081592574096634201029356827576071981099215703545982761735912362351930662545638499565916158472960836346183076539629183631042487415690821326680411889920022874819381224000034706335386036536913031879809027817663291200900489532275153901310248187656022558960864909508009676867212865680852952188166177842798558965685032505715464401072670744256529963067306591622317254123144848395909650810792707700505103943281025720050450612315208612695171615657400349559135114861838966391369443649206150158354507625031253989337000455227279001396147128733611130418811151098946068794270857585202487489770723574835250825583358487852619283331757815100970870595974294574824447936630389859925301146084901476542795109807154467424219050288725251176880363009509371577660082962821514174225846103787211102672050522732525316454648054500106056948769055851813812189136713745332003470326516753589916483670406407438997532963434011611088327342913762059089558589368721072841437430672126229428778282765343357121613554279357146253752619840757110215005834442431518713594284943171223631311854161118082201758667327027753001630552020410718329794073628813403450246724846686215064551730731809148115444190768812118948826238915772094173730876076691462602822975851943888614634140828224021825506048527735906334083828491865053885473574597160987062407350854997241662937386509040989377560348859033143395398897922063034643697958639137641855241682319747726875703914359271966526749956285866272815983163813515710125619086892776106577602660927110034569434626900270215023095793757691719384859615221709844971878983459875131959739346517896051973823022105112)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [102822878243,3783443383625320942102829177902,1010230405321830141081739140147,168166328030740151380266563952244792406,543192568765539,4449694986146389093,3070233965875637697401241181286,139590177222473227047883006925876923121614013045906,164169799882636229055569761697606835369,85080734143412216745472401551610256557,3329954960299301857737040845921083134873687057242150947444318878440648,90258610055884618562784219445583786952329452723499,10053910126881663160460827010351974620823389091240582126932,3367337155829698741366789119396,36452946262794277952990,30993968198658628869399034602167780,739398533577806795266815202566343266037474598232923643,298612794858968338530016765,1687964709159245638406604151262992512556543]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7711869102653915199608976211524928177673719553210689954172986561507865842327324309653025900626599194455748444051256256477236397355012037887222307418287092837670546503538813019443276418799634873518199075269814074583660526911690842436153827687532988279613427892075417936713036103331417248419457739008786666886104952428684791075820604265015292239659506173424930381990500162262535197847639243345048338380759819985576530199269650259713379327569418314505595300342645786697931464839438366079838494269661136929148827991636856091954630723215164674323639115375686865471168478537243507905834055099719473720716553080961391027235576917872326808571572517674955151035919333315142328277198929204390083399752573051979073090763272477096194899707053355175163829395767580333732345942609646034222078832051379003382587881245123075020251712119936338641115583769421873976183237353447593818418196169134800195401076603845048258907568588220915044916551513276376000693503930414670950397969370591045316620868577284881421667608961193620755226012147428217919851444137938560683449548232792144347783814849551522178066981332803634810732248380170451827319198713695734275846718095004585747311750066366662354298407522224899879057407330818568461132818696761484326183774426967569298320692799181354947854557690464607402988891921270216037051860342711615984211024621446463317436102843637556854613322959543058026792232231457082229962294393396499452328601059973996368451863069045791061297951294140059411055640486528648971931457809281839952364750133317465448163897909211845580145844921194276139455749718487938570473613425288645573709270093761373811296301267143289491166186905132359100050487607453485091486463881177060188608908528632504832429785312329165060747129935259484133486873081828601843837448829439666056700213524796903800879116483960260953398114250421197879318900254170995007052273426281977360824665112443542582522349412924299615391650312312295750651892021322167156043189320308078175425221029268389056739461507064727556199234644847650355552928859748214856957867119658914197537344132275728035510481078903175048699156412509847876886194033697900921826821377204281711827119981479403136938854610356227033915631057268599201718705177347621649307215661758513337951844881102466055092105025381954006040693739074066038334889340499796129838684318139695261612473793432253210462856563964448145335997538510643874648048679767227186556126358217604638089349978717550449425771467772392273040042366276590467865926395551946338695136792466330885527236849249781389402183075835441838542377953670154395565266421240047679160906343710413631932957362061167561270418920977726287232966412383602339198479825372054925789303604470725222327539659783140105797188073910139294737162992279408563546958892842963524890153127733591678114823911726067857895798801110667865)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [206050378981439962524507080602678173184,110873255425,114096840194,96378527235,3080137487223749159026731195908,10750260563047781441628968149718595423750823435,691532202473600847616202951691865775644173,110874041870,3733769820882015423174544137743,113021459984,2535592580064145896618587561490,6057152789627378036638135961494435449032411509485650976282,20771574470294229302011635870473755,3783443383625320961880615788065,1393961419220890522387756268072867463962166,3387146614605051960202877410871,82763587054603863516938471999044843153484189780953392929971823,696982703249669319146011483929693956578956,24989404407358533174847019681226389,49620195652627480876139609798590675987639975447248905958203232,45499641873005102055632682620851331815787247908526345452588193285741092731,189996297744094034236559430560121990672598696390889607289800570459415595967985030758539158,9367540714189182543750874475916069208311100947103120072610,189998240879862679745806011973717479064918632103263988742162452123519387040569879136444346,3525793483219698923553518919612,3763624267462954343046103834558,3477198972749946815,4630195248981090240,28883389355890008686047255474610113,2387020432536786422964406853573,30993968323178136404222341790277579,2535573237251032055952574422988,2476109802223759500190170062797,164175317361724532192454917425088831443,139584557902952280211451360421626915989194032422875,12683686115415112005547075252980096446729629335456040881270107282297452712599517141828534112329705,97341202227776700001516629704813504085751735970658785193729142567731383668396700017374311220023566335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 475741812451665779931310381537664736982427141521836089763801612458166197031399428751136919603688560981875058087599335553650994659639143889385215710801966210448346956196756718999699513433633310257627713934138305066215447898342726605011785159991243810788762225856104410822168619919628094163214133452168306037281421015836764531563407059589742163660594372971506149644768615031932761204038866160842944155691571690320213100176811913461102826503360001610826852054759170446301172333316530682535234293715627595597319913784777959264038953127790311139480299402701796948449324328679818260785193378790895324175695726782489049392599996437491327699495542830734796217246755406909171790486647650172054133719633282942215147740370244261693575482085661764883735980680256303394094999102377987832746596678518548132012055185838154573018967129122050794345919539334725734923012915739635785026465298071579957215737303082121932547726111377257304306853254805191643215851960067353191494194791668381558800732051738202085922848097515175804059608805412086386247789117683379105305444145510650129193891443734799744197145422742092436338330592850113940624546354977808805696918980803137193563206990969435197519330806928169395212806764698685189115068406396918090332801000433260585259978450459232668731570091413914026982767437014463894167376583267232022634648585498352316599416536633269238491977847788081052364133245911527278998000916564782903298241312049582782326537770626322795511713460781795841969116804229559299437432137586707199766760176571573520624460903560702708490403540147496646150534488764228371484000759162132206436282492624519833435066868939905449418522630597833158765342117013095346276107164418760892429895585888841132423501807149855321290102919269818286244167657837702777590348868938870296916812364844929468411985416656234251355704114738921422684874574084523923999934950546601365974798613516230041287597187611544838225628275964091515326105972100626637359809509111216034820571116076864656789325022357013973306800019817889133601958353472607985872847209505309676840116704434078985264790054877101929365948811524053023214391966106668807137674882062527469114149471166195622917854276919004835365298839152848463385267200396405888970695539110888888741950012518224880479056513320898805611099164371933597099556090681567763567161759288707384696862469871657266008173512656704643109662583583769331083749185077474190145203116698349773964416533256200286408063385112646886831287919655134531403596314666772734160956993815381737298325124010047575070775540764317282460743525185937582240389095292040071514912313217223476798681185061382027391794689885774123233394284839369349843752267782447514998144427600004304234694260424995620815457267170396056977106407412982934995492977688397230208473575719099932777561691946753561047349730122227067928997558834159216073090066964929703177697702317266198483710996673085832635290780174988)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535592586410600569467410292926,170160738040834823332775934248253661377,3477185776999669954,3783443398825456104031044739267,6057152789627378036638135961494435448736128673008797491537,3437809562334904491576190506937799719238302172093213112862490214736241,302259497341747723753038194,302259497341747719458070899,4233768524702359924,112486949237,93181390088923672619565805196524728480099152077206,90256201412027095947035129606705710805525133173149,33945288092232380031390,291385511383800743386161571,582750290125220,4697656368816751514474000655759817566502984394807290830560637775059193475891580744404699841192052583566090741,6277814190407135837990459830585531428437478144279383122431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 86768041731870078730177322080689965247393876076652834884071434615771601270649412581751443736521423174755551042052376266500280569068939268482942993928493674444966747714600743713376914180212871120113092617622879825470713162228335395685284877401103678588305631717639938155539652096815137966245272252180952823005576379822088187603648813764451652670587060740401449892456473727354535834481790066326852937444560397071119675064576697091504269778992224397484685948673689507314165779729175793682554656026343048048207436225508261323143581085499107391285031533342902521542146088682699679444204011121734307955527107634716338353209697832526052446478679860740297541362425814190123359468977582716550547930779880636604924311655318637412634361101444325411039227213005330375829322730352000840920609033929248439265963846058160436389585266158679828387100093545171223463365097414609588676795795320894516750936475740308157822053287946933708118317593114902565624715728403668508535077733249960033014851300047487561868678698985894391847899295837808627092828213039605070157646899764060630703033732342734064582526165787020295924451271577085586462262416477323102640661215425062492251267894159595273127186297617218637973691233025916032021467920597993449290935743807482675319673423774813808307504859374458931477564446050691346256397125261691518223187147613090134875962034022357755208011591205342241184059197722233319553626192148017331994374939164004314386180983020174310305772634743076819219998149150887784859889242751176223656298611724077605105521363697604854716706735515464817027238359988133663116427823359517014661257917301688265078420871460379409842633517578977115168265755937515050909328539878069111530460692190641330904014916145079685970187948017478809893797638120821678431525099149989222002833418309537692821306062435850368276870598518104323455547249619557419913795113638249584585609540807092501816120239682023130830609901370059981216866978307522928087929103570123469950628725162371972816662021478396787385019282885272210627844350112014334698374607196685309604634094979208919388268716512249288431805795106148201003787751587595125035918239202321877137936774246875766276127902302512826466842221222866569408890549696714758941134409948575447758348716900230485153534658229245895506924438084388431643180323707877054567670639581925411535437460787990642206161404471661109975114630841606320960085917347541733010664040507756523165127623336298529005216824703129732170930698716716286223724810656929601069211049449005074826445210075832358321586745221914807915690682658538003048400370472388077618916795775821364117656762680069265855553073566708127351514263998707546511792236518957791847968677994821186009837713933404670560996724831095161692793585000224620139965598476635899960695375699173702618323191302533719583218041980392458161732)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3837508939079098926,20040258774735867804634979870614063,84567368241,739398533577806795266815103528714745296241274456515192,1388516236492451751544264062714155583283864,30830530399284500837764638853997210,6253321205266404348897322686223415820287569148087154647835,696982703330828670541331331641151360607007,372733066223646275900437698827578277309891882559599500385536644035094055363381,3369033409338680118,4630230433353573175,28383310932963097595789454975145755993847603666440307643462182114930926499,1344880994967941570160506253312742711305146,25475914766627096899847914417202107,372734060115602918468194298494864623463568682259891127829168906726394074899426,315253630784980037552942987850135764797962047999428595485367010331022816517146053235816539963672908974900781865706480,26046995467508180310513800518151683815437980201066724705742986582414268868905484887039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1245931278885766905357248617634954435845492760164188977643404720496633518168821338065868543894905963106430484005671246479256983949025219691822661980243302326674999629278737816822423129250383074047797389556538929120606000578238699419686524247776754938296411160341945221819348178086592681533471780851207314002281044199209498157281164840323597930783740322619691617096755426566936097839051715750589560574314510147660161095377907672930836787267429496465999463582835058349694806316631666960459401526042911985129431650890200868952610873197953230224664763234525277684810038078029396110719137344293157226117393654642030243365512862346509614912745383074640601206631899174392930996827910074603522250352595479315022467549642584215154764010707269205940887334855043720642164228472301386890296474245667809868186499861876997320194973606398115540418384178048504856519197897313216938905818480474380035671376297008437132502752869889669134516909655700309441012199705704151640109857336088013066106958151792596693684721217597063264832621934491924336171308190528746174434406830544928044673776611194696600752014922839578744602581426106491121873527550109260042445259868640151598177872057655695263985001303845428668103878241405533401085573692510470451571985681916662662968796536619190288129369630878373365735554886726853104990413569491710074676398013440541089853724757190718454168713825762759432082511536666584433654348747147847534058584818452376017908261339393690186083493379694075600655183240769566224130213703585186630825059012874267793276221296129471654943312538877755352318595593269861199366539334668566498586769870178128819842993372456202657948416616597642525353888088908903379902566377578506958660397314349128865784224146828142927996081758695148252135389733749494446361975834017872280667702163081728191496526429436623923782138305012832974265945174858034817159211471655458538586301262011339496080162999225779779198861455295404597471331661651367957742149625393319395982943577099947851265328079172341031920859425527111091794060098294483174876888364686437068941806003418305609536925160334240233076417541938798872002060754346165862596914114071304085230276573350861388434172543815558883308071225618537529003144800115832697075890966648543408242141285606540119163056683455011995253813621707779155731471199236216606985767901926276757613191350478881170554106818671865685735180304842473591992051120529216541469553432893590379416542838464688547064795183925854533028360024558727257629336999700067591499124684646295854247952148296532125610389128724088791300909461695511893880253322879405048770534102766224028162319047957825034112391003923164561978317410692952776143779420134417322349567396387607693565983986992019230694445399233148513178614922025933165356009130271465545543485044)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3477198975970780207,30993433484724132335349618262877237,2446464531097345688535568327738,85080409585238428742427960376222753853,3070237594866759871129879520416,60064508428173338617037,38223563444901229503694,15968030544851175838658721770475794797763437778,739398533577806795266815450154351123113529578057770359,17039114253883381155560270328447401755478566269,2505892906980899739239473620350,739398534603684641841033646766256686782900540250400133,25151406184192814905302504451319175,3329954964919444945297434469934498973666701460826608120027718666298879]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 237264912458667144625035551697433033267017992551815193767996397313277733307229618295037012029795639296333392254308417901657797978807921714359984607609796161179679523073154798697847127389954245509771278562012071416108095585146927920757426575915879835802560911451936838867130908004665997673077697228494541025385444729406232740805994275111489062373834220651930297087322116470382593849160251432292768310409231879350937001400550665412892015027351933553232737196678945768760850705095775334769391291708648685670267466754439246468823272037338970991851400201989056592961703384168210497655247865886287580958767832172409371886400791914773844022187964086510106200847053513522562436981138502766411521231470938955796660221173217789461624127135645223800583065566226736386943259240759246452471779877711701714373932645731242542574463046464054961528750380346397493240544824587528738071475208168740297176074129730173021370255201985515610841567751893424594276531618152455835301281536381304253500069404253306450923179860059354712660305026657100931427335674770373365868291116966397279693280742999624824967929931743910640316888784134923297918371490797761301465752566765585252472081287245282808136670720313587333968853947290728965720485846662878275177622321126232091974619219894967130356443512027481518118515995605883417026512490012111045697048564563931148737388644489251461976971876098481751768789861784501013207369303653921668624570301200050906638776716141716554929666884731103904935308080613993370674116705443611821095154569988070604903431080954817844730332988344677564601851879231977307276350512626186712899625597610560133278957584861436066001960234229573395042028210463229338264808326738715949237437674338467271156883420176635277566086643189784155118093102866708022227343973557816893216893737813253336413546658349720630678319172726206247176500907101051160941173983206772391203975911239864494528101275849486045185257065684241003281357865975579738305559179725654497180260165622351274205895529173336121467592467250896243273524295271380629233098427631451275160552446675042821615157627050535984922684487498871570881551479230153873879420123495971015109923966233958619198607740198757119133510453250004769151121481743668061553959227493763298221012331143730526335344072204040007244997979222417542694434745778385700503874752894680055074844850838685422505789653878304817086827707260332153788391867495388517033177379249459606534033697353536035220941825832721413518911908184819144163348651084035589730229763568151693722530845743613518847185080456639709818930695123844913715519658308836481662341251275281134655598435763989933763231516842148114418277695449751590932758244174477435859423379725960894897215641346184562947624284962960441946588005294589730475920747794685)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20041308556360812868133967560156696,2505889280203440895351949502105,3070233965875691740596769236635,90258610055884618562843640567469485196726370182920,36601673306234560227082,19311131982071885530319834742990605,93547479530516701859788999249923973735639375423248,4558067285122492193,51227207313542384426166865448860671470527923486394839032801062,137392573279162758239227948180654843438708637312824,137392573279162754101477738540174685459206352152395,1344880330191684417801121313325089421240147,18554916987880809282425836801972385876824106846,3733781919733707576651456391007,696982703330828670541331331641142769624929,49620195631672469641820204942242539968681222689357612759000940,18555559510109817453162122857941545811464333177,2436553755751270367225032517499,163513867845643280026654401710754998168,628631757853023686996711958532093205596105918131858949261522511852,85859938137275553312562599011598925450450969853219335990807289787282647394559669755203722705617201151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16281601523639953902340161042132814796149784079297938285705381206642936973951092126615876939416567716259416430099710231581905344972331591552162209739598642500834680513479197124320294501237200162411759734422939421381731167522587717696007083893024402771217091719972445030680017251111042128711980221007846378820493611249522962514606874144507487554244420976984736351717741008848680484325106114749772923989386575898036351308831069870926331955788009345803809934911684630594883708568562625830156735698881901560509500864336551180202572563754035234027045478739268116128625290148948877756920562415419725556810076102063211732597120736427576612211886622157178553390643011900335487495955712133288792942382485754728377393705917686010942652681626206256857359296772373995926648515106175484143716242111543362966800988721164477436355422096256958616291447317954229894533191564797156010292815235289453280600111450678985819015084503834918677822492903594109286519630753416289848698871710306415330333156479015431462731769375436227372442038070722826950711076107285300973918077846668924554191656033784055881584635573851459894678253566894505586330219421318227242301220036475769963678469743987724702529209447900276104022832609641536364526873014667969506209737297036149778434362296045060097447572792086972517849528649900092320802421803837033476453626402722587964028109949306335640364798206070345914645448343639867686523816894042668284943732376105393660693320402101360609993927851704288527887163382358875646212458126914990258560259525872906377257781624049301644991292589730888811386639015622263414351756130171938068131158402816632008228823443709166850147703034546709757753129527335545921203142884954671401763676485028830001424244844967131188310688973086804583458285016901576588095249132010661289124860905349424939466426742738219222719293702937736445845598275070149975694781253578609756836953876745344274335116331383738503372907191543709454433610093417045088857944955303713521842061865743141702308071521829457266295310253173380583047687852575581311426034000631000329956671316316962453489934376015323270157671258349680045508684212275109250692872936369571219753141828923164347392250921080669859842356645233536866809150418043714918630775738383805079673747267122812575451261781344981619175355406466644207700593741963755877649106664939393123800023238921793961123566090177264075250402055720255690243479540631581242924194521878465140789543189155399385318692210974797179469408312976106595515658737706959231576461098669057808597719432495475478123020422078418267440465319615898467059290413720576134935813031273874119406115360524422988036955839298141382401255374549624609189838104863025466903887072896629069760319893852634306842656289609227778170882164328210051597178260977974198475276441410370771137028036191385369081028349)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [226092004878982929274611748,696982703330828670541331277584759812532263,3369033409338681394,168831915732862107413519435670656067636,268409573888073368427505718,229719520261562581226334265,1383071053683586575675502640647921906952254,11330118071775941227933719255681405331889825857,57850538824968112941194,30506011840789780536587258002909353,454574852247070194982987949,268409573888082166668011694,4035695889584269487,1911609140029440985001831639216,253892933046530587658666920029402671281,41634785253376148231048228237266018352610061450614277465094320435856550102,137757814835016980372136194797914899116792204503280,939964052963605136430976316860694142766222832213174518,30992789678531565876414271964293368,1372180688714140568184555177949721728788777,754365042254696018383667387512194136657517742276585812,927959281324822378919467654477123963538630870933514587,10973224405721326509803093583754330665767053666,2846554257364855139,760351352782753878340561071966731363163117743478778231,304684728561435145441519992,1372185341336703790170422766253609283889531,305886274782535427839076832,302259497341767512012466657,104432249314,164844069486232948137899918196735093222,13471011355672093955103893530781914388577626601,36601799413621734386155,115708045804,25151356629110853625134670737811949,2232416505401050035355406680532455640771058,730409567400455011498802553963111849765503578302982643,297423793991242605182691829,297422907880871151198382586,305886274800611399536585211,305886717558497965584787964,30830530401702795198851664353602047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 14984698025143597706773801999100436494357000280978106008819844875261080385689452778047646083000621475801030972019621412383930013428635779786695893899479500831943656008017894548131430708530339718174656095855522031756294609037354042015216381253626627174454723427065716390179920461640386612130075807002142634266517852063170218605683804313922741583618537883528122455856528204204959031959014524029102694840566231120546930895174322234672615364878989518504257481616176440949224112663870016974480935176419372130004874237417771102885543294112157759418114637098145123630414787967762695451452679483366959387027928728735065472865117273349905139709613089036429375216991579298177646692499241338338585422440414319525951240854067200669943896229829911529557649466809516287410047445352421020050456758817997509623505309671098392293180777396131313432782974394943085345167493215798437606526888887573179614920287028126674942650020455918298773936072005879568365690604834993562979962902783452302835368374377548933092434184610636131816669622153613569484189104920914051177412568840821862627547847059183606307161472768485139889413612139109195724068353345149973301695774793863558868073312753769013333200276168936491278465825732808427141043069250758602748644501198905429958154748365346852837985137133078109342087736732708862996140217574704884036114619638151908051581088249931520954562002865944690192533572287103144819792807579841537868155429224081963961961953530349362192038577373316713947893581490860645273184543011011373099522096722170719780741966216994024633046385612166868903213200379697439497083226016640231619289701326975410759455641762058074847402215561866424947784672183029872821465984164207544861844117513694134008253839626052951541663779263486961392960749495078071570722695783241777467852748528112404772882803617443680131997601557148594951169740466583075399545232353789685608477987823048197158803744214240316484314536455797768170863168120807115407211812934073931784702030791949055772106480610009418526298102829488899006817532793375795011374256445291264512850991892572965663466857050784478034576634841886797876784103674784576802331178538132518611833640184189886568808632662034285175595561908160999226492879988085450528539730716695432934642259405073069375452818065702585999878944086647230315464028897625903177805277691672147699595974057279142032101542735666096559201935606225399101400846326158564029130077038670678698222342429457592145890083026877653814855537757242821970082064339923320797151273740148592228457314892425799178331265620561782286357524902194139277486439251288356206852844633247610487198820693388544572545605707717750776870094418254996429529176770408575649961213928294367214733098756598283723257175783178115723133281419724382104346509308659668082536429390809015637042261156920680765172362227086969007150099438765802847064648754168742700241596055599785957457330953004449736349718574658100501)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [138851264668665101208209990627986331091453886245377,2436545287220325404174139763202,848832104049158,2505888062421490547547294378520,2228525421439308221874967554586,1881896164924643589893055719964,757358562983239246268292907699992904138758038724946617,866424290093754,27278991034771880818596818272066292209630815668283738581160969395757787923,5983515176142921789641567808914623824339313602055596026656,10304672454430535894237585413516066,2436545287220325404173333539619,63079919992796474721823203810170675734704615344048158765656888,2232337407897719323949993558984027379051419,111949294574,49419328376140095054354628559400353009116655665227899790568433,3109852876785516261938224770035,49419328376140093894704975907299664651381491076612576575892479]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 682643428086289165983385092368885199050255716442400258981287800446775462913094743119871675700771585181355948938073963806099278396678125912436509200367349007068803712539861198560689704345155308963275143467678032444042068572953995132389183858980124791732606272794927243092051596000653876571868008062693465562306629580749045020582414079703465099678462735367186678518232390795499600846629981328723730760767264248878279850770148233280441277970375766832964724713390177276383052096910318283328447749996051936904287532876714163619891094217874150651234802668266275122238474486666613149146688130355225602517144411719386271781918598360196060754571308278502541269485339920087815952516635553548393205908715297270209538758404663911224783333392572247137101898930142727906430287997815376055641767838877480113009476090561783056417249015593466477496735924054330519277363132250817142180790927037755962667398776454879655347713114323923135081859591798573532327070593352348556833274109220236403960456833727076370275471315086278071738448316257194033396967187776300697173330785864044930508150916292547254234553601477200223757830880308606472231923356460497375450776793990929581740884977921119421985661931501169649432210443480980360451213497846215362585503877507406618872205594057857399101451017984380024215246119484184671329120988973919253325807891037004533362316273725152628046020669979330033796463949966639328235501979948986211770042927289206155841107641459853282919388358279879777199760408402623293679666366243847075416614000576766706932812668344368141107192139576735577120168060428597756564295887239773972035947168673887882409255139593179813583527877636900872058792163425749849263142725355811484288076150131616400462903060591311198496524941534441642317412210317637301387934734904008637160481471965612281785621144260922975505794735342458590188224720197893210748867046675499504428032159200398164510339119708038982985299401301676498737221242266620690656282726001570551719830626623323541338007516549572176473320014897177152315299355464887516804025748365488673444809360029294326307575361396130230089359951824328987511595249998699139882142863058336728523104254101103268534842424700592156959608656984729825980805235955782351711260771630184018524808278175320026440723180691784872187890379780570214147720845333431975300350710769391947802272375975010859356272618015922796689739380919765825985272369309168906907253059895231679688517083346654740719838032373167455439671178411737274179109893599131066119383525036641425612692438860153803035770562928461469500658903463679424255658649958956528503990708141313671536082542870285748822378749748266977185909174433767805904427038680631426916948200745937227546038708333270249346085313905666324278455603372587544604161749401561574925820200620265669448277785937272618293383707376493493542659119128573)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4558137662456605823,3763642387625762865457791905025,730409567400259007524605445424148415930937728654257448,49419328376140093894704975907299694421180537082719741663915407,2505862680588332021390114827665,27278991034771880352595439862239914858092519173597683326566319826450394536,122853653859241742553194074686777886672166157898431498751290974875660301404112727971868159]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 181258739242489760373629806370220446006820742784900420347629608651495160278467106072189397192423623687431445326605063793402164633575292456447893735614674921993524138852695230021408195506833310478291980971363562287239779359739004713452603085752695281314342467658442549287034178284690433702392763422251410027899087823457484982230910466524843385696215261615134446631421188665942346283124928252111721779536463467536118950284944360258395771457009570650355804731824709351896915943609085735299212730193828525045225590453590686274510898133531242717101584438353799631386259517656918848890942753141963659319861465907710809368189876383346315080079709177446748672608338431140441407661601237298426265118270335514662545043165467081548567743372472974153918534745565544223802893138614303402650202027830980426955600208207664397306925156699547441852700574976537269455304561892230787786606683548582156128919883004778688164620385546820296333285470201401124792994984204933986237388816145620618434747249049890405830774378587763707569057896531947814824132099622033672805238907701764764684194986690816494198727028927165385303769699753137029627336889641239847206283323735974622855357453691913977815747977258539115362861169917935118421656386976523788299611601969472318473731434016720772087955472509533857465821883338524260554343947253283028173828723212660171481383126262318254655224532665759524497043591882092664216675939532763573874745635193725441743610565090831150555195378129607394268465099935228960066756892620989935564128869768102936156615574433260212918772635774240130792474142290435784541028718121059383253781166404400416164140392998762945042782569043048758083128239913529769240418092184017908375418577146490901429125694785678136465345897135969037593007807001298453426871605957639303142786272860451245193630395798805155889241490174770322375709030088013809530812245938729619371939570116565986929354590609794341006014984753553377571254886813030164984891518109017407919850639246990190739985802567135055789131420109869635802791288893443319070552995525701042247820424372257338641636117808377295887467889384746016652433090661140501741089622080618283632626830060030882078623120774477544967052430315936491483618594153957599286242496968044092763743108164403349309791113024960216163896358372000656837205246377712909941278982419116332582703181859640711723353399496913716020963983230348398506953100537927140497579016561518081244459215378600048508108778930249159683953087495864229545793127742473773146096885874218591307277143099516439368474461727727873800224071919701033747326174603142433066691440580572995208217545061110642882985030424276190227649255198580650453755641555464095135378086837376732258140464669930970408391187536548661044779488468784705288131109283848093191327665304029753778122)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2505862676308218966950254980635,164844231587036525147344460966173290014,4053725705950604831,2535573237251032055952305597988,33208048929988852330026,3793203039553154298817187163691,696982703330798953934873850656067734220332,309517775130387494726544941,3441152579250171457,30830530399284500837764638585564738,166173459246060642724182800826098101875,1361292977981459601214739045700492402011768,13827670832345931437733634192648360555548192387,89161324145539429629468438162127492172470329159327,137392305621217718678003742506512669858378324651681,4268572015819476077871829364386,25475914766627096899854511486971555,4594091676042735274,419653282312539213219158961774347559029340080341505223872457092794,319173093982479522598760124,37635375470912281030334,163513786309909755584467315408288722627,11419370049242648361624268570009117486297689940,30507269711186178832010646824693592,374784861645812063100153693,4594091650541498207,101210304443,3350816675993726908,3855347388884234180,88860831685,1119225955967157794397414502343,89161324145566014351841483715084592549237806215112,113558532041,96378269643,24502240312974299003035039470792652,20771693327046291197664256910569423,275159607235239617200023450577058017235,20771693327046291377819240342892504,6204278354803342651738682093792028873425267235429779648480,137757770255273419071942044538824671702713182859243,1703168977982302792042713374780279580527714900753812282960441462495416987700966612558885072895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 155452923795629456863389662750960617438696110399147993114169677300446542349448247419789941959754460268819003234902148431941485411039256256277079819220264684689605981690641865617587931620576396791007511249614637663733074450684652893420340221512165293838171175226994846445580275080379410666005785310344126165674923018306082911579097976921324538868801665834039710740472241072786433216877869032059125354811875351835770766191010966007931858518178792997429873849418889140927405050531438394038506925395944859067379771293880218262675090938119840528686018910667589196535332457111394831825379835652811290313296255745808271665488796982532681814404132945992651873317782747311462502851698113697833057582379026417096629745940895361113722796977535893747330554873607904284852014895342950637889493051064060867180526593495260900403401414821246056016779922503371514514784379828262868817842128720359294214129956344138422286056570387139803513577296114868631100780520742914736978225511087688012441188437012546513094628612975525670171858660379098392285635120598630000401634936498036039729347328018335269450246117824908625229707029656952911448814487614423813092010467249413477790170848347131415883540314270108063273739553047006896025548105014799144077501359630357458987469736041732306766458670649262486652748516983035072058173852003308894288416894178804365208295081105852253483820197550579315548990196115493516464392496635364690651109148680980418587767812280172744266892309603940297089762008378649114485671393624819162127521861187795359813706488931586024102102271346778826789482817576694155532101852182325442737970998203384967029316804383522108763799528266055644134874481326391907945847194084513794888917131990665120961635135266788840948882631763684307561250074123604550797318520925183389309594296754083269179558703328057382215864739272493086604107532042106734366738911685333486309535450242220693102486610046680385864828623905663648314668559872545370756942794137782741515176023114580540514381667419579505298848013086301520026386142423209109146768126198060086551202715635026038051937389602491026911689120825192707866022089770326027812455934043901779771288635663118010354378174561857445399299391295355207673076626867282403988119925307297484672671083816809193779928233621340354961850789501009826286861018190886471981682505546689261947169020243268862666562137239256432256949539028400137605875537430767678357020027604813396444450691557137920200023477205943241830804817406936837350826446689760429407705102083743616445108150264370583648153384489704410798077290759853100924464529301418616116242261905695772242399690850870455472318388683793270477382536498443904924572093680481369167383076454515815612186650713624945205498103638889542873882181083643134648044893155954600616044555771735485073914311724102921864826959487946735038888836573641080093376558738551812786291398642635529440815543855280896338084496572287556834799253709972564403609007920126717002783229)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [102284242952,5709671416650001301268791019521783254786420746,29938104376723827339110959797416138,1125519594436804799038886264039046180509795159363039448,4594091650541367514,25152713539559085437913798896759035,3763646032554925964267913392385,170161873994442465294372205366151098686,2535607095586705459660723204527,4053664119340806590,108189168069,25477232093217512236695176133128651,3350953017046643155,114097172948,10883950701359793655933716718945790423506760151,18287661981031208285202238852541077901396062690,3783414369257986177419018449379,3783433726238289540885537305060,4558067285122494949,3783299521305122776650426036711,82361607248470512473281946903023169775109453191292290021634545,2535602259293131190792034726386,19959772941322316965993508047925750,466224338874871,3783299521305122741461758980601,2232380612999978306034306832543046306312703]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 123438091535766336932686542451303086461281136144162359918227386305203466992694255947081371614741664339106779516803651173074647686910950348814786581696639959464883259109375105853753572451591142800755988542617127072514066590681881289520337613077168569568251054713936857032660387705584286291093646259054761707750664958095027024328964614146421335296714490170307537919098252765477268850936216660334010725184119747030098408336926632385600339719846469263175879689649987064803576487943952920984119476594227356946826845962035983729952584680007411244945737161073234079770473238674593861169385594493833939675564868492281612921150473844838665375138494364324299859915952382819784857737358927192347892139248356163163295366407374641754563582812468600717480942254986336547375136807273438681892653429385299641241930011102538909463255949297442983441469261137643226307230492918022695295997845130437716360999490684559636465938185045255466020185319291383525448805263786767320571471119272096516825479128796972980811559295385073640403087958969752363457818369947206974993939322475977308061831322240258612741181130485377078512936572656688847959044796700993738090430170909281737195844049865255275799836717320961240069771511095614037213424060253027385370244589088721100448063785814777175752917292435965464103946879819415673549715812943544558757733813559130013245094284736973587187864184081283179145224951274855281155772923539943042042530652568930378833372583217753942513222120531002599053983439036296761059332664050345991214055432014386262332373872473069497384217968276473223242656627356225851483185541573523525898458082199969684306482075369955998090785277321971770833314280505030367466715630251312138024667294623701115491448591293945668553547518121379088189901469640619985677105319680506010342963909869777445075252870061921924839487312836284992307393283667680910768826310653677316214310439695175651075056203751309325715977220611816594468128873271529662810272333358331912019987741518210387864618458512016911131179615761958572530818505950224872775794184226080875691290135250077653040741685867032515905015648040011042477793865683330429162946652950151134057319460695790917543402722701737794094158363422219371733399795939421597585614311373894645858071991171140543573515769915485228380902213836906226121538946574604779337560140035818252696781462586705973118427045975395731207602837030759262914963387035733479702768417832965217735700218121331841296950237951702683314373431793185008141805307870171876054206687090191905948942467446760180027189423716228348495446858411808400358009433623438638970739616175944889786533805193921447024920949895506491164224531119706111973935702661433476987838009768245602356410498464581964522850640910335921110786728676307888748770739865324397979279127725865149765271152677119574440349889633172233110666735125324354700692548205589885530926373713177601383037220295441546037203926781932)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [18287661981695822283105577121369513093571719682,128285998612079783929757094664918708754,4486009690011677210,93547390322095377875413991626399249519563202638372,33588789527185871495945218524885543,222564868859684714889198373214251775047115491265285440761380753038532871598635,297430878405752606573146668,2436525944407211570102243275310,1119215073272697198016157266480,20771653708129330714904572409164341,36749823792141086241344,30993433484724132335358417040028230,4486097662754632263,30993433484731068329155527873442382,3477198975971045967,128285998612079783930423636205862564447,229723062540942268855726770,1881891329073827319744087929524,6228798283457196873474412733425486251139666668292271911689,33914447000181500003836463190291212,2535573237251068093545417585449,2535573237251068093537361277740,20771604165132049991791881273357121,2505820363165887938671947789131,3060328028448395935792596398926,631635859755516942799583328910709858906959,49017324145860156248668817289694307761390481434019239237137246,28272869511442521266869642132387418660461507292564795887374182367192036302,2535534551182082510254181495760,9367379084530902144898506117572581316456088786032421450714,29856974723800339285940660092449756,139584825397561117332766095938199712906860937819106,9024255683240382517058891347349312962761341824216674841583,167502525477800362327216208234809537521,92816327200402456211434846238802585491787050562556,34388640467141500875775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13657915715618299294510389502153955207830032430434680411119910079096054317879034434735673628801865831194012988387323432997056193577244788888895018123821445758624618824624166332328969651572996262322813418331576138980906044043359641056582257554430042483863840714934413002464010133292298121611455054287889301926890656625165267363795703030058905187473465445046645501773345577119897216240281402109759253411402559031186356271371605190837717093910938322707733261353538292391830835421220322032811929210061535064796527715804908078625158439023202627629354480723478605174441372233084221773533574164355993211383847407391765888886511306165021987588389573865384289954808866665163551552460163871740833909522520911128338761417618923554369491227041072393611885074605114700368905327677669177232516546506200280381609733437359447721661969127459897875243965603397941776298107841769006022211424712730994190495598562715850418353236939286742386940281130895231385875312162011381041221252420278306926418967445337596238180670476114026251163679400360826138195034991614838228775509307746212222934736440435207044681937721520521587359917310541475849738457893719143339031377700503005285387025534100514571803783423672728885666957112780028533241067626542955852312743308112703074541752746584584724261957658362247307075676003068450802615971746671877143914718963533157834987725352384020579875957208534425204552115428890639217468488095765140047151738907464949076970195619702891836436070721460562507769841157443450288358469334812387116046862687151952543916043849499780866008910465128785808602364727253179930939636985890286774461683880659318032713942272934114640271795670606315393565535192559169897344236086823116991965833250985464689246615907644996496279056798243168617034011471009278344750011420688346182091035424758386151493285665071934128162343333721536423250801621059062474438471768891840305764224824803333594080944323571508970761750540839104437661079266857178281584281428143534931581578390994789145023232870562144959170272294806397346844781407151016498952317484933815435277855110372295036046844681381148413446418136752760458567095609965492595712386710832200604474930476861774327209211535951912194948695100952620401142567674943223931130729235691985421775427013636042690354454123030237792475050393610617857957231875499072943832712872844598615343285679275897907945644528156195422394843923394819125234896763693890555654636764448923187983629966988385254538160488122134399669390659349339960931199762464352375620940614658849870702450178210233669742552722451314873194822450713077017301917615093539324553615518162689591193626299696956448015213059296815491803670649526903787482720988868043578060572848488654601800832066270012491467780611811876666929325871195389083274015715942098968381979562413083698209987757550480251577891865272145586727643899567796986783581647515362810463350973462361789898675967793157601078852236)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2535602259293131100622416819202,2846554266492974083,6228798283457196873474412814555124665746348364081277056345,84413118002228051727808036518541374815,7700023937530673641481283487258901337836320107293647451493,418007576887983429814453869232108206041802229754512419648627947007]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 470541000316070492282725015080201314897739347269498653459714341424659355496489891997098888362708916283968422637792634263112887773062751918633373249175723842890451232239971460280472644131731295809397042697021680517863531197139557484869261570883236990408010526641244774181516353582654578008991504743250327695740611014098857494671874816494046931498111735112145696145564689015825510365847816028625338527191212127448590699109681432021753789815954383201631153933454258103374491889686143095290961151357888831904816965405330857078932751753794893484249080699182250531373690001716613812184471520497357197927344713166945558049684215119398537227873937894387200630776010191274293785207574281455515596490771573476136011109630950169804331672947471070057004730406338831933737382585895750559161311591702079289200217202279284704341875589528042671758807415080315083566882435505625348503234423558606375097445254161592841126500057310395228286039673220885061961690858555563063661454092052171994265376185558471261435506658400077591538536585437674525582418058330877023036434177502339798960923757393527867171556148045695829938528869584011233361635477683710279273052379053148488824687661290017409051162329340621689319112830154832613247054362918431786337776615374667428523829687959777242391477067685002691321996052727460725248671403638847612862619568344382802316483394748255691177284405184991041679159251404742766118661582034044725223057894449958792625431070414059491606323468743788003883456314938440900769322995126528113396531141405281821680392495843345980953494408774888206894675484856550001854995276074895639110565657967821460079136565157266969779058678600911310306359386621253952087184024146384292092445323127189472160976722300503815210390215246730920785677029326901666914242381151317010282156235294770890194273538785172472185888656952892390325480626823594133639097061411818584803243606140850336788936610843980998815414591737364973376914317175145701336707410208934964332138078372584454796085326991482280310457622178602925401696624347303036748647216420273005699061509028706174314961188369329917673691713653895048934528663269432827931082161432278395470910587230566160861103294882189435784824411963475658626154446882887501225014133699808354207023578915327593079422180668861966138882919639805226554913429965638944690575840216826798847817457662956525301279577371576412140052140681805235968812592894657292575819416194578332386374547270659575336438350032556817948493281303375269296898970432102783088921726523941143102466992458495691705328736736514626899265640237201397896960892433666579607735275604117335762335723958145555674687893213575286089014269125376790881482180931140942935517091012648425359729059018941666132324723473568659173449185193977124229618657897859954383053)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [128285999206293421967499262680810206786,114094946009,297430878405763610013022176,921985396014036066592049157471427003081497150840289261,30830530399284500783604893213964271,8600633083084024581014113005090801,2505892907718823536585947920370,393664624539635,28042365964654776924149,3387266301803076757033658824694,4288366958481865786329352321016,92816327265757275722103808965038919559764186642425,9168669325553289412126479876536318,4558067285122496511]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2766116803231570338101858182528936320012156376584505431140827858035798777102801818959666079794038298008449408597353060271846760661077546338808306685745382070779341010981096773569004055895977861714504701183090944910102885960129874082706934264573872363724226750638681810838232313045052930595683427676329844835759116405617681639059351141866618076498563625014286731411787147216028100827503046334394928940655869082131856368345149573280195121645605443948717480268041302732262589378385047527759790865639863934988123208536835969325324354267743513248190837422068937563203118474951937173754603060039264676112199997365720714877025404542796254676922627841122595128273491923537729902666972300230931603605717598532483828323860639814898638154639576557838164404283444485946973075446245707957449011781603430310945114439838442253247983322978277241306595537250576664520821981127044926740017207334080160977841826364099021821511569693508464775842978813354909825545598787889193828268861294696773559249213816074288784913124589122513510457886540088505514715392182117188666362540016383800067195588301925162965563065381567042705315435837769348458835723304153017280469611739103932260396432836742550491819084080031854536836487230056716301666068609916398096818495636355030712731691769455595630006047663044903115870450704876891917224571632785655012426408848719711152097001891816896140394927797795024587678029246589012588063505584333792062761151531450871363836949319986881245694730554773869979038302566853703373573663001432890889581119819568284720409119504844312635950079643211921630393637235795683431677462941631119362980689149080460755887451759202108962246740667337692001357416826112790901769091397892236462949455322554116527315491975060034501700875027768594542339848209652660168379767841190614386696135717912181951077310535244508683057833344111383871207136312949342548249990943880453870266186925425206585322216925928726254989703823688978529730037691387802102428683479463525074875093970140479723851617642391809451329203385107183043954672702551841304442201501546928714874634632374446423234460455842107521286380392364643355162145960811650309116778226502712043331666058648547702691715225188150912137815846848452803897704523044197083350320060051530601112969272117563680984254851424602225704092333933489388494766190689943043729190515030752384781703945421468980193231932697075278097009038555773961087759843212316252577167756417785686885340031195792162534260014275071776943183657964835779317432395334781068755995023567171903482999791102352458805096176348822004168605751252069808932689221953825923393201671269304556463788676682221037061233101819288866601185726686305437823087445157564327034866342927920636518055943323671278395570302463443248402291728374682595867071829344028773716141615078702149994876840974583364733486)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [138255939232545334245889767746384050186,9898935108905744071087423971833871,112484333645,631635856185367139739608831080037912557648,170161874024157863711621393336489621587,28272950394577348311286552221691917866889034850025097121088143697424300198,50624531957232498571717838048346392166633574533507477446473916,20771653682738346421855246325659961,102284048880,115170392561,736405378224553106090090568076070486384092582092093946,75109738728690418756195016480969275899,108808341820198209905572349,24421229467237210037809254420101631]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 481801517688917686177136877869064081570868227900709345121014543995313235370727914784391914220071812930581723572541219095184223849238839213099097215582078475515680086787846352806852089489697442136838215321760272941389330451693345634909519123508972423628047267288335793211991900823239688620282029313069708769004066477601573149444626338043465704157140286082018585594256238354372877011473684770998703222164919630584684844451046250243591282784635190847866932606560277512864648736817759941872370946185681745783466469198398299301147001708262917735965197010876342816926374731757306972458111769900707955351517529466207901773739526904561029137955338513933577715655822727113314224941049795241341582721498811651003662132564964630791595661853665578705664113731279317259593883013930381199701537159812118411452996768732189048562933993219168876836090108993316600777585751765491989180726519014816883471197984324122466766953503749915676422688560567042396170505191892023954684439090055595048084411661433191562181428556765391473717684194682461297147706316612039850479683919220243696974019000567174173714165587493410830744711837239259117884161591624750896634173916280390437758564693754281476543632464849637050330211241265925145376409853538271527230716497986530617515273696339210102339103309774742821719421709215082933519565735391869728658837873183263036830187998410843664203874358912265859883867984778149356484340954077837057592908350733466838550018834966162425503204423450180116011486906533958643899918348081677235006897132340372160033592247318413051616613458360814794994798718129364884524889427761874784015266571966578479112507916897306125036121077045712521748362625606391044420180802782083765455166006335690920018485381675095294034398601250405457263200429272476206297989821400399616756503363938932360640902448865110953742799110396222350170342195607388527402895664292282413806735567511517903110437758182786331701512531059699112976266161979693262685953474245264704483013434277643525535285436345596616405946574878983138992479060832541231127491773638041860458966019721890757938152913502805035758012714514529459467156696868177499049166188450460006280493691663902291352395582228773942282500976281630530621675711602914013266762091821096058671204822874185854671496741810556272060137282353017513441601830428493264036794991960122813313370131078751413484883346716524728619113262330299222263469994853822076167248838947843082345666974538666887114800822812527771073169065224404048923692836597547630305006424579752378696665412527015338710150024909816578028649190604023638187400497467193636398963328516354820130175331270759438825962273916891188372418994561313670529210514259529143719356209222530998767205167392367922019039253010893297715005692590689400707927956071111633272220414093583920174947322954541627251447370717249377)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [308310620360366529175763461,459410703171527897864092167,1388518230740618571661052367214966217619984,3050406367162404153156858984978,4594197249559837203,89893234646551892183869372327310768612424471689773,71786506460144258936858119873542568513,3134635095102962375,20771653708129330138457019615296228,3477194577923685093,24502270023535241852161637049776922,113023105824,51227133720831713977711087294594743758240998084337828891605832,3437802980115807930264636868293474853993497524854005775861256243002367]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 84719359917965899059385400641961264971715906405481146674708573041503325053354596368895464604596435939658770838720149021291525254220946169127231629407707534765215150109189505087285407780542517835012959195677162166857703619344403024229019116408516688953199049532547113451078691996861453411292662289599354503281318743858381414530001075362788151667771331703910438489023895239025349621036921041436800778004517761851092969184139742622733982847652692372603751697800480988739645216993162611179378663594798715735663267346282071222059149352046413487902236882336915929008002332611594238723361173879846172995567541921763483627101773898324254113681266084401970475552090952804026927426073612815348341159951010345109420174846687454900578928529535009931518709852331001588387193508372562153041229100631628694946902012757366726461349407294213184583312017573734756188162481343274627168412196673437391414279972731606228693481115126586216055235228054323946266052563374598562750616371465060474310802306087589804153188059357536261633919465157167628883056092927021942559635094686331307161772680999956140295399535050126833176253028080091449309365879926501835991931777365263103077063919501472949068327727196213011696060756258282042975092825771904129805030642082019467772091189376785028926367885656228802681305141568421211198507418324749435832284746328390781161651611517920805307060299104124206217105662393340864120423802082924316439825674999213904157671086066100794513370343737095873595446125506966001652925361691305490875498099119481553918520118587364027439057301885761963735064004032742525224624513349790236851515499465558481991128324298895921489290721637766694164190003888648334834477998301405085074002277290802118336380400361400797601890106407783211580327685764788475342738412589634534458519677354485478422119152725199700983259492560820412655264586870387295816087995202542042781903361961535719344279800167620715294008673002153585159177440631873645520352014434365943778750137000498951535833682148402443114986425839147150853742365888979573583889810044643301147870827497588329686236596070677655192115049976338465491497651176248498863226051976350556382749560446578850162592172458410712888158855806198404187686438916984646461941243318045466660320584487703373258137552070179542948520441997934618395239407511141325958568984003968168731810957666253997681475959330696123933927465178258937248750330172089434545885108431883739965006747594071018184168895183847147415491332687169918996075636644229785992354868615728349251752584497334098089401965882919307018178111922891196129266532857358560292850573625037706571361650598482486096972916790519686545261928528898080535612169366336537757455360589886881363168240315389572064509509195994814750244850350867143760071615664955914615293670630252020241508633081660554537587761168425412608472)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [102285622332,2535573237251068091348810644542,2535602259293131190784246823999,3387117599499919468162947464256,4594091680337706049,664302963572076130396118206641637491358786,2436495720376259463441191386179,111947725892,1328607263349584186514164804817751527799892,2535602259293131225981238656085,1388480343035991466508737271181790590450782,26947356717651809204127328179374159026362446104603022311410837917566647395,110338686052,170161711646019445847478137870106508392,3279003203606330474,308312391536045576582020206,93547390327539896314125813884443561730573563870433,307100218765186205999906064,241813648722548676975410449,29518267666326742809874,26947356717651808713728755102602038268193530264733657915821606333408230701,170161387176995479577843656787973815800,49016956322978162807513620131076531855988030297000540755607035,3477132980844903932,2525695109101813856376252481022,1393966072005901219525602544346088603532799]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 920122833258914344889636608842901460401864811007419806511341765797651563812523493258802291789211847899907947587842051189083142266898381607220662501426638292984449833252581864613286434217384722714894734068823020937904911356227677656991937550208475970548242453842703831115759528173375230879049851457265534889621342718543588767699440563502237548132525998716588839608650782409295037124067662888758806319733334963221581633156553933561902054975375457299218897531780523973945996150252615615569269948359477826786473096667065689200364400707528732255583547966453472382253709456656301852669468802228279816583167820928900133551879285494925024895903015518610464173284775628148675784948483430675829448332700720633628304421047832236574757259041842868148148276425016945501330576087634509210935930906547983265290587675895117267489387873060734883209776100972173800223852478836414815861892064309530727603977308480185374148965809107577691102248069154208497491933860738533335720979623091329535204503204159191111931194292718861399613426115836771366270636448140034422644185193169079291433875994686983021231076398247213021495227535793949037736614527947420364742430176691739728482253814150774609696588021074667591470822178749408195197901199369860098179334813382038601656796217467372278753620535916455563017111380924591572893437812475018975367584517558580650607926412896595248043587187586768723246087247278689824522647156767836649258456456344095504110072398256552543026082640155560779912488135348915193134739550306852604257166178367548461953645966717684414491674173227996289383206689647958045099160016283754780089684097445779003514782519433618234618418206526670691881801275180660797268646433527781865723219323909552909526804263016934307463363474158839987508901024609505030388380233337178841879474968822941392732327856748961182373352805370903995382276707474327100425115862332504168708141571036467576658814752414940328020581364709094536867416049633836835273054596826531825810261637486891178489723298811132617044075653843203088699852669001570796381442945060023212803522113498328162154919308100543485823363924336033669168569037792151129567679094882259389117530536665897711118296622433309517433835364558543615556455450550843911636957626569691817716267734904932152691323888320793119935142516713544919356508935456451476902301161854993166297410329212620061310076433233729321149955956291950732393777035556969009357802646236849265257566471061545994144194225271209838681046910703970249351935177816308115001139630069275785837726488123835512805161759660845185779691458776983468545599825154220604838080185711538687113829332826386142465367202319433942139242601890984956888399316483625863753035385813755774280852753289853963524388663249447558182804760017255431596124854710399318215447184772046309676535760366922021132729361631293763987545957416976434291736135498173984071653)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [11419293827322010605523841900147991065182092803,30020214460022180287273054785584645,170161873954822339850827792395515411978,3119751561396466806824579055115,20771713123201273769947311000174125,2525695111463248951900774841911,170161874024153027712726600303609036364,1393966071437904609267349888834054372474451,20771713129250330969517005964525276,20771713129250773691374776335941344,1393966071437904593549247964258858303405799,942933098223581972654421611823409420334458030217838321,1393956765705960696545838959361300714241780,26947356717651809522979192150388451876744523261077881126302714451452641227,766340586670990855490188765959511868040031168473382872,70000534768745689418269004898007816839720758600694817368600532610548655543789580024860807016374747135]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 23104162758892280340506451222712758532316959544385067110706927774535296876585853238892203387522516829513832837093198262437781532950433048689748364990771100676822188199651800854646483231448922711303666911826855553137698186658373321716928012000866550519476890735711929795269194776074258581290410831043958719836337878949626598243380708873443042788547435091607866704128322217780598476026734404701772335437746044583116438310267396593607923246097786361056352646143907166486547377396561962347555354896712290524694347723776589918223653066727921072393033365147238513198111936037005758973610150312488921578863413801677815576820444804736443756019687444956264609695370082132246998708428692403688652500364394154913882653066249135922267188275340731226095626522970979364009555917554653745921924283269297121929780051518394040975938636449118661298109010559304325822212590244029123890629785860265977407548994663615802734373333024381307906590847072590365087274956541119184726959781421917234704166097629042983870236414643746661199677221274361383940582100574217495908484731760991753607161497158146120099144865977306932282114590021711411608579742445110096894876413421078457365381858372306009528638910387786662857040010554533938800079912525620664376733256759012928488991241943756287822472354488718456177868170878565248986211863941556946422778519617082409069373438041467100956097792958491962164950951112256329264524251688122416969561122724732293729862486463744905178693400087847580143662235011587348605305042317990984978400064568566234657161343821704672985383253832634949677297033804699598412405596035017843249881140110328932706756398232657155524237290386828956843489383520126617220193968456321880780864483118254129175914628028403477373030501383550136361648272836357684434978010754908792260240226876896128912758503672954777133896125949164689617811047377330016518089467660233589337521316413103328998572772018369336938787288178972330202313253250381722281371773964781573708312127466849442103628562029040877888618698568270818918018016318918139350481852974567036748431912586267352690111630678786656014545187786578935253160413250242775303934923227376397095326417262385577511032965401191156343187470332757830896298481946413530169365963295435686080999276887176553419238796775180439826054608723298188339985367890827885941731715493369016003634954960547557685876510743711183685006658441219565142984027478100242619580045023500830011158202929168200982863773726156123479686728060343487923487757493599036581643106136535703650577285177422244132874851949727001536685014222026633662540916621829754693021382802047622396265385775601420371098329348640259237606865107005407881773278555699849274014556092568574200176778530161273874062276337051443607535149023567995565731309820531736155261140117233577616438899445501791149)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5983515176144572055688587745006809860207720486352121118738,20771713137713992640713696326041621,1252323525821113308850080198654436314693659,78432646458880715076033638846721900697,84413118002231678505266880406065496278,231611678348552994432374354677871262296246341532215905814199772199651168370929,1897368297227294838715482029101925174023988475471226152840205609877450315795415353,33207742636835680076091,305892768721132872779907423,730409567400259007524767140138663908046753107538755937,20284846099372637051291845802967394,4522025277860921702,3545749223199817133236352663915,730409567400498592900021238891643934148787569756619172,1393964742534427373173167217498737822548390,51428270740486842351680002423391612552267563007062326234595775,299847991904976554378936768,1344917548819014739066004881477118440980937,3440877671008911820,3793203037191682791817545269709,302259202013680962824389070,102820987343,696982703006131824495057818981187177660883,4449958879138988504,25151356648453666720943343101755865,3070399609965988300788579680740,33427857351095943876612141205864935,9367352144305890536315372042749609658624482272599666999799,62274906367822942570517830907439545202660348036590633462153723,921982107412317387513448842471926077314950770162582015]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30111361858717761072653757314078602521547031139087362439521425404129044200435879686040704067761188317396861128483034704296758263378261516133920442101958149790036685110630235678608400800191314877616943722409942228445172873696808478864940685984052088188033891803756319859138369650815092930349210948811278741787180058096407417295623268608103589032011214448028211581897314006071542529506145117831151296499752159790938112166046657272058157924123426502625050978724634064403933997742876690303521929544699493723244164501251537162498073534425420290611121512673947350266004842766484064112651018993794523235224563987223000694837682970278126021154008758800535467464734080944224123403319692975458287854884643221963563691480482596994219191284569659294378930949104550711130981723758029260625385271149462898349898456055024430246327962387606981681340041234083779174312082216215895065477728251301074954730034245630996345382251654269829890136161938548279311112335373240119352217627536621457667213371066202968331321926828631229681473794075738422949850530279518318841380523178147789441098813423320264085066512157160598635380916940260089113064720396533402620387172659771833776221653555509132991033684583471001900242756979410213686777259665576378368905523198287716948444829911589553463395578522157056956497958847725270212840636216474155757346034674662076198948078548164007682787217532027614488113381819451301381650700826187446044019481445719749166428711412563168592897101837202275722376611845613574617158662387742795520334056664428291067067406702175258452276108721512298085235151854403466174350988176247287189723368385207033452020646856928858525764249585924979283886051745542547553099467360483244780689081260190168527279751695960392080237354182595274389418289378393539050812650415611224038114560525862279674236882232144569433465731856779272383809289564146044777741174178734216857312119507352286748285217859465039116541312452459289527610073952625837783831185684632952691544951203484646347489819139432504005989824054445257183823223177254434159291246355521592093855301108060004200623246345015032039981831715141464317097346713839592397396037414325817399005297065619562448116117608908817500860870820451045578524547550751780549930281134317247846196347186183687064193164173681239403898132204160152052243687447147311408803635079158518477136340825475251989963530970419737597019416268723526164525849322512075072545917814036675526684247189913490382342835262303010683174523445051840501187439091740337279017704256255022251080032528579518084577936593368564117617591464262411076471143940590674674507063691842989682979198211600439160703384442497784083457324693503472579105149628481465042405508377353503387857436008358089193494384904417302831643025596816981722635887925166827678996951566533911251866785545089195567820353183594287752068848751048461242708439177725904221665272227295843286696051003627147180)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3050464403865959057973161640465,298632719882923624488354453,2476109802223759500195002761878,1687964715001827585640003143300299516527263,5709682303026231935974074595943011956839924424,7761519647993129348743267044917937751750951626,90258610088557044078440768084458981203298485158715,57850286539813209785148,739398533577806792605195036231912193157300649034924891,3477194574165590876,51227207313544577035527347103687977733682187191202829271188425,3329954961504701601247080179009319924503363513695943589809602889139198,36454639629449381004287]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 194601932787096806381233218996954695551483956397252709557654866976037191695761290096692824774425184701891262594806914652917172960180907112780862468451441062330960183843418651827862405104445310759829889488714136223447294267190705348860927021422628051552611065098616358968796456066142156734637619900936033104243320945132577078173829269384827337175262720767533443837909101386246255934498942567954621118433280958972172822710216397583459599849205509561628678772515575820095426272280518127223502263719559844648161600049963492830524405613579983009638836559370989859319197673665804864086423603691838804430725263592759672226935751813238729500125005959060979131780260261848145360931927302957443519092143543526017953736245243601382647359973423954596130547866030532457333984357816172926329902815772087509521698171125743447830634780376764904679948177598507491433666964178000138586837816905383622445914914096260689261745761615472770664187116711490505748567867276367789155826348443844282410730051242755306997656392355603978776478263921783751087164593474368276112437603658192577791957642509520257262130117230709265339698011559874146647859819117336685234093872721021512594926160773167006069398957368077489665627560545979535892313294635931191903820793113342440129190411143633274262375797458661656655023932607908174912206335398414812190429007524691936061778041368550002924957469288129860123242116994931409735631358285300854520442537773078488742326454180818843650139959449849297658488756289472758628287104951960712895770600593441804267334274546206481598460035586288447947569672900187558587183737654772961393994476988684557084403921519783382412075198257797582363357266316926100367981308120277121743682880337820332187440582918836315462887766095382923518567224554770650647324863938785785944559338308096810208096372512699047736417630457119378843022269206355656064920747929190871306569559309288183067168195235948089427406249952773204190200666628742993108969614865512523593400086374909566556897274885468165516338714730936816950626513928301928786295487855409292791861049239208413523286723111161306698489864626971911353501067965461669874377558846596673033722992261146122692710319501891678939592841726439686761942531777136380596756967866181437070689568430853219492710533252089112564533704918529772571072159114750114221341001359038181514638467586107294490928052503484780395497733324914919470572765820393392244007274633849133912666896828772831386323004365799944453026076912649451637392532041182460967992661357567060679120801057327660463176951204760119921096983195156432354868618173562501175073620203927791893369573965695553354404178685892786292161369598955179115190555629657245403133465512201272209589266323115597868719526746840047172405775829882175751104973477769844317026943228736255898256849509373)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309520579395704286870815788,16816106801233380054107989428950184952853316675,11017896739325811044726698204406923754642228444,4558164037853529309,298633162604781393517593822,93547122685928412636895042010002187753076885570856,3050464403865959064571037173115,1233270264150701024643830110311481227166203804655371655,305894687524834084006577544,298640689831139785914074505,90258610088557044078054486058846068605795886319091,302259202175821545871099380,34235991835041495687534127946356689911079756121401701255466158772005520888,1830662099409725420879422548174989032097498328206967246660460388542489827946153471]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 7628725672619730709760266012182432263003252473167421231752991181165735616413420135614973190790314499318700088900631397635558108417455293584287889156427550615838199533812518632586055417171487564854593862960335669997609636468070564037599027482584739382903379003723723092669829901064505168863651404922630980254058268008030062978194304702731878976197019839306089604720483879920073392830229638501847932304796425514741279823960609247618595896373696801942912345414045592190530598541513282213331602461855079509305528697145333957824057836987732482840663634156720790852508044488268630051914227744145668159696585523635713350883209287398911940944442020031231185701122775707547846949100850750142150248956833001121264855642911538287233893206724571730951813372505492412264120080282743809494054865039798200117852278992914370029008529423024946475302764068753980705352347837687290912445589819876449371161299381322723550998648882271740283457300917728718862284016382719929222396802943717967670346384330602404164541862012122535491918110848372892723314702834155740981220438378265229342233262296023180443267359248343404127331526943044903336415347237005871032087236444109642161191916281763935667402306061021293096754164842023609300994164036461910843098696160435150383675832044251650538372263220591606403967802282177131073872130898812399560938526304692822592934079538076137624271689111870148719219402949118733191768732457998027194081506082348675881594094959012377533524459675822390879206477150663189571961556846458103279110150647566471144947288588486359425804085894541421841557692094963976105596206279794606294561856326310635641923127644844528056258686937198160996691868535967319482014724372891147924942260990258392935292468811835409117967747990296638707852142318956512977982469871700208633996445114967160797425924794982026745865961385016365390729040311050971148619403973970829636978379762887389389260093557096008199972404544714934953505584842854184965717932546916425757502354575307669380675461668266711258189435694983355969057875159468811247263709786554952005859474642007136450827340023667606136706148439939071026498481278215740063100706305654309678920155410533725612577580952211243263099763703313379020844851012514815293062853092512801169059018525158924375006087185066956967585065547821926631192891080984310338512060327121581088258230208486229358104851312456605677870562654052959834283291801738194938419086087429870646978412231067237250703475894334395271706062285656825832580079080202633933847308634758192530600464724249363510492975746851546093471065206838975702434527397574141173908068767555380662793377174670353197264140909158279599086806448461480410593332692102617648427247691974329349543636264384222621450915349934038255614356530832375724712943522560631381782171250325939282167794735625520233914739060825915902)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2476113429001218344082526881299,1344958098062232793540574402353184482674310,3477194539537417863,113277394495856408332830074477710385481276186085007,3369072998200329872,3329954960299301857738138488610656475633183939563357148737967219426986,298632719882923628784174764,85080896432399607639446655659763582640,1328621885507179072873251113714102834185906,3387146614605051960194824259252,30507190368170103677868103079577272,56965455423790133954238,3367337155239384912206964082367,3783299521305176830842949813952,2446464524012787017177081104067,766340221429402344126227698995369717595775690622256837,3070273862641348312204681234118,158196387578636864997517566537238759116,20771574470293639006201277164832461,30019224103154753232419264168445655,298632719882923628246976218,302259201454988289433880283,83570145842181679585315450663196524257572748719100260104357597,78660093662,113023043295,19554580369218378979874963997869798,696982703574168051256699809261694903011047,2535592580064073812629827602154,89161636399568898508427256894317677884560821339887,763347066076148654949746601994911154500565403534509944,11374725009348193177844361968629848492777293718,11374725009348193177844361967458888398257670073,93181747276595685284493764256086802165759877203927,20690533909153557314619902249551832,11374725009348193177844361967458905992591198175,3833408908203355039992152357675282390865365002928491163591704282811856276311758151510628742231381965965671514020774823914,763344873689746624621255200774798799387273138614978559]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 425392022543757591814827807252841658211354872986958881024394712636486083929936304800154490323145467764640586316005156077329161945147083145711800237584248082303170897452910107012756812529180326472952377607785070268978150683461492780527648081286316657520847585395446458196005971591283305532180726159573140765753201286781779364571894724641141014574749407399698366337794177501444754300446505724773722607107717185549415495388035754931601228668552242331932938481560014808736260287316289389941339584645605744727832663083081386452533955138025984782965527384309747893994631822790563842930369101506268742150175382196416956803253882679794672108765475788063108937121870762760116610390232513621245183119867398762178825443117342712741444480346353652805679895223482221631115709772174856702150559802543369656667025871691200409670057475306579084375403973012714261746582632485128991846053866087187556907613156497468156287381280259673359410723288246642285654306865354315464274477999193773436840827611135538067876397621450924545017761719416493116962999116543331738176727801973965962249335513941959092628799830410818290906869951628993522329842446218242069139337771194197589961212993985415712465555562914315775910511400045368185151783094095448763214405527085922914291676157900397751887043783650735212476040605010478885818506822767771598661215057908652748783025437466512270395369255328175906672565824236542886882565392869934577548452768215104660723457922258478287556862783715046100192098379222694632684580783947905408491572397541756867136863067005918191786543123995107095336180985598536024867156046565904108734605704544932294209064976907888510243726198488706438583659529672111176786215893223149330173462075554730333651429897401405153626162046138551554013873879416598487837308133008210417679882931349008290410007361459784413595077515230366380673805555492596933442177386236873374436962584927730151555762080166388970966399036656846229503162974031769309391238931895392386160113971546808474842775433490765269553665239666465757162217310984662061390578760240549689820181630296263983944566762297127936443426573033839022793068903509119774048656309317870655034147811045202427561775627061849329904342742347724261038778437243125373984137090796716010651324976452883250746261176609714946800923591337224133815148219232457046808496277180956972725272520112818437153524384420994345154004991061439909768855142848879676162868515752251526470084423531474699214531248002200603971707002335113653753013841384086216744929892354523736974707406942469972011358955091283726795584183547080385454289010831896020437017879273212281689381986081372832307544779273634562935855738408244486723629211173837585329573020737513713005457818720923950705302896504242484620174308944090375377631430094571952899991450080500035165603058942665673934478802050526213556687290723713302367845385630328898826775861197781677863251455489879368668157)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1388516236492699362529829341730821337139238,9006469462597277129992961671120938,305886716783746862508918830,2535607094258377719380438403438,2535607091896960290760428538232,1344958097575375661145648408230629424908665,35569520432581857266043,1344958097575375688951238902484948269025737,11017896735337477792453443358241599950953531851,4630195248981494220,11017896735337477416105151760315401442096466384,302267467199971058545215953,91354870153676902215875038336168254511947376839128,8244569148742929310816129349537389119735972464475748750686923557533554792589499701654930276108791,5149756302068386861652705137521751544411514432351248681490081366559231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 31856457732478682655904689727345492322645612786516601833775069862847069509282085950026124151094505400316030004888881357967666376165715382232053479315541366532050523375612807966720243324453666909548381395272192933227715659697757769969031096418688951159837722417234014471692343023192128585638959430178098073856764000311450792091309527932692933739817499283197288795465530381433762646209206506495043775659474630528394625810132750796762014161367960506228684967404452800127061196661442988224784182779634373151869088173823844028766242046717416222922528093429633218137875627154360464408030842760190374330211516414296753600972536707965521205460735897572080093059258327720475716076807835566164798588071169036417197618198939289959901581343545007875138616751101531769208330724206101361267745841071410934078832789188147356523546227518369978585107080507466175154755103875483252071526473784804834950571541526741195766413552555667569766287035084512343210721007147097634257680165783371168459875621486742459515688912933598232429717160208100349979782680782278550574319466311003650871423420560202835600035550878134947173399351003058500063127824787274716243072219789619961112949990749652683636093778520986087394923057521620046847973844138311916103597234097609893240166176471591884533845595078365839091007878352007432145975976573561678274636578409650592986263078516320045876647905537655619637839049118794274888719865778112310006925397002998006141884964648976149381531368315512812395892235724177788333493968431221664580798135315634942917414990523014493219944511882340001825161554150163501040213585289417586851444561421844358120392805776142853208110528978060728711952410069123303188710722097687380126578403003692119521871410340995007134184893146816082372937932047349100544243959873104149729720807171536889165614900664094720236696476955809905645181325998925497653332058831370960685245733672566869174396920436341309200522048530345197134340428461299647632355039785835556693046394219879842729521162508924130556469203302737306489711446557259751114045043019603814071943520969869554759175931258634785943627167487586702143217699729363156948395376794119304663038221374030492270470729264737757065131820079554512798257198858795465407905565153359615535402653920152010016914643575149456446314647553065649898964536210365783077894670644518064454942247170260071189922890420948905144837520368872329840657061120551138602894564625935461321002441115872286534834676990389423844407839889045106578432980032732139714121750140058523315645925874135164207567745153390349847222207976631974742225943728791574731442821700620086579749936307086329282680741186182246388967544735832462726364367934030403244046753943560239041158985904724297237089389320889911028638067048622396752170646028066525821117451026978085904043350633308535038457161904858601981)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [120899075936034176599935717,120899075990083970003454694,164179455270431599260943409207034399466,4594091676043070187,2535592586705838553247386487537,42186763143839498599437930539803858068976406141824703980997836062407412472,101554786866472840134740731,295012731510395413407615740,295012731618618168333978365,50423664722647461665969591746322965940241757466741743459126111,3369077396246776702,1881896165367401639212330437504,6155232501684810121074302507495912267426289311765882620866,30992789678531565876379086517947332,302259497341694941020900294,203925719865151755586989161467954250483448379397936366984110129447778425479429775942372351]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 12106823194857117918965125717647491959177378608261432713794821894938042715422301540333842146076766679071974045103249985898958212185759046705198317700457602031496580180872501863397159499784878246668158829604295928981435986208469188275669872680691818848040702392171208525632332176001894131709515541629043080969798115044851871094208810367531908630102763232781035859935643364702381605957907263758546631800277271982664195451120955513466538059421465665625006018012420127806082971735052180043467446654199155084545724381250543036214670496649924624441553424896690021314442530275985334324518293400200489245478737528282595201617766965544075696508078093676118950795425107558009422019443207191662472295617590856402549349155214413717490293147146258177840971206939775603402470317296664933282709028301031690901379229720938517428482015884815519423397270918743552944293781490673426226263343025013718837012413380316774598025649832738813734040206341023266999044755675426265870287891086599357220974411726866748238052528286384065253038700479700873160332403587105873439613693374873949374698166218651529112746660245923579730749990332778963097270814814478457414407778653759713551858335413437136025427603036762657693846795598876174695859591972358206293437898517061549577468421927290739165887894877494628983800167606945488840887340508834762521782316565134634567319874170372370277365526567846784374391362621995712289855381024438569002068983553782654984824545379970767383508285366820429512855080408789643432881011706824323043054445074162001459965169147836481692319518881742029769962301543029977738673561306128376731317874566638372615823908170565967352812214392332158003019778783549605313182936670820874853646284644696745895765454313109630451162715014099361771103706619488849891728148020402494466669830242614125857488420380661097475579961498279607057879923598390478131443359593307790176702153389127934185955121011514225078467778036097977325311182599322383304571573635830247906629022970987992952264594392846590711990820952416250627171266383071032452456371286608504790144883351497149951896699585311250777581232265209083638114221088659160806561665413770661633907788834737347190026368602099160256972781595284045491826613446309260709679319561251329478273143487064001904747025058788333333902959691856216792997955737560093414627134481890277946021977757687823067492972117412303859556641275575579831928747259973225574881206520088384495992064184645415118940750069814370789548044599524757886005299878083252021585437245894983911592761853605164054054276619746623815545883819860582843612389784444688680458826317481935186883731327273133783765009026155094185893794391982573377338540606944299932851142938926967672939651621431354697921320423382463448955659335944486699919556160370191061429601941255259112611783919727772023442953474045)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [674708497369881473491023612512717678472422600073500587424083758085,4070501605991607973394949098503,20284291487721875716333741817089033,10883950701363120337613925936341498647731391500,2387020432536822460557791513683,2525669716936785051348640910460,229723062631014259792530559,2525689059749898885415436733569,2387020432536786422964679527556,10883950701362552083478287816886960677060496520,3793203041324257920268679138441,89161324178250406489609838005115249286501463116938,93547211888893918852326490558087535962421497580683,90989360950778638990418441758683389567509059226764,766338759793895207818163932016913275198937070151027853,766340952314025483427975786281490450908567265237421198,766340952314025494061799752560817434139023747480177807,766340952046383873938383898490569347674473477417356432,766340952314025494062124350366816891522437080538827921,89161502595101695495829985924870016302275961441426,93547211888903223610615714352368234236975170604179,93547211888903223610556261798411226003421470280852,730416875890124948434272526328023205152544784233942165,730416875890124953751833665417247321617845727712398486,730414683593040239093480299440625624214124035866250391,730416875890124953751833665455932947845513861302996120,89161502595101030476065001121689417911210093726873,11151701211846222779353574832028933208910220443,89161502595101695495829927896430674800075575544988,89161324145562691281852028671726109041265786899613,418007175055419593965839921656764686578561210763376447413809990814,5983575046925948305280283052598690430601147874961703980191,6277847120230965078009409363249828796291542681584728427680,766338759793857096192825397993761557197817345095912609,190087230197331446640711950599826656418,6253327191578136832137530462358002959570327731123533008038,308304569161698425573067945,34536232504509975481550,10750010103932726016155654298239777724504394961,123848300502524462837994444530918876086819367814802298840736147741375134390181956858825967,5983515176144616853198911038167736713737525099882592750868,730416875622445222001699637695353340217488746765765909,1355845140690974540594698501302446861045016,45278812949853064897940811330604344030831182339240363318907017892325117220,1911606726310196729210108235045,6155232501684810121067656205059640452562746040902610734508,418007175055419593600241461310590852018367748815075314823922077102,2476113429001218337484919393745,5983581028486417554198743626945287529977230428010695249406,309517775202462680950525439]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 172310924603934397765243079274909620004032734224800653034395298099919265728284745412868521742575060981858014594370993159797569205019462417970032370640861272201944069726290439652717571258046616919254081489180841420988066631088780385035638663534855578512343109830852537467475787588693809689940310600990567413229976093828909586836856579196717393939175338316105855200344727888510027260729389308400752364761409561393042984998230590348235203391457582057619102601561426056533930043853653004249111847548736036208361641950160039044578704231180886386268627220834934470217772426274325457318247276025650129019616692103848688276786671642838017632552957941440799891789441720111902422016140319213043038380332874236910174441218171864063966844085601269805564907624230018222299453297157752889286795856471242007653356128622591792525202280801728735708919068107116019839897873530760410683876801181893282305354406515391326512677052780232652658230072623511219246659478229348933903671634371417165924634284195424393635784163456284103635999654724989164081979950632857669888973623393074314759916939779559999006195586515538211604262769690066647879904819562938325024295950842110221729309489130378761019990260939994980280901661627690580678521991490496807199366863581142153099618022645911745193808189403912529272758979966304641306899690289180431163638656728939462680977003162427213762726398388527541601609782494892205686992088293173523122002069407143843419482303292597580806300234657802068164055496404489245088012140825004583363401545951143958972833140184165092781247359531347557351426776501646077522198217298927249963529227623152518229637325161830194922230441044056243311097551537319448707327114889624263540428682803913296610200033803411835415083279988463827398166863222655334190815133202720619100063511581798373560400754011125298021998699437873596420666725956901644458484041392995555069628853750184368676079271373101707533390366162942040517096173726510030025500071200075219738379867885246078449947283073933790163903908957550635036237300831137088781718383967016515057615169543146815205028163808306173405654850769069905419118669830076194531682003522539122370890716540942680012312867342068820988505738605676212068776801649188136631902037980053720806145764043650536629066133757596903819617917933253141411112592599640117183387947833234284478719473313738389131312410491398299112342044325834992884041069768738571123076865756721191784536783750732951163804781269808436845318507401583951954204595897545362980889474064342005204334775996702510381326573024505256812817250338166770180127830190453899566900864380051117045877446711848663273780918509716635489209768081070066361671918874085481055613700671514655180532134289039119790159754085326358919644276187579705851684933920912526167339282821835542861462486733114292809453433661158084644184681496404062270799412255168338454102307431530335164954636704468836837328601389638299035191911149642084105862006706216)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309517479982376745077558784,6277847120231589542445734316926204767466153076036557753889,6277823170601760645209607330547088672778678560923004685870,11419337386788289864054925549025337444060122671,2386975699329657326732950687392,309520579305700488205848227,4341982467162591023,2720497454436798258,930964861716930720564104907504117656496488217524850490,11419293828651806142326854143336187789579145023,2386996253282308170458212519745,169496124072522344049376725302693580617,309520579431865049446633291,11419293828651806142326854143300150196467158860,3723874771756449871246980304718,11419370053896082270756466032342572712672022354,85080409565427763549958279939491352405,229719520333741153487638360,10883950701362714342755117030250352255070785370,745384845310268248762477466609504453937592761951604578,730417971882477691369666559379484811076183471369899946,3289510105994639955598821890677517128604939726125875978958475317104639]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2994149972057544524705834049292024235767454630300571847573630578734942708055862577286362259639607832118591337955710576203835747706794953101134673575651461421574351362034977235975850263945627565498199011071433075168743843560879516369528363014779081853713846911092943198862858979616326857904945171670290057219204684753245024673791297002171998296324045870983566111716325671821789769539816194300786326694324255879921219011050472645483773234738220199873848484422377218123978358722270534279345974344477746693303491417475336740221119604507939161866507528345503742940757660014867127581471423629942077907799460055826640047113036697119744293159342264998671195214410601928148504919359951252314102964968445937538121109151470839178582847702024593709636594470695209582619006171086377729227777137565606559263101932667261241617156807950731003928325830239436544437918466176238775297476624356325278857996598063333730036712380487432012911887964003256936452584835874994028699037176249932100892693609318670830403426767351730539532442429457670355940519769572385572378797266537202746551497210050318190699997258322425623841762688024791039293943588567981781744307555898012933917291816770959639948867821372559255567303738522606270507517572751668271314109161038669890397782630917008869918760004235651720392806650703529661811389336949676427107638336262894940369289749702035622488245571654856338376873243461813077303100852231151859980107415259707035159337538050593464484664304651920643475668133928159119270260918644760939893208946609405455731466627985133211814496253102550250110599499165696078681313284263736290754677233924525099774070182667080865581514722414827788966555482889684343471335796043896500662821319240182809109816928651983795572905890075241107296674114520017507901111919317802515419055478035784809516978888672773220655473753580906908553556581105720536843756503347297338535574551057361881179678283009776096201099638006503516154575949390244987636376031312225669516022763648709307437566376198325132226838624446742114379624081666882998163447587344868776192730843661132643137809840720601899844836669850207753502638345801759985514165075749066229834049638028628756996174726024745824574523671392502582373492897315122171488157246538458735418104737293536827224228195711838314281557125359846406986842854175681817567643902988388895768769592166477507953193702037987592924907917721872751219214599935563265815184147934970576081295273726794918326189150886918466772590915598745785196400893667686652209239420291992698793425581189210668923655546654924683229996166956428139750926281340466761228811369021625882805888868908583391145797184644145805472917144475067832250037393789558286001683106129972680791872966238936751833699966346034268932385583008943054682314126110780274365960106480250704813647666185256600623339115325902154564799607146936573797646799586502904612)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [730416875890097725844918534317744043234598060351705108,5983557086166951736481595517964867225279079736358640439318,8608964318364792390842221306572133396935069723,309518217924302857793490972,2525689059749862854419394514981,10884075930592681472209700210763510112022581336,3783299521305122776637540651099,139582015476439524382179868482713238517459620778078,3909597323738239099,6228792289838982212123275616289255870409386598171155517565,150546087851787397230952756506437988884651192111352,2525669716936749020352598692089,1911606726310358863199840784634,10883950701361497398178897930024915419993624893,4053664119340814654,2684468656880898368,340173498220811183307122716708408112776591084170974617922659682695210981020100,730409567400498595558801749015133516387392081965765085,3424323006380400067485369631848225448192308953309730776820074396144094,126291832604954886009773605483189260768,1952163915888278619497599262826770777730435990002001794887999671133035562670915108518269526608759614577381246132194614549427411374591]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2346251703277747744025765955165819240370324563698594720102381376717976060789380828387430537942684270885864735229222944199758792392507670937580157106185507009167221611073660594517429865785269142266289906587945571029334658137362465609117799048362560802369101650129041432131752412526878860291667619617342199528670384346222379632675691835575361536785560874477095460996933126882867634401100779316851452938421981351518122332053670470023958462340027844503884977440121017284518267616602021056422743233431926441953913554090961801167470651991667041052710010119341826841305599539284317930605295778562200468026421642717527657823216270475565792508685412984109079800578359927832640364527244514794532405473692256287000900023158267304283766828935870528319085958482006603969866691429691679957197603704124038987590892380731957280678209802549126885498472286661759823632557200843253904174292312533880033539762174279817699814394430439032576262895044289769216993857493280482698961878355255937601629091378582323203948107938491011040357947125999019048099240019422192080422250953729437125852837520966456666610828042255384578312052535274010783595416795576238287521553798287096934646586745436169010725357654173118965857662430445796274463789980092985108395689697175945844982904221472879889866081091703618916336265631157868911910211244096007580472585186342045730200957754846203796238185947664741288891591893805918913932717440358584556778142115935946004030957579843921632356666023900388184284800498423554537241712735876506613250051453214685111516340187998610562841737735800823660272485507207807273928549713438782102947506893682490331009583328507191870342151566838993236461061839297367222390144116469717322268602002291553958817883554367639746988381288445488680220923982646859042595535970951149235042715474070489292239538631221906333470977965820497642833011603352136808362784740705479358221031873056262025286556525946649198777994888923145515661158787661375176367911333118777183278763863912735976132479709819850340993958155380459222822610206528672655101084074958066873096694704411073382037313231193609949423422249135112148768557304751828543684115317844630819807261490505106689349520915259515641968211136116020117597217538274638233875015105409369034006043486485464786058972174906093926027389869651235272793324636285052173288830451147422021925753780315014533527887522540099498561994842560362100045241923567118616829017703465151261646848922949829503191029386088392615097977229812804867226254380319868427065331060252667562886636424667676250080595476250373175026874040676668181624371395950684786342680520794919240138194574285806448649393730355266662537521065003013846604320223440061717714978819883159702561245287161496842768494567634370495811076456743621775307678152306057670588049089955582684293557336155350085958991419217818906897766606819183473665996824562974056)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1328607263349584186515935692266421978288681,730409567400482257352161401881891671656861582324814379,730409567400482257352161560338216700185536769412715053,730409567400449586256279448773676288802777483673752111,766336932381554430852242638885598331259301828259369523,3909388382436479541,3909566512446984759,3909388385120834106,3909460959330718268,89161324178247082445589344555845156995703830893117,93546988739883139191953525155757298902257309209150,89161948610005665702387073800369906282613368050239,766336932381554434844875900648954961715652174459851328,2535567196016494986795332620867,288967805480879485017903687,24795396734090349040202,24795396734103234204237,4522139652303311438,4522139643713376847,3441027209422131793,4629977526081442388,4017487967631135319,766339125169250095364699156840760689368764614162928216,4629977527157019227,4305718348078338654,4305896475406324320,4305718350764528227,4017487970317324902,4017487970315489897,1822462948319612202672417624685,4629977519638991472,4629977526082490995,4629977527156232822,309513052259448694551630455,309513052259448690256663160,309513052187373504032690809,766339125169337207650630917087407313268267146825060986,748378000529663021569067494390665309926922693104259708,393664624677501,3441027207812305536,3441027209423049345,551988661932675,3440890868369674886,3440890868370199176,3440877673156924043,3441027207812043406,4233759698275750543,302259497161586142177219216,285334240503047353600987793,295010370147111172987048594,766336932649185156627954373615082995672454792192348819,766339125169337210309736143834962198190291563286778516,89161502595101695090062892370403803416622627967637,268409573888082164520538774,268414002115584923433718423,309517775202462693835428504,93546988816107719097274847903237564045946717622937,93546988816107718610239525887426114774033668919962,4629964325499458205,4629973128035979936,4629964329795474083,3909460959331111589,3909566512447378087,2900529283440005802,3909388385120899757,3441027206738301615,3441027204590293682,3440890865148449461,3080589700819735223,3188689286016160442,3188794839132426941,155537607316069944116486389462314472130,3441027209422656197,3729294964137349831,3188794843964330698,4305718350762693323,35272498801250775028428,287752387290181791840162509,287750321146750349220467406,287752387290181798282613455,229721881805248148834570960,4305931677227504337,4630226043360203474,4305958048055644883,4305958048057479893,4305958048057807575,4305687561752761050,4305958044297548508,4305896475404489438,4305896471648228064,4305958044299383522,4305861303111996131,20771554662042018423106774143881956,4305896475406652134,4305896471646393064,288967806904016967266980587,4305953672291439340,4305953663701504749,22433961159135534764784,309517775202445088764482289,309520136601859309996364530,309520136673969689182360307,309517479982482315373728500,24795432762900789842679,170160331798357776193913308014047154938,30845982844473566057212,223676071791196132978905855,281709233787393999862158082,730416875890054164384067115393781959489269084837532419,730414683369989225647322332168104265792959262866952964,730416875890097725844918851230394100291948434527507205,4630107279459373830,4630120473598907143,3405128180814598920,3405110588628554505,2900654627765572363,2900637035579527949,3405075401034060558,2900458905568957201,3333052994590626578,2900529283439940373,2900637044170576663,2900654636356621081,3981536151190000410,3441156977833562907,4017696894975234844,3441156982128530205,3405128185109566238,3441165778221552415,3188794843964265249,3188920188289831715,3188867411731698469,3188920201175388967,3188867424617255721,4630212836872180522,3188867411731764012,29517979400753062630190,4269924866682540847,2792555040958534449,2792359320372532020,4017564951967126325,2792555033442276151,4197796888599221049,4197796888599286587,4197796888599614269,3909566506004599615,3909566512447050561,3765451322224038723,3765460142207816516,3765464540254851909,3621327334833541958,4197796886451737416,3693384928871469898,269622631183768794732417870,269622632606906276981494609,269622632606972250365350740,89161502595097706432044507672419325620412461503317,19311171596151813776082063695729496,286549955228785302863795035,2594387858308453215,3711282790689395552,285334240503034159461454689,285334240503047360043438946,309521022117658833593455459,2535586532924921348221964866407,309520136673969680592425832,309520136673916904034292585,309519841453954130643538794,295012731618552189046379371,286549955228785299640734574,730409567400482253363503858866168772765090933422052208,89161502595101695089587523395318217391061364265841,227304030166014491901711218,245926084099802479618866738137270932339,3441165780369036148,3404862071350645623,3404862067592549242,3404994014356591485,3404994008987882368,3404862071351169923,3404848873453015942,3404994014357574537,3404994012746503052,3332927624226493326,3333000207026639760,3333035391398728594,4197832090420269971,4630116081994847124,3675377153470026645,262366420385347144805700504,262366420385347147490055067,262366420385294368247567262,3909460959330784160,3909335605878346659,3909460952888333221,4017688096197530534,4629964329794425768,4269685155697152938,4197618765568103341,4197618765568037808,4629973125887447987,4629946733313414070,4629977523935007673,4629977523933959100,4197618762883683263,10884054152521198532148038407863206832591754179,3440890867295933381,3440890867296457672,3441027209422918601,3440868874915894220,230923574501343532229317585,3440890868370461651,3440877673156400086,4630120480041358295,3441027206737777625,551988664095707,552017923560412,551988125062110,4630252435397301215,4630252431102333920,4630252422512399329,4630252435934237666,4630252431639270371,552017921397732,552017923625957,2900637044169397223,2900637035579462633,3981454775249949675,3981632903649842157,3693261768534938607,3693270590666200048,265991427100947726281364465,2792555040958469106,3981393199377568756,3981454772028724215,3981632892912423929,2684468656880899067,4233759698275685373,4305817321573143550,34535403758604376331263]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3636522752820507678410105571894110747762674668704090595727279219818561314999727058477991770994256652318764709690790148508054990139032929897350272344786024527391448107431442933481574439375299188254848416675232785513284608339375467465957514314765041834968501819639893647581030282085036980374906932307747093399503376576553869935471054664322737080251968634947286649943593999334189304084408478299467761715465069832774739761079646286479132278215120855398358786517457359090250170994409647139751264235884117139225195730900463814164007554824694059220913286139656642684997773532851448770526153466634880384080051942991267775731071702515994122079173382394306836580230489097189155571765781074171812704469174702467311713659785112484763635264086186468521059536900005586537237731754860080519092466233904422136013112076617227859384479946489583743690976880410912901847847843205545716847400845542996788440273622043425587897524397368687219128838161039695303263712349515202276815855688099777760360475060076009197694780704380411793693443160273430480914405958031909388831916704030849144504595366630007289333008190987224326861548108720578204918464627089794744359456513582008686901554930063825291637074571315725092735164480137791947386999224708583959688021162724790826510472594184472730024528256389627301371109504573103721226741289950274659087483666480162382256785453221232561166746081469577818024885682345843840294822799682854711132368281524789930115760130804250008754693056593320333830048801096403041013694839553444578902578456593336585020858729469041453471258112125612210219531103143720437724198340406129870689396167964382972504057891540662667502697488001231560696237297770671296174259638512722642620395250358670954726680727667137025049390380779202617316561441110893307137981706333114505076185237308595055372172692134306941503191143233108562370436108189732908787675918420426069507180156538888021771767110513879925076426998676395887815420126806989134939688800960752560765597438972265637049023301163300079648343757197263967215528106318322948934018522659415371858669515780082264965105564696634082500666516680599333223817424637429721628260955146797971695963909975744952122037040278442061762209382031104311611300788158812024521916908113630390447994253527262873755425677915482980051788483994981573904042859158153344602767090912174199128265313760228196486981146139847749416369564430981530660166079104781535721061719548458484781581128262409235173878598927192954082210420077272683765682704472728662856754364628245401605301051482952014161055224413899298014422682220760943930786362714308964152838027647698816335420713102034948311252295807453520440412566342058559392768729056121988068441969393198774342039106389342127931760691224083952861523309123473993296006890441976495684987265879329129595280705816811168684547001866584415112109355572375661644303016132614068465607841764182641377883793374422102403016945209627217618213540941921997597666218143330979594606034931901117712451289638916659848933825920620290560949363280898620975528620164569081044250959471418941238378433340070540401798086829761878629218524161475557229265873549665293696499677016273035934625783221854965473119288562785405580877883449595233441998328347937528841271793148820406060584712479291291774160156540292227676207498965376231751916514407901141068632631267087096223585771761028548931565188476412174916491103331500557751350910680401972722513826138018561738266323709395534795922912252276683918784260123122706124100220473442970240524340198920681636543239401908174975432936141817317491436434304800794587619565143777518614671749380213712566248362619383928748994539249648744863570113094135042161542050468920705560015713032911735656841575039497610388595093664397514413461619228)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [34535385691398438573057,34535385691401659798532,34535385691401659864071,2720497445846864905,2720497454437585931,3333000207026312205,3333035391398401039,3008628865952601106,3333000191993926676,3333035376366015509,3044800599483175959,22286315170952791151640,499205662725146,3729418124473881628,4197601170697638943,4197796886451803168,4522135253719864353,4269898481625093154,3981632896133649444,3981509762910934053,3981632896135484455,3981632903651677225,4017421996933469228,4017666091199190062,4017666099254088752,4017666099252253746,4017666099254416436,4017564948745901109,4017666091201025079,4017630919443567672,4629977527155184699,4629973121592480829,4629973128034931776,4629973125888496707,4629973128036504646,3711282790689920071,2756535038958851145,3765464516363572299,3765460118317061197,3765464525222466638,3765460127175955535,3765460127175431248,30846685441210545362001,252695900209068110098519122,4197726519855043668,4197726519855109206,4197726519855436888,4197726517707625562,4197726517707560028,3044800612368340062,281709233787411594732557409,309512757039468324679865442,309513052259431098070619235,229723652944902799149257828,3711405951026451557,3711405951025927270,3603317335175976040,2720363305428276331,4305878894226134124,4269685152475927663,4269658764196861042,3404994014357116021,4269929247278519415,516831403267192,516831403201657,4269929250499744891,4269929250501973117,4269929247280354431,2612397857966019713,2612402256549467267,3693270590666724484,3729299388222624901,4269863279802078343,4269863276580852873,4269801711714325642,4269788517574792331,4269863279804306573,4269863276582687887,3333031001673389200,3441117392730281105,89161324145562691281852028680580564219840974181523,730409567400482257349808612600475372698458403246068887,30506952683683298844723240940557465,229717601331723192205464733,1881896164923706841170562733217,32911261507815740495011,2900529283439940772,20771663609231055453000540010468517,6130712573030955904801702175743829348610312253667401421991,25476598186909184560250471853773993,49016956322977797343059198960164509428253014316582175492691116,3404994014356591790,19310735835213356224248912769668273,401550120613468830216593310321861264954846308141699107397225567413,11419255707056040893447286419326240565765133495,25152079633250167951996918132888761,5983575042175710932461587165644822059673534625615258211514,766336931757089995861303775313603843384947644203685052,766336931757089991870455365595368559925904656116372671,93546988826998084228999953773941633604137022149828,51428000931466026712513475300814949483376548816311464573686985,93546988739879146558691769056813470611032767354062,3289472255572608040040172795605224658533045757329303559242157413782879,6277832144954081349542966459772943553263623087638851769699,89161324145562691281851952507923553621152445125992,30993413601521029469472809687668074,2535530924108700968303055033708,282921554708838234358568302,4521897732362556783,6277832152261946353574483333802149543872483783248599471474,51428000988336709175152227794499391451729065178420462484346231,89161324145539429629488176285867592686588459373946,32026574447600938800508,6277832144954081213415398183443945855157182921311039411583,32026574447600938472833,282921259560937452515382659,1393962747394131666345547475811231301916038,5983515176142921789640902464621239869676401210726210753930,421298184121016157315542351188998736994375677827306725365058000270,28272842533393897718565825867626036943660975920562954799455292907909436817,30993413601521029469508000234362258,18287651050789317766623762421277597601055036819,3289472255572338213070655816063045097102970519572833929025036351329684,942933098223402254382926973892771592694171205027583381,93546988739879149885026776484054426912277094356378,766336931757089991870455365595370921433405264109655454,2535530923517522382047029384610,6130712573030955915693399212762612995117842716379583501733,2476175084216883655499779560873,5983515176144750652209632154670741506779921884795062080939,29517817290944800511405,730409567400264453373326818489824916075526099873715634,20771247579154222137088989876901300,93547256490393620671584657754330982757882473436599,170160170093738539136098843215262864826,411425156286624473354043033917644878002036378876781710789573334463,730409567400449566980931809042967048743717789712143814,66718423667372582243924070460699902009018497329547609430519266646972839586104673662194123439950681585,1881896163742899047671037580789,1862084287411054504755952768505,2535569612686029385852347373053,2535592578735746076725031687679]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 121516904476573198136638417611988647771613905494801161720357560821880940357785056210962391146312692131042471452554311727928122741768719062226010528545333545361696811447551613770213789122326638584874067598799690085419267975627603537679220853279365154334242750256019296869511318257562929341585089847007813397305621137940167854219349170852197814293217468327427897157152501298324255500088009539030870770859773521409423487534762996588053368962255036411171879370541839416391740678631938394321220663861639028782593912818813225836237886788277472287750417639153861368817955526252224677529370528043667069115460345077563740908738802912420269705318908936499228820935869084268551025566592538042286011649145522586518245828391285961614180115444024405535933171816048421128061797339913907909161967205026859649783392602407040985579728718875579037492228208137535115878252259676350720674258153369414287446036034535707358218475899734025058109771905934720992292337621937740193786373843435149696584769757259021953888876545600933902930388916144909648551659598144409190717372004887189018401321999641260654423074231079626818918496643991554286456841336935660719824277611315521647517847460561296883825078307824739954738237999481566113329817668162212559638723101332557970611714092134413172706518770146486806043482039197098057008628294424965231883118255925442326190413223362449364172701337262007466611660098052017178655024058621142917551770203224912950716172145575269553445876828889450275345942127958787837216945833704089843359913933811124954511090063966119172447278964125953120803889955676830078712762897263479231934972225733773671037858419149822727359237292726686330611904746899202808057368677420391750924532371591209765220198621744843689858998599699836660815738531349532378798225683640110178796040039022267694589851466461807854114200827165068821145309745861877842891428282415283363534184130811330989004201515452019620155959811807331146677475519821397084171583229530596627468910568555833281806037500213368107144197593119588244714408337907009893241408153832725034979687132527683412248884043224659665568309974020824655666434901669375774648688850862072802478157643345779156743481409376130476591204945392184865687366036952402259758266973478332205740383966121666226865424477226638659047971507088650392853389500567449953156827736562853050730925876876694476629984745791638156857805610253269033914247848835509618790648506878648609955065568353092067034908026795219203676860259877467626211707863683842886862127341572428029317483408979820961929601331786989101549215589080219842362941555444945395561613157737991983995701432328958449435295651498969880364609840879911409964671326917871355196720613758471082566143976620804617845865358240590876042161429683680611239634820167183915058362485365534282164706815503614087875663439774353991296166306426124779589971041531190954928129136255454915285032840743262948301182565497937249198647691859801681955257160808466351134301997499751133676563669358122181398594656227556136587573192184474643821619912900351587741751196995791454623518463189011108087153841891611666428616663213975374001089919157456828347131576299629365618172960165891861064385007132977209758418872330644415791320181201567001471722689984590517583066317790655083084324035291411366612000168542008617995509402627525389152661028868)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2535523666421118062492677789185,19148892524370049631392208384972292,158191762783144862383932673297999091207,2720497454437586441,730409567668200066827938397142196431852189743359874576,2535585328722621186348775069203,5149751360331970016925512580969300192063869018090942551724517372089877,82361877120346859556966138254262779344821495300396603017156119,628633164561354510067576209505348638858943461682184968832614815263,3404862067592549920,89161324145579306631799357049821265718399604774434,34387469458657462343204,2535588959633159713592530458149,177730839609255547163629095,6277850113386318331669339339161833594271160090469340173871,229723061982438738307536432,1881896164923742905151954245172,5983569055865004528529073747366566211729336955701021267512,227300783124642770018195003,45278745507201670121746995458557075629144690978416125074276367545098196540,1862048015355956666083925448256,2476107378319372179825831073348,6277796211742201540322300211310819128395495582853535618629,11419244814693821592944328088724374150831625801,1862067360679286979201206212172,309515561250812290309248590,930964861493596565605001497168629137781083881967736399,11419277493765071600002292843221486669621253714,2030448968458081464560428930645,158852969029199059879975741917513635415,309520136673901510871504476,29517817290953391625822,7181536936630191480219651630633155260740163168,137392573159365415312520490496597586887562333541989,1862084280032356804901777856106,139581792447172245314398615415157402949422311954031,5983515178337894952900320151911386714007003254843658622579,150546087824524928441186374416051691823435850733172,1862084285049006488624960001656,2900529283439941242,340173498085994990506127999123995651506792161029217559536296090971568320960125,3289498586860136940543327284179421480449238728537364375692904011552386,111949764227,309517774932090555475056262,9318303298032004517826274611688567368245989545871779190408,89161502595101695089577617448149887670670385206921,4100264154433472812660119131787,19797969153882713151606529731745422,89161324145539429629399108684224880961097024034450,285330698169505725337720469,3723985993964872083059496474265,9318303298032004517826274611688567368688279058076580861596,51428000979358704973949341259137512457530772400519414018889389,49016956322977796986149274462001576354997178333897784248129279,170160169955019124936543673270366164757,89161502595097702537811957824573392700881440233238,89161324145539429629488250039639928340503019280252,89161324145539429629488250039639928336098798753674,5983515176144527606646021753314039790913380372259395229584,3289472255573024878837154479435204041224686870943289752016180948654003,730417240819448593135208663010892311649185338087069659,4477444661390527253854167333307778580493809849960253117384468871207645436680581662227673332120742521591453695]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 175112283205616205515689009849617956054075536550521572590447903974013520652991365638387342924067286696849843215092034249308064730100239041334216706819288944502002044407819096678991775045297413574371219488413926932202372761175878493691472108055536225481602294543909850366239471180360338418914140210827925491655453495030436722393685115854486590349490710469180794834502601744732591740742301792581107201066799165015048331414656664230955768099375435445255914244198243445161236483449153455017065809247474356299143502412881949834056723069325851825727663436414783302303198025324494792087035548952504454814623333240045542203686130435646817383340667505586530034633766404286909737220972763694775278108643690004823739103997747472563288408130460471693854635535288288419799538588141025389847778650907357044712654447082840340681819159861409165094542438334423116539794403508596836674645917874287098348298315394769037849095892142740635300137457204349945495163621477280134671201356525783125646471963868553558334466867678864696385821693645485797206273155085205033147941370993221150336005933014096220610105650180567403332366615026873133564633100757231391481756119213432032188346378242696470850919974472511027000393638799450229215441374878990532614444046314006044516750735875815187855841470507079625647572932239170447141514563325677264048427127776941684216433556021870354023079818669106580137920745241559847329405356451810676703612783970003233636316370189996183822045577662374199411203112692504664639939420804718010066764359527762947588738428116282477580143148481187917889901599639242867721289221233142989713880077038676283043998713601163813148259436621168973896014872266236634438529459429550859541104038429557129680169601828136521398449157015182341703243689427255723333442127121097537116821353514406644687060254777101141806886091016144539205283427573518869638145349756839428705148206901973633619346402697232091847958051352293960799395249454229408664672926203206650531008470270084748409437711716512803709800738535831134299606647770979967215400644114418829593748235721100905653688774840117992936347199300305946235916691030062917223024664478055505626038012344924127754696092097917700515481164924699262199941243196312831065399100701488518475517824854394614066582666056782491620452530475505664087814465383504209479564680375738079512323327859736117584091577087673742532212211706172659321598644179674897915132874606990409895335178354115125641450366612553206066233800638276639709625785165724790723759689045757398049977887079380293805551489142102384039320351758616459474730329331149158273351191156788678912504161811228605031142012152645742176985891558354000319807071892362132587450662805688333970055322435813401258766808331852923563629758611407732073210077435769752769026872859066261631577147906268470362332226942615707097297684638434626712330373014724370920039457989615612684606061407575670789457961916784442049354174770748084398071829275287151206053797192959931003141142705865638348545679147658085502000899263890593789)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771009894666678893610679699134521,10883950701359793655943389897416983439465142375,34978954355660457269353,6277832144954081022843313785174984400357012893209421830263,766339125169228311974518975547560062868110032696662179,20771544752477517619692218925734069,10884054163820286137544300598537191692922935517,642521572183222312864880513917073539651810,2535596210824948373963807283428,309512757039433114537482506,309512757039222004277893387,2535588959632727137108580522252,730409567400259007524767140138663760472800517862349069,1328607263349584186516527014904092794181920,9244779436511348947555292360749444049354013621153892325676,345594737020416487194463807295117545332589880854183676737286567998908797966650,267190907484909716280072507,2786652446532648729802920727019833180669113226610101600097887010347696085613304131,158197117884052433775464976038967073092,241809959247613329320925509,15543159544302956881617419020848629097720665196419173626080785596545434673692164381013,252696047710892739140278614,3723878398533872699535383091544,6277850113386318331696588675681399370511672426584945351001,62073965498627810864603919151416217993560017834784833277942123,344689337977176516191102370606055399317192408465138431001155855285500265781621,3289472255571651649074729817041200016562814833709682893779400821234060,4169564617526765996315103549839,6155232501684809914174646266520689582492584429039421118871,49017446787413447230435949599306364903151059040941286737467805,1822441183670110169463532771742,49016956343937192591472727739981306157970677013437871903627694,1328607263349861487505833883616636547520945,2535530922338083682834225453511,91720111693215517910937164215989481274715862358520,35274390524226546751994,421298184022894537794429093929508508137110503105764096360632441342,241809959085463946694449663]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3817133019352942275273372024763315882248924276247368508093762385388373703090108284491337763408507873076413217059380187369766081092061384823893993543560934032420241719867229381140048063634716346000529615006717431157196209259159202739817483869223218838737430606905975429589987579908976375338677105912041578402492362957016354567265219248760592396320352828404006155520909844874101377428089868180124423951902789614427604076140557717767753879926998607179382316743620638080428363207050285637762271775776364117875109728604661542523435402819847604628136044359723339961677290365500818185116075621081177549755189381718227706013201686430233041858440064617330236297443725285227117545231248272373818188787657433577310491988540390365848248406378389951632292145101330492772835852685879155571701507992802949846598662882282817205615523202833650790119079303310360310679787800904154850274611250284515425310412907696432856020652404896556893692178552895220420501831812917296734431549875786937716564802810837032905019959990556960500229232138233587332632139434011602281772919400941618385254691298575504372256058040179120074754131900606700411460735631170202679573213331639522013697376559794508149731723418480674238748002372441954575696431259050380729671721667757078035053823270445370857438485919224371403028569064800129870626216325767675386963761406756529346115021801944690476961187759149951043885584161769138170987212582805216781374949277864385779577378548652792091325760234189931478725710451551637026703156378284582403698921419048369361389573042724823581937697131543043963202177356423924439466748929479676704510283501055791801584033805356777785093952854579845053473136380168604908035578368714913690321362159694862832637421862939467214231694472921971162902490488981080919418496556708754172522532594635638574152857325890482307861984889828399663561787174659929175491281978876899558560608020950376661014282814522534421177204792005653960082440407256509681531485024524979235275502688105864187917196310656853499110742274899948283839664041638982864395844628026176771001631843587003293084090788138218127031287038017853887141052023608314629187293785601282894222960160265214157149309138579906937469627747541048763679106961770762344734335890547074867476400106561285963453343083938237708732281260205290387007290690982539574052574213707382576398618930187408581417377247425068247098757546066541126256916116277223416680765007984110164218516861415920275912811061314825251678418432999363012098722308310146868071346506805022075817356894245498452011938094852801660285698409780112699961575493516607796345261547599368528795768598528661010705119195308914539868682776954244923636011100181436096920701956345552466036911305040456184380591712006479743367382648833442403657783635343019770214408065202486059245448187044931911160101485685735322407019059196544422363640007295520119934191796961223032093781955144742559399642944968501930912170667925571502067334420688700524835877703251238805129613)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [10393181843878579968837692528627242884194589188,2535530922336354256589333355015,3289472255572657079897480504130363218716515954086831222356354016369215,11196302696925722401237437506532608335070255714,921981010126281805785822582145177506830870598380313203,287752387290181766070131340,229721881805127176785484429,91720111693215517910937156962434419467348517739304,628633164561354510066015146439787438712454703883972583120480131893,511802340991548881073012334478215390064603858799622028940385606521,154865366161579200798224777933210770300,421298184022894505272181553994611990713712672556159673824661363614,104451703049725297764060596334552824995945871996652699392993582836868631345904032388415085685850921908,34346473696483479009280958824865707212464412938271292277802134780863470591]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 56687230213186810773774561415038874867037728884469971680815968242491400156147294761081751185195378176118492258600769951347440322703756414382755321314129408106363777162884091452636543211770931886496324829366188535084108631645883062782554743807796039380968579258774346274057314636359534643492230603516441122547908436242478637531735045948716291859175350020404977658326764691016575559733520411959930611741173807884839473202054090241123119551355304094767622250709544468781215782802328269083660369356821694192317488107085842344902026230690955438136743683495877540656403289201968203286415498283050941629291525384509683187767825867938646780390236315303084311722705393491527889173060467317748448187221184851875981913018480097450899137791253450224562752902671743165166985961342156013320481930924280297427372639188921305321843198923238588162137278445288653550775362108054766679714619395032307589858988879062395186434381212386772029783014903600958550662184735072453836262650184597414212018460442395770056985982960279934513812343142988944704265362242842737912554479813536133602622425688679328955546610900446733012927070489931341683324333135578753332209834289467511497008932296009036491698561760937115075454714903988103429869354380467793019183994838070021891445445486195719593512106030196746017946738531259748383553699808522698834968827394266710459849627686910806116040780980370340665399654922131844017453908661013679099641786987145483485286890626613606800461561159899810110190523850545178366067678601008226574083155343851013344891662884489930408331620046503135011466460252736524670759727881570803252913253353038227018939984485751132660428409224934690940369974909827594469075541161092613087517587691735110629927846447779586732838946009375130324487446536621901815562933969650941554293347543896246442148289396849324544852526736248903808159733438538897863877195556471649647735208188942213435192747996079008860507367939451701690542957396451234359559162226456591375780395421262157593362916158143590007407227812089780805483763067481813855457286587370687390930297784847126512498920659516500120259583974403207251357525794178370053747488785462805562364307683909219143344866443863624382933222228955686409830049388739669883550609696753542403842672887871688402950925102477622499776600813519784186631240066618536470457071467001156845528960486422574252715664965098314457532313283933400406737477152565809666442765541606568493388320519206657151954641357003151007680857834929800272305657076710582195578994898275806418553831119379243083365683573529861773591865771915727722403872373937485588076396331896374104078248133091087487259067557329575628348971343148627295672907505161661549204789363763331632930931835654509732927627961800008175698075144273861255660438597590444764388219839138939188231594453843206290655172514578495525573)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [156862534737866522274747699799616543807,3773421386808621145112662695052,401550120269893472333359185348701701229249933027051910398695333007,6155232501684809914174645535749750530354580921399213186310,262367748839148635733122361,649570619803360764019097428997460480694083300722728255,34536232504494134943041,2535486183817751905401205382467,34387469458659610221907,102820928868,50423664653801962816918700220927498781819481524014493903773032,112546510025180884495339670664344748970366133493099,6277832152261946353565175411496647696667250059364411530612,516737447955181674303297007454564885811482783351675531601275411912,49017471265432078660375373339327652054172195631116049749794299,49016956322977065031019576263584945605984247196934123352382975]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 945940657027162482157190607954568702439868082668543189478479779851980112276022395310066766281066840082030311092268011962129405555608958140461789481279812494647129796134224100832764554422764418038602746610315638308112982961601078231374716660305001085228977658589085733325307784477417464677314236120086008797882340671621208016840087058701793487383184869365194262560043640463784470592768588060067912644428145388263617736446836263236333438346170867250579958196359977143234854780841912499473240671907829928593129020976891509097561219377046243849556044805335248095525277661721373908045397236581559806994562589343866599614252321858303693293086248448617158505190641074423618630971750379915547282290738966553461189400143092365957586140888220969287285727688669152570305919281677646315389738687081040251711393853143805697947818390164117740274121343292195253165316415696248901048780057968793608876117183640888430447009786690776438781310146114665249865939060791744713570434552510725643536095164730572542497460084253508937303551136297574140226483695158996568878691439240421964065680986462184732425500658073882240223109297370977359719695380856224579869402336897754022067324867227579267570617161986435500015033507402491901348426907136931661805595739134558598804137958535087313101995675372376204007110916942124189138009719212135921381919506687115170074981923559980600571212468819402736503490512377601308723644179278362796414606874531448716861985375536430134942726103701670631623716252276509956908974649495320439079262498812486691886919288823815212021666700499532560738513444008671307133975396099263381406189204253913930830663262165512358400248385838080783190886199916718040534664134368803135043362400046481244154904247856306199912643406858516621898790396197910648711865918528837699188223243404336943677190821696236390593236198482834274978312073116585570646475468764262193091842036125895236230593533656935887703848592506186136977168727897675583783463851898340970836953076045965253711209314926858260057243573361029905808383421317178789028137168554930430541373437555795640477882324532640901175105167902277025116804042300062366374278846384140983815613919190433733287813840842339372976147403092061452020102354785639718976445610488852388060500010941864515770424434136284125433685447811967733440379700495033676089939848705501080771363173739088743657718824198682856433773702680289845958077093615243069589519777768358342676835031027713299492296963745592425589868956056948090301877427367399328572944437468380013231999619695686314933008649089906458386336430738468515038329144097713159263889131034635036138691573246435128145874557041856897438577687394275769887354544345539226582524227819198929844691128271594800498993471406147665183515519616693056989723822081252881741141225111627019480288820412137660191463348073099480493541)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [374782205260624452956708399,51428000931466392087890141583934088197296625242795901786676907,281703477538549664532291245,6277832144954081213404764359477666528174240695204948369070,89161324145539429629488250038312357262137953771202,208709727993247201168622592194142789318,2535530922338083682830466834154,51428000976364087762104803981350573482663625258193308332482288,421298183630551724587453948974401795831331090845670970925746380533,2307723356527212431188735057672,29046718226213709979128291342671705,89161324145562691281852020216329588006905998892893,222458880821304818114912095,2535523668783165995058103541692,51428000931463831739132429852278701625784644152605280071213055]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 59964427982424142882530490922917904044282925095957245788525760903088376035054781024611961056273772515469300348986482752471896232337404223227890741511817676668565854214900893865802264627764967484083419683930859535765399548457279335736339555467425400077840418196723222364421184957131631940707604875767131625964621592063148444849962162421525775533817653238201177326530010938865652106649663603227987104045756423295834141580565781013012084493764323511537723719529392665067143700778518689349145601406359051066165598952597492547976975964442948472017134036723908645043282242102277031962968049352744429053579713925308962848343140241704824882700805745187014517282074719984811035879590171696453038490855816515088845613801473466367603811063872770561269707015098378381577102882267380168317230939979208038352200726941937898468761894779176626237658769016875745472308712709842606790364428859734349446383579654072457863191384379391770591748464011251622619035232300194403740714232695704540312638740642305720329089637015917723869947618557804503179260929222060914801922881932507561452760287658615973468934006179844495531732800397543007537647073173257130891637291802420475680015956215409008298344545535788264285866185819335731845026006168980859484440586254133505056637166981783437128163428482410616742197077234705222720693275125053867328725696054281243198246019830221386818577913016541582478636962529445145827215358953839311065302865517275906995397933979488319599437663101713801436882025736957207651923313986143504524123477570629379411611473141665210238332917115574158135738975582450903786180428472208642763674254029103572752597126429430785313089246735134206501934993611156839143248751135691357625155685934565944715659740177022673836209656528196535266620163512648387780313792214800328067882307327704376173581057130336440974255007011882823420831685029084253224952933087086284604815323875127399147429077995429271365183576512323619178061204917337963345732213657536238381018090416531609890648731429235103969099098125482882105344441790346070869591971338599333120327858410950312857804526044512892903373307066635279397920092124293036971871156637791118259114448115375626778071779950050451750869589309430008197278933172960428367829725300249230953968194290304340270046772496631782423271805811271603864163869656311468244078606180554455697818409895644104047844889131976905818019321217848533156442316205448368988006873730254504732123588137053294961418073087593669400357775081699080980533915610387657607714584894630442650910879066444333899962893715545916014699777446892130029519892731446927302532206836002552063985554022948786566570990932462536015223446809610757496025610245778273571673914496616937285497688032175507132343958637594123206451366591275722463237784535359437349642886140886830818846720466949670894029352937785898921580589737300752462430011401704315854258796525)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [421299389471627016382533449272327373694970359700513387491890192392,6277832144954081213402770355194972748808121864245182619657,3451274724520010936903412037430988083822968581260781175213999979913226,302259497341679523966377995,158852968940057705940721918409940131857,34536232504485276049427,158861893953037905714242434320496484373,37044989691937402347552,241812468130890566233776161,262363025607921848188035157,2535523668782013073550811750487,766336931757122676261862481929012106844662832265322639,1881891320660634658920253513925,1328607263349584186516527086961686832111819,6277832144954081246093139231820294696768977096931799884002,50423664653801964690388205194290598992022351213165449707413753,2535586537648440792181858525434,6155232501684810142845727687910496685734441290859535032571,45278745507201670097221073551818940480949128586730093856624940617361678590,421299589701361401465745131944716597131153953151413552170612547874,170161549357012704612460995600067223845,20771366469766980655122606648746278,15543211442680087126630413877627445181873929583767483925998138689498816536618585710898,70000401261394869930487435266206647586055834364535176966213539377000399892817475993556126661843247425,2831105752076664350206101467822294850637651626359586802143788707936756842185515335,50423664653801964690388205194290598993231277032780078882120025,32616077573839368642906,1897364678061749755939348381665890462425064376875372067242434467256103950437212671]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 88891872158903402334043076333625748778744891970087017290082855604424079339003428778311296109399572210860268564935357328367611678048980711383367823521655058353684867194201664141267552680678043325169425827411059765820913222148039408481418022398339264392253849186340549954431041585342860404711293488071013027522755406324688444941252321828308397193477317857823227528529793952899576343862604699114068537847863018329012792389765867605553184692582337240762160458714410014380881976261137393356608579812369980335301527885936758390148227150383431383831124079134383302297261347675319566386943236071107174682799586794355957945030818199728722220945762877417401704531729969847905019638880000614041761728259740034650572596148995378981796876463847607883871181879835623583763112911259812322147283280748568168990955503938015728902356767596065975493723855343134092494017992267782881399068722330542841915810181011167032879699860924586025647266355794951221304605218582302756420553354524746577770505571040595891375173670082848214028153917614406505265419418815066501028322882455608114450486901702474084919884470245204558110929440883526344867926552974998672469573174727622654812125631889276659959836178609126708124164593367149416494134297437477696539917843825441664974897097547528895673923458574827903147451508169100124744303001262166432835796577738556619421251106506234774636414283010960221400052312145594900471297688120849739673927583574608606392045972584584982203451841994431943629633741657011756482445060230745666716058415749082410788689716451802529995432018899355528853315985502699764220219174750824731245923155787061926839445284326441688759148189602496574811375667058151347755875683109338139997773726710284835691914791080258691227955088091614342658740147687822541377151154044324678098416497348671652571179512003265038947786558434472599509836294730714873855959194323531967922562616354691104724406867100862163845677521757429854083357652285024210320978582260423790294732273974704592030709703070268594726070541113159497834375464059117649378236643534492689068912065055049882598559432535989331467784774996207326698411357866980575925696635030121038847214365100743396739403558515388689848162932148245730677074611476662516410003621222439319796381200798911820050919045104047979917740674374389492059162293732245979063808848090887211791454571051765654271155566926461906121190098319343387060599853731035135115733741762264241458918903937466337526170815070244610864137307229342215218521602607082012834090992456587426232322844178728942899827994972779615850342964319132609705995865928497230084384193780732085279462070349949015139737133949516451474971703418568435329190348629680130205257963692727207758783426597563172835938782533350478247591510422932570582305885531886306679586041539039110265420741623081248465988423074527869387713122233825201707727878746702397663124058946140762671339895802242823453448)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535588959632709263450243621382,2179001770810873717127442752043,751371154990821550643268304978170974915053953779393137,3109852876785516261938761753242,25013818642157141313875982523166705909277168842372084832273483009105443149619311436455,3050406367014830200567182582440,49017029906716309552189112491786120116440762256623867402281727,28272842538330411390652177248910472278275176067710053972880672276213556043,730409567400455011498802524251341833522822958159913904,302259497341679523966378930,730409567400455011498802524253760866618375057492042716,8544966783032095429369317204543624888839832563538650617935556570781446779393206075135472543097855]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 36893433614004698815234537417773666339181889964276166571962593113561850708395803719036416597224432062826647687271349056906462172258942502876894402398108480157392720893363466329854065281600680084805200272472592043065947549594750769085751421832790380878054064239185136703776271965227520857000991888542098462920796181263982367295517629959635606926110981739123941127521938014347629938666378806308095595859299318320416391850121120607112916893835490232178860771327582455474578805831296245617525860590007075980260066161054045546816013851467815001505785748055667302759997566492868174851563314202495768333204180593760275735774579372426689439183451473683269773610891219022143096443967881260611097918280378349138416379318871642043086810152445649615177038056558289312298164516188629657652331510834933341628580296925426661678221947369825544196985218469082800328637053096063725018194210218491164272424486254167492843211332155551676104644055624271704367121893538275182321321356949676113472385525843016106946545572907179532811563308768877927921599015371687744281750853069102717437308615002254059735703654630616678273932473218580227030799869038250107921325904782720074793225794919650653036827159625416768567960825112307757439115822010265804022635073826813533863191642084821582711448813485946435687217901969459255821846457665119176098214969796544648661925219574347816124043964122759852256079008741621139321835207152025787566258808220884588683867799848605102291508031112724823003279521230615947171178789798174025109485031568218354627214145954946829080495139451599538824751962646775878131469467150393123282918418625051156401067843105718820843116379922458823916890353858726804231804521949567677453942218542619503410301591038507202167657482547519057406267778753856949818253367043616577872421757997907306222971260664804622311031530316810143110051341532170805479068258473035036108435163352072141684451765274747166727563832141942236633799264536226711514258949863831136164504766763658926684694941433999347984809559709959548429912417734894234452758362018444744751853273246282758112781178797834006352919372960620148489678284075952289818398706738681388860197907363623664216201470292685953606810793272465710427784186567690404270112825308081546469154898231009313670429217767688406850634609906260455491773505638720398518655363171147489223994638704305283698532868049417847135198669176233605021447618821184024224558545342001184957010060863408595812787969219348502014453303677424046405765844979048039062049933628787592847309951316992119894428605544124958525631566489457706131510249783149435214045068158891867571010408057538399195896689324939885607484453955204215484339051521648078335480340349972141807481173075470199052788834527269833476975545590866808533657471297778347710444282621381781066314578853509842132051094990120030248)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [89161324145563355895849917511150126162452362978322,730409567400482260008264604196911751723798692214236184,4159633293247806316026236199961,19797790918322940708196936005346347,51428148128868028352033365521702021945591149815537951138800684,1393951446197462656250381448513822449886291,34125685213256464651624128471866434655036237834810869900903452474489070765,766336931757089991871347811457606136213298705211483361,49016956322962815300711053059523268861520421057345012682876308,89161324145539429629438716713620962693330938783127,54446645672879160989837279247840394969135397299613,730417240640999058788647850437788293634357208093189555,70000167613368384000497631213169038649462523844076545850141006602431853913125113004328905299825944005,5983515176144527454198190522095521630608895294635055670765,70000167613368384000230844428216723426160776930002630009824121832219992241837226315308015235372049919]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 14846411534229852934466104509108015046160215124428263504747522862290048046563580680172406560568731687949656658610295420183184015645977133269926136944168769461916346169451833922459386501930010599925196266466252951080830270843202345216518182166089016264680940217573965034261010336407292053217326935922228513322041437595327829662033747950647820060171199414450028823345885116978858045204149713353624923843963941590703722067424041508292467256849352469462318434779872736704531321791068852163457069316913670237370024347197981102079542177809138401302533825274906948180640871610503768270235833200041106241643055390684156620470926979513415495631932741477541713855067300944396961468679540055415435240418840349263464284956671666726531801311829350645450926742843811325563229408119832321127806365928923937525627504392213261205350167387408146041362638801579381680697422899395047348714768222720661624281634133433333258108723081984214074765793225261914737340838122202617815701865917739406200807796081310129881729187199696599838969959133342526186029809187480464336956182387584890936154919518714101722629119421364273191871491497067237588470316542331228325365250483227263152134856748228625316817726830695417559768816533404788665910913960905465192554977068511095736983692593241571902004635425063577422915295941411728848371859591001158208572148237783103003909699297956525633165800138597967664263001642610806785818819083981003245864966025985320788078398631918494091116745947967706376769445321520536429499938779257089114604460464231567744713605371375050864798904704636052545122355742674940795288257746840816955802537959759080262908451875072907100747971039743495885219309273389493691799127543861721902430542579141877103334912244084056781091096034519619405167968113118158455214940481941988965724234255127877672337962318493277527825989041634909335924433534526765754736286979891748822317869962039779450449973904409553444273379261520312245758115616956900423956472939087993328426031466504861070066906860534632804431150171974361272276733174432249265874803104151158200935989598160637080217188755688280238010168545293841249888261551703991046732875670476635514413190624983718714117632392787353475286137745759786953876900009576509953380575341381767356898077257033680915854144282715330442684176411555401987594667171319308043791489841387424895942459057964445857754243816588942764288426990366158374762204829284490688589147955167237858548551177442341970193633418929171651330184482209563460011449287521424924434183470958859752514992570129423708078228101197546535407686057621654777921095409946605991958378784678398318043458883041240449419644636687851109870292339166960693345520927633708975040658368275939387923140873491771382664427758421283794995514486631529397406474951583973027703709597962997439320238178428140438738488210563721747929787845417230447749825053260)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20771168360670493974001020767725090,1328607263349584186515788983011557826783059,28272842531748393161244619825560259836906889151492788913217496586260473687,144231542195280531001880487384172193626,2476175091301586310111392458587,628631757853023670918498971461063785071595393342309044095057389409,20284826347942595052434719654176610,6130712573030955915667476264820362520239670159926516148068,730409567400259007524524226638339667557470025630508906,30507051718885703715301507660015469,340167534977125033778670073366188804667799044402390303673397698256054191548272,49017078946573615387163076314268958112910876541230484883924861,730409567400259007524037448807852027827607452924143488,285341175325743610146023299,25151386377154547522457341328353156,401546906197711382943692588285068479763614550574520147994387310470,730409567400482253363503848960218358024608342445287303,41634785238560982245588148599582402219497196472879459238589542247615588246,28272842508710927624413267385306660056289251083613437074623939957786306464,3289472255572117542692969053787918129163512386292478065317243673012142,2476057800112021802302894401471,49016956322962815300743726149734161866457553691531468105213903,49016956322962815300743726149734013324533171804415744273180625,730416875265589716095087554817598220043200539237705683,89161502595097705782997494414301581325403033593813,222464046450125795955009494,131787672507960654454941655,7552889396542091115536586813427531726466631771178323044317,2198811227815303293541936949215,49017054426644963138611345717495341333951831444681576695097343]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 40650687604609660259169343280284052168235036276630008621247428867014688904058637240190713369846009025218392444793243416116508898837748102233251585222029266152658763473964610560684931061907273636186572637906514789966732469252860413405708805048204817017419712110863116753549055188063380486304169685604763322062860809175681787473019119348988491092172608105298434854375826861363284498207123961500805165611480554451662077614411683201840360484339067538398413387656330233709430667848803009810684677623881124474815961948317753767110687715993232089987359889737282447198842460907365288730852077153365358792425043212738122151650558820718434020515577680956790944384115458254291474801109043938963786434882251200432004545190706740030029959502881815726340380170526929638655551641301436925257870258013282962601576051492256093988797991360691831125284609048815389220530353851954894312327347535132515253596629388825033528828187698577784277124973365886682828143369556984694320479843299174735542477264102680253913854039352258965418101709803228403474282982369606830431517089860375312591462419529971026841886518339409943842646121343225539070483762029521085458586986624696942723201840847918112579301687053427453383574934755948526346634141555949685077647257215408583809977772331850518257129134930740140122730736706081821692140533676731710893276748986651513570421503581883032850169317273635247403994783450781642442003326070058621213749700739085931214540167335614279684488038976840847655237280626653116735779928468887784361894263439329029987283803536281362550855349836068820513453146745467483814482152451136263271151848418763183139947714120417788996877074175262474106652931514358115141454508923016553404899022369829291417395626212376598992338284284058539338189359892865576106562015842252189119764882761907876789563827204551427779038745630451270573109815459600631567490771125684477228852196792504684543228024114640951038360376980531142941373880431250941054101027294645996428143143679882442886488356747256305105353445586757231439364237494503779151326756662743285370840790915483704094119297373613678809547889563529388403113427309584795230787528105458488493265565892532817068998475160878527136167865012411658939278145154294625567718998974041407978705591748068970460493484837264620992408514435270512368760600708389249713949626868826283445755112344305661892064807530331866480511638612199379608992086756526119280101999563369006517661184174748914716388479472113166858396510172535821122339655717008913361947607061218193695239009605327748273727997155936869379078883968872534807799957805914109315910378418984204640784333829977365041815324256529039826751115789518258601779095695208841545025871582982577468124563870961219519921632821134258979205679823205165151900538090349610674048140751774281474764486348182799790276860321296162002014540001422265637665201659072629176682032025992895540099651509)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [5983527151690058976881267787780193030682949884438792529934,6155232501684810110178620463579660162239258131990995429395,3070322220855733392577748822036,89162171617453662999765955119260439115590701836310,19797998984141775146671888057919513,730409567400259007524443146532033742486672944011307035,281703477394408096768485405,345608541402831093063511745432901197030328602006623538337934347389556713482279,5661990347007832068263016860878741063718087687478041547040691982329904,1676988607523698393455331857067281700612149,139581613736316991288566940601683959505286310291518,89161324145565349737843597303401200739877724776535,1822460527073231583512345078005,16414742387655807838085023781487011831444695411,730409567400449566980931818951315981944822076537727429,3289472255572608037047017442346094954137108253454885258047673978481109,730409567400482257349808612630707372806123497756453336,16414785903916173145128401536231366474374867419,121360105672231993901550939515723089277778656981154308731114607712649433356556305240582625,26947356717642970309220186295781472495953907757628269271610684997389674986,25560134971689546319649251445625570155124517301423778657560349357642281266990589831668,51109002596555735870285605534642195711859015798720386900951762889793713471852245292253004169861818126524079827455]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1613077049723754751313792834419362439867365913280531052190720715771865049923727862905327010054375415920061279776495851189620145649040147451070997076815785712627275576201615794048508628151998582451320993525798090217176135214858725350073792816058508339466816311881735647109723937961849184740334546620099338742517511108753954920830892920786625327275769295437011187561047961971173646397012611563968841299796212126631027215250352591008009671886294821626963803638321584977180873638794283315043182239543076843823811611206609190689759169072168157561519200494838019072805576059465656079465076343337649084623351443008057564565504155299110431492041351769711061498498563766792759280623636957684073925950287132683739422926021495355513803233003809807284925365421426730422708309246753354790612448114967186130373232154548991796534362392518704356545315252122056115594810063348835933954055116884303129782153078980901660805178234009889927111256574246623333410539921464342710252627911281228013948554687715726596238880809312633740938803285616779657492916961246204865531152131283759563913035337448029214103723777144703027106575561947294141762903240690890757415028806723822489385554728238931398374599323314628396696215837552598588353331232225457013853471049797333815014028162775958214980477810894903234587586159397904557483139178886010398751857554896168453856778527187461081959902766873657910571362318190232627377563726878369122418281721895881585760614331469933509497920185508074017766746061948180227187869384488291030843442371231649034036815464344264663572978330147858145358428189626871696956849539967705362801690768106075588015860395635218167474568215068961982756943789543182822581420423596069057875216662944392521131857930032704354535877908355452025041509109512474540762278957286655372294571892916264469885136853500649789869690592945183680174377705796227892242105109312712836736272532731973248528570338737898135994924627198992638788578545453900709056053582537469321494433975192981252958526655416987923690259544137803470633684275669238618024178154002530045458932816320370687264947621342175534655149903773884598599040736335761804569315114288237676517838134862075022953502902482509055154230672679884893170884018519497842603637694989305378385287595827666297638258773143010897499111868216428874430814858490783839071772868004003973395291557344732069955127072510594971545620392413981957502662751196310146820838309029171086735556742014044049670752003453021671725754059751354326389423040970730080426380023968290098132820730887521982590290266375023586910666461644396563335702628668477753291624184572127252903210923486674343850100766034038181945383100206443617634228653106791321815291789979573022424357006644946868578795581753876424193709148110458528389509460059640398146866110074479301461641112886454712210092131338276674268107839299063247505783006210458449615198)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [6277850113386318331669339339300540907257930029859664194114,15543159560587103150759470892820495365984449752526467040062498673120692765869105637959,20771247559810670703081429056580170,1897358344798230365082943224221251875730523651431453496101377461671247239223077456,6277850113386318331669339339300540907258020117249669360210,51428000931463832586587983279861103669660395626856316920556116,25475964284228668315065507451955797,730409567400259007522576857781333408027364712728390233,49016956322977795781838236396428708337117557584669235202648668,1328607263349584186515788118296237968353885,302259201455001486794648232,89161324145539429629468441790086137136417480796862,766336931757089995861303537629116299583104355905989328,3383874853633603113371997664832288182109047594044878683787862291147478,89161324145539429629468436945970530879744787770279,10883950701359793655932508384304715871405632424,730409567400259007524362046592089344358121603651759086,730409567400259007524605475115366545720280054183652339,9024387428847189767852870914490957914391963943150045654005,1709659700647402259153704159668426920422394,71514726541574087619203527384969711837898695033453723159260156,730409567400449566980931789235922582606325723165518846,1017761982233286559659359252892755093698331786183601151]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1801385841933629916144576417097064400539979680918249522347472274830378433847569101173859654489298270825453523937009711591493254363667174698813468884988586023222795562969449847811742596854884919217387016776479856576685486224684910131868040446598116482125253272481604392440664506404402261350237341884326887296307290267948370645523694560233383401991145589456920810445629500994917052728464040214405164760609964998622861695824328968824081687046501415500862517534992382465385645341726986092475997814479273921921676132065443495461370211634472498931389681837507104860105675435769832809386259436674473694384973072397833431502220998533339542256250929158586376655244901460130206456043912827458483997658899145719557028891328388416607122752490870816930485624050940941811142307387942155729627859402164071962284615280186210312787163578286390036023240027215754401484523990367458203664042847910186419078496887990895366426350206353673155731324777228281306028616927657165138870130980347262656934295224748613859833714535708533189723564596869102036757590558548704665823504686377206303505919509675794901621440498762014671980274397831566367620473668675297277281251403741267397653232054838200470620892736231726621816173270194683768885931968492715917737302759118382678301791492259435380668251698521277509746362930888934020178790645295729174711161950918627643992174289967555603306420661933264679589153839015078998769492347761896294879965944226352424528337550841658458981239539411375377842150313105170797707489508691496838442282740618586838702216646949738820842762928256483480966720905603670336396522969080166672825113713583229643733827230556719116660314600020248762645653888211127886923369138673017851693905837134260866221910299186451659111550975450090185622142070252226749924943601595022349233449469909357741023578242397198218186540763421970646380370651630841904074308837409045186879097681476399921920462870110378069642413117997440516566947463547763116340172828235361458212969794693582000025613220050870701883285393195096759891527764326017089969634784269294742387399574631086871917087024278766572734454197970759676193294671596978604441357004729387545605727764001913244973076368453423730106612633817050930464428726631740042177916396785180723411248570269791997077038738830642487140473079509162607607369254233134831798108056798328847542146743869205438282654337627193122268995157794878830452447418634126353848307024797514667302835309631172457867097665626008902375725159855205276158548087167117985008000417414435320794336647481463919114210101191323896457125350888044035732001296607671862811362688290050540453591422138562470673637744549476920755677343704904332456739708934033148951457115016350689308600420143788979126963773598926505916570193269466203496432531077815938516103145493404090102136552224947173985947149519189536249968344948502160953200)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2832579700150223467455416331315,75109252228188723651690083224048462906,766336931757089994529803803027437882002883029804936327,766336932381554430852242638885598331295330625278340363,1328607263349584186516231921042108969807143,29856974723800044570458011854957865,35274102256442298297643,103893626203,1328607263349584186515789145141144412122490,1328607263349584186515788694781181675072958,1328607263349584186515788118298439139093955,28272923431338265975215618123124974608506252938866715596335315572463922687]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 438430950206318065279611892882729459156979363336633426521158287450174484181246073138894790064114410852167998422692713683696759354006302980024871491186076640070154424586750371536499741458145486387493326838531216461193418741155482266547137451988394324236156088576085324712842097797242344677923945374993922257513810445938389130652046295221929062701216795151212913379156660665821874848578907360195455915883827765905228930720372344801117640676274024519858677124587507928939610255705444684917883162603670713713018870586437796347223594376718926486953803499197315619032093138885931642829793882118108579448933887576182163625557020751841162288637568998216368084946421574981111337116101422275061741846804549821241684474069128311478144346180052408238842145310091586351529393151099027539168685340091908143011441822161493527363856370900851036322327926025938956518335074303448751267392763780295500277657645119805804367858299894129264104771712012883212235306529831614696384221953171531982890243863746543050608355053372069902556966994110136905239546179559036999214887901919256851002468403168584865435929806699596360081479608856816352085363790778198674109844426502520765430679279499190430167012178225751437705908636667210511067650846316012028661778105694058516901934902045964024291471934958361952295510210031023803581154582775416076439379112829489929705722257665607070721214682425694569602942944813142553218356630290784963537069438383508968842223214262691394650710897508580315895487537867297843893982640829912097607566165156960669484236408164520397807845818481828089201669458701882782489191599290163221661442344848029589790069119118012046598237304304694600846066990982104830354972577745987601577872029876924264491749595781741664014349317023859629816829137798722015874773082184889289365575812723964541590173276395300680778566787694845603805634085038630661271181392281861527896133545615290502668865605379342721685320097621341862842441690435181804966341918458398768253388607700971048064286126079058654603221217733484069328632905037099944844169492713858394390469769230896087144983345078861188340144378120799531874630163848299759628867114827518668103347588121847192988530897344812557167182143829486297471452001440081909548628880982749131725989591177373145970035775191839461742706146353241745389929067553937579560772783697234390250133859913710928578651674778799546514703776933833165676242706243335043024778009584298625609372133762721725366870316251671535198983813143156993557019741309398284565029578815438580907303671445958865583910387054808691041676777673381158391204522939795388868284347204541279422092311452143255236834267330951284750703007272473877996649270076099134930080282922896068575549930260615458029432497002355999504211007732525754448440549794612067781269286938511630251320854775846634225539981042737779957197040164902628922927321009549)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [162183503826853538393040541784208207368,162183503826853538391959671276569521673,162183503826853538393130613776755617290,4610552428596091502542432573086202313950815962320557836049705945755171,302253149427737035877084708,3289487066721101305829602631070619531387645332701483683699477579722299,286549955481165002611781180,9342823226685858739560008082953649693652733751182144466506,1328607263349584186515346351225781344955987,1328607263349584186516231903027710460325460,10883950701359793655904699548174314089887985237,8631745295724086309281732628199392599970283730942487850582,138853539497137137023005994034135166787861122805339,1328607263349584186514755767185046487592540,10883950701359793655919207838222983797293346397,10883950701359793655924044722759619967657602654,1328607263349584186515640544356844578958944,10883950701359793655904699548030198901812129378,10883950701359793655904699548282400480944877155,9024064154185753857021470765382562054886413829538573086308,9024064154185753857021470765382562054886702084105322786405,7356709005723666779127588793739205156434234797104265326182,9024064154185753857021470765382562051344638967386339176039,9024064154185753857021470765362750175012794424471254363752,8631745295724086309281732628199387763086413651708377722473,8631745295724086309281732628199392598789692110225076547178,8631745295724086309281732628179580722457847567309991734892,162183503826853538392914440994641833581,1328607263349584186514755478954670335880814,10883950701359793655919208723666699335351823983,10883950701359793655919208724333256271605952112,10883950701359793655924044722867706358714494577,16949894958146623171753659314652236897359654517,138853539497137137023005994034134878557484971093624,921981010126281805785822344397824640772226589312052858,1143474506267054804845427445722460899777034249074273916,138853539497137137023005994033692318829302527192703,138853539513476012496121960499535630608840130457221,138853539497137137023005994034134608341507328863880,9318303304974494439188160847440989815719577030575845699213,766336931757089995860978910134304315357476415677034126,112546510025180884495339659784012372438703561141903,41524357297012333224935311690208583427440470890087372892952161188343344785,5082371244941526153025897045847461208434647039257356047573495892045458,3451274720301626907277010178870441900834569186969159025434530497326739,401546906197816144112699310421161697558026763939738624450112679597,921983568913829481877024757498477993881263319813090990,5149751360331970016925512580963852350798576469125848030390815388757679,16994496448543684418036724257295081537058795196,766336931757089968608802833391595854550178104393756349,6277832146415939804241563738681908372886370286378228281022,421298183630551722395201492974059734221535234579290182900691922626,10883950701359793655928880868669864260838256324,89161324145566681805406465100138216531847765978821,89161324145566681805564921425166745207034853879494,89161324145566680345072973637217946007645673385671,28042365964653166325448,1125515574147532669786540507076920443321883379043823306,1125515574147532669786540507076918081706278787807604427,1143474506267054804845427445722458538593792814251667148,112546510025180884495339596918689106807472708808397,112546510025180884495339596918246330875719677800143,112546510025180884495339596918689106776684235484881,302259497017435767850233554,1125515574147532669786540507070875666217494487080267476,1125515574147532669786540507076920442889520222630211285,112546510025180884495339596918689106807470561062615,1143474506267054804845427445722460900317470602405244632,1143474506267054804845427445712787132036875780854017754,939939942245803940844708857189573289127825824375729884,939939942245803940844708857189573289127825828133891805,1143474506267054804845427445716415237661292975465852639,1143474506267054804845427445697070063364217473847946976,1143474506267054804845427445716409482114992598680497890,730409567400585707177036565277137161267643174817263331,302253149427737036414414564,91720111693215517910937164224401214586725927382758,186196270744732635642621671,1125515574147532669786540507051530491920418985462361832,1125515574147532669786540507058786112873443015980379882,766336931757089968608802972098908841410204884722937579,34681896691124915367660,8729825010339503196216667730462081033346400249781492281069,8729825010339503196216667730462081033346328167993635139310,939939942245803968758659850019202468776182603324485360,939939942245803940844708857189573289127814833017614065,9367343155339712961293741635358403317750869369113317109491,939939942245803940844708857189573289127819231869431540,374782205314667648484765429,413466503845205005954576118,5983572049020357809440839582188171018569377371091754708727,372364058473490014717538040,222464046450125795955011321,222460947144871453495029498,222460946856641077342793472,9220223585243821821595066423980575630692108349410710023938,5983560076398944571457570106818419875302743402783309721347,939939942245803940844709481113770940598707039377452805,9220223588897575914922323719390741634320415359915709591303,5983515178337895170688345897746202666053015262093844049672,7577388366531715193433095599538111330704423408166308310793,3545741970973353268924210736906,2535552683002224381966991683339,49016956322962815300711051065680908747849911391127739246210829,5983530144845412034565805214025274159168098769517530738446,5983515176143769245196324943900388949899825806946190913295,3070237592653150582284733640464,2535552680640950998165506453265,18904463642770898426850956665155346,49016956322962815300613041765475628052040007860286389836738324,76737275128542930139981397702751304069733279612333812951707413,61873098219147268530155164173740777820974272689430778958573335,51428000931463833300195494748296328605556199729176915198504728,1393952112677739366869100441164483960565529,3451274723113817524565993631049836405872422984871882056457231275028250,4165733058258845782668960995100883136600627879926306266037745087311643,1328607263349861511684646919033666816339741,1143474506267054804845427445697066669001158527590231839,139584290315802591889572487124943298214025654857506,6277832146415939804250871660987410213007639935001021017893,875220383133478,884016476155687,892812569177896,58736342854866250919721,59326638665224956571434,3951620676003615913322891603756,3991254102435333423181805809454,3832797777406804747994717908784,57998473091917868855090,58293620997097221680947,4090301396164705704361229643573,4129915477421837873158001618743,4169529558678970041954773593913,730409567400449566980931571290772428189996552031203131,302259496602893468249780028,5983515176142921789641567808914670972593960618173360140094,89161324145566681805396559152970283152419962384191,5983515176142921789637578826734212197914078909960551296832,63078301752341511236811621122462331035183115185226800232820547,4233113173648848159145663678446249163127281901221333757465835221184326,5068871523343772231603228093380436935805703295252555352063938453729097,618758730901454229360542259713849885222143472769746161505739370317,34346541096353762692822050524684663328249323058811376709067472576361426768,231611126074002730112663967800445785611633529057179398221750632130078065979218,5983515176144482999711106821302995675859327944394439290708,8631745295724086374617280361526996210530413490326276566869,93546988739879150777799424676678452218975421886295,76536407873010554794475586215475168651988588207988338770997093,9342823226685858739560008082953689588942704837889797025640,138853539497137137023005994031330847357491552874403,49016956322962815300743723491034543696894445171924592707399620,510168285867793020336570601768917071956540671341150141704563486690,10883950701362714342755117325992739182306291708,5983515176142921789641567808756167498720489120909996486655]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1193305370852257199569456519523481749599328864148860947186327885333000473472834508064863583401802039180077924420811876078741422529279317128748208267460293778086805086729632942467008486153218555712487908181590117157287400421292807857442544856733260067356497375531895778620439795601847853514502253946312991838556571472848642161258123450643457329230652053277357204463264116506589112755655339331953213057152742272766304435009629350183205632754575521613803202296586005967297259212593299754214028424326525324146792290539627202990529544718624409631130563828592492719073272253774604359347833520727708080831924666278920736874932432650030375972908300078366206410849888805257369499309842597962736960985997965811023823562862446023094126744490460043049484619923960776728565451329049758027717732246659410230188327677419628423479231993823115026377640133475907956029055081887516061203810199287683539119193933693724100316825359683341288384509208103964069410351411395324313804999649949734198764553986206558951944124176869542708293911551902115792889102591051235137993260233839912268156081562234586809514188532285009991503489625272765738082437135368126881785912439081846458878189138171347814400139738120516984321346222606678792187925238152379003298989041425127717900800191841784396376195681947571861493737493378941983220655839944669863824707590848305627719801632594718545353118186548188753840705057203106798151381195477993104015168801177098540873032443476059703090495980652068189064719967818358245826551788977807968340890612996656012378936147103930639917035697035181001527499361385535282943039136715506736131528878814055439836467142700696882840870154309679581049970122457898684635806309311236792284336545596660792502716217813495821243034218553532811556966043929565013594730784194250463063970248872306126875933353231043559642683446790575621004912109948197847198163652740189052775692642666298379260767815520760949331588938261473833830942540143311786185199449547877811876086774309478351637872210044117852700417839790738877456028735039333990027966299860135154472023667171797020773691441893534232279764708261921348682801815830814254547914393277257824466749814789368695335239191011389867206707034970591108239852461261839199853559044102536291930939827473280220649447641296038298204446529096533010565781531682702345256802323767324772403342778386254651455652457342899777018099805692485519756560264715675893774235587843225562762969350444663204611300934208333149301519230940576176770650671373155279705558148431352232292718885029162110430669159341702980524253156687392336318924832557316124557422330662207675098789997963895108696799786834799369488277970971536085449696195557861522330773578149578761003112154494938106394264517534195254758366134144926451437765159761873941084573212195578705702800386091809437989361289787243595466248966043943600746832795895877080518865935467907864751799526985160043885180376934577257153421655888032807819218211375760496689820756558664464716392644566792594877561142635892208313114519392383153654243078631577639792698270520797615589901065933839417971803734787787794013782651527202537898940450460584592981424488946980358479133617897963862454855088481807220065562282859083637138399457967889335375912564416828867946679449759422824291790871712984810898218044775590278164610708676959937561318106858043672093462629960008780612298098708379504160547828830245912976179721706016445755453929025434259799343966838575306458536824089056293905212923669)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [138853539497137137023005994031920764841290156109940,1137488195560547449754117536235755458387347286260609142,1328607263349584186516231434653349213794507,223676071737152937450467570,1328607263349940715668348742453572039241977,766336931757089994531750914349388442543754544499552614,2416739460830547430605557756263,1328607263349584186515345990937811155317165,730409567400259007522170991709396346622499875609014728,42188219132352774107301925108233603652926250971591625879294352767543275999,10883950701362957731670356718224749512786604517,10883950701363120377186903419558144947736441321,492049486349536278962827758,40640933764623141060125704007717700035124657866261499714617129200297865715,40640933764623141060125714238318380665792819989670135695309246220267844089,343786037765815849061445080236315891848416922296639282745095984788422672675327]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 84039277606720133342006911088466285432126618357295678260858757186011485323541281923943777605637287014218992057053038024149835311146664169579216495591550732028201331294637381006116173241271204457602634910908706339779132533931363830145323138169619003673665309741857667081535820538338965996231806053025708814370253398592060560513209840129068827867414017494148897682495210507247175916184540166056895782537128207359666106905218046816395459507223426637289919997222541512793906493948907452579781449749599950157981088988927731981564324146600672165617821592793452338335345437933311904611868130535569256922998849037194223626323467107943183057813524371227925799368767021691563196023821916911427986567632106458857754039356778267444684847407459365365012455529292804555404601754786906849168120854671795490391845349969949950196023407650951597935254894956734695315449599624656453229672112969899719021022867182562315879265292836682355637044408595443948534225947380111855103392131645866456036651596711761404443543752444088378938750668565609795394607520106091558749069931499376884627906300998251714730890357855362743083373860900878726817465931901345031916390598358374617780130218602620502087193064950590990675200945246231333208512599015148565020123402349877110043472164793427329133545212462394979396875002424834887939902357311510700887934731966955617848732309653875180059935090467224176336483075974429267963380888283238964144440969429865556669298952080101458102125779434377172180046575811874843239434922771737853565785513982942112089670063796537936377067742965600917314991960946653163192316037041797046451046306772621230142551384793594223672074214330597024555884431968703597364447642906750479904925364763966898605315075467529332729656010268326312630249576801800600153743574302309496377465947386932430568276138308975330237104341435316926188572821515464334390677786325967662810516331355724059332269176152828674301085111669896324128784297532252228536558778962074681884528086869865661205359839275513842686040278141402360530354915201525285025070891682218936857669574337408858097133092939014391407455842773455412685009520088128798164790903507041665140167992848292463105045646885228613230534270498002183703574212176571342408672700244215888737964073839823909873278363078533822617196003088867116827420529130974095938615515047084001066936366035203812435821222651389252120059687919709987321205135825001432105823046718647405370315898588338973824216970753057690064318320127768004553841155173755863179823789142041689669157991407529891378357561470117728769504153106048207489307541019607621777870463599785313016035971401160393534554073193341272222208262125622913255493365698625189043709647440468952966289719461867747850056159042030183871971460935546132976613799694029996561472882256293416090585530301090798111723932969886670852477633532096043288392926308786178168759769194757519653200450945416696952227854526)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [162183503826853538392554153024452195005,730409567400449566980931809001856486498409570733290178,730409567400449566980931809021199299612243637528588995,20284727257123847419544352668971716,730409567400482260009157050054317166183337203136885452,1393954771863937306192054685680561054315223,42076335202290849946640884986320776168437585885636149878007692081878692581,730409567400259007524523949296243487395898854256407272,766336931757089968608802972098908841500281277195907825,730409567400259007524605445424153876311305333974659826,5983515176144750652209632154670719739179012903569128846069,730409567400449566980931808975258642709332040184918775,626986253295702464876344002275843353631019786594854666601633837824,9367343155339712961293741635358391228492727266017098494721,49016956322962815300743723488519435745344294565226067232977668,1236262322217919169316342988381952276128950094362735365,89161324145562691281851952508513867461302823056135,5983515176144482852707793460561978435420514119183825269512,939939942245803940844708857189573289127819229185078032,939939942245803940844708857189573289127784042933646098,766336931757090005166061658459212216332162842791670552,295012141214585055775716121,2535567194835038740928753791770,10421700087455444495844282848039823523671713041471469679387,89161324145579309552486154272206473782613217538846,730414683013133705782274454034313438857525944159990562,41524357297012333224989198352283146432565022162499343671541546942309757738,345608541402831094871513387236704549737696247876159206107799471930539072451371,730409567400259007524605445422944802917744712193307571,46383024922688160303210634124006409129968511563126363681052283610042627004,89161324145539429629458534642699517561129053090755,421298184071934392909795878435780039677315620321909871954736608198,730409567400259007524118578446261911692442817360983021,3289501876262117301455381900979227506177562852023752041264142403662847]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 3183732157051694714036894796590574885933366576526986647055690510193737202924605328873836923620030246863604177381798339939481988806895732725885555612492091504037568804920975279934314743137449065600093897925339322211169820020569041030095208889484804757413053154143105954453192697186045590112371951925023972215362673866060318425633189892199231701852912391831000221854956827081337159178675055950164712782102406673128746634550969346868434788358288396385464474143707300738472793120857039445973280107071244281303903090519797111686588782081615268884505329353957873839059074560994494344703119798341811743226304652043807258352375484934856140579827434153460513763704824870477331572515976807500177875452441966774163750533536631526111663316750779212461085295146771428994050833084830088979451256286603978195937679128090563851445895171777157697732570691564024116562031043853822020949899965406716553133698020946496801805165202080295065273254362724694018342081627916614515444213007012722910594736889479113524452098319180774086711300867301050232090952697954340720177377516010266801620271813728146681812641149502710126541971426666668885134100142031802728389982662840976683482750810930175900085758327683769504296060814746777684369954715047644540047482520422381103640563996821388198174673495422842539043796027380992544187200648409292090780880715159372386258398187664227105079928523111498884483892730980494825365259347249838568387326463746621745233088632786500027078104486956154228145772242834635752236973499069107463479670411495762746288852289041082327821837990222638447221994029583941055216023796679511352819457243842196923016860908373184943378283882290260629990548044225724803784853042935266798766492526555570599640829557050063652609468700236071672839088153209663461290239521555495013725390302452663094096040575783940755524632376588320068474848585903813004378761511747081700160850716304782629722930184167082637639559014799790553857410681477397314717842437581680792754046020529766748992096801716443713882950821825427280633472270344565778330390564926420009238027408924184456774848894878736806412668376546755235562767948689196908564118777821193481314890663279100529217847488523942329241102104197317550321788383188877732329178316307871861072555402946622548721739514023856420517631989411602059151650339553810070341303785854452569518148533637302938428620222585528070416253053147215249664983570079508553744009759793193788243361353665067994881708660217543602521278123979489752419610279404343384818605579298281770698047799808820685837008117672336543276623575111508150741634943823614820737986872864421532212929773539692454417318671155441102249825504933947832595512302935881701946644279738861467380694557052772183820428488852635088931254429372397945019052411563922262897379254619926297642191693179560735405677920440438718186994551269382511782925997899294109964868650525402652976156416879346323948289851476208)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [89161324145539429629210877717215277486397750932493,401546906197816144112699343100232298201146731997846700363988497518,766336931757089991872645885672239843120431324998825073,49016956322975603529382243364796507285830996468876361574806646,730409567400259007524199628857727947533869084325082248,10883950701359793655933716571371851030117381321,13738587649558213439372509389488416358333838557,5983569060980617207241301959835450524685142247200498021609,10883950701359793655933716571371857627187148241,89161324145539429629468438161979918224280846759382,730409567400585707177036565260205115486685133370455522,51428172648789373627316852628612358068112648730247917103642092,89161324145566681805396559149723476049256789210605,9220223583416587630891339833914706310561972952079434413556,842214023426740987565911291447020015493220582499049720624968438010484615876513077733063288569978835334655]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 2118235136174284657284433585139190718750420234285117576489731693061880550196495609295050923428913443674519513998496071573269624389894775494328782449235041864610242735928738806962732127476529630043927708687977174268228270085566066279229761361669103526211415661379577820811750754723884668191580976023501436469193735236313775655191039797915219415319811354736744644267489749857754121946605787966685358584731931494971864567181223416418813995308028351698216132873699850486621470415930726751141311233822471316839116280522548170055338454249568152721808145409745438962519892069990370234464108081759516173126114730482107725865066772200328997869621190405642876002853666356661522603031119483903468395369274391088442777944291606755353230148344689145273939502661807304924990952941740142712433134321279653890180725481567640380194376441120971088640939880687880749347455347330966091281260075256398551629854821510921860081898750937745036218485439966524792175298364804909117493060362425165586389559968091815129738106727315299096733586362420024135779414008905547754122296026884383471679317650575539609851271097491539867949008038684969266278149832112857604763561468620770806181174040946304838565137897872372410516062366958665237451614629128409076645785338674323189128382027625666923443917184494857100014084079413719410111954720461587822034107766163263701416605502839488522521399006237896416370233791451369587166936684421751772497953855107319257103385444453950312456822420416155436056192270372308121578245601873534189285272046470707548318708738973488800984228767806219222810605318146781531373066919935561621864646249560462992618755918441807065574722080368963693987843563738253025477711915496707651867969795996007631985953458873618814921892702094778608064701330407389373464821618098009171778751948366154490232155962463893222511044159778457345814295869448768514291499944321516545327003456311226229380734327784072656966982713177790201537198296027363248340521145356981629827656795621375063415795466382245979701586360679600923977841948869948728257454163058354687766040236445648417104381901929408835723612829856609030262352250386113382700606570032339194433828177094779134398769862778515748370303058669941467915993619569925922279306572462188155545819622565226645841415501956423467208098469248182870780254466302976652232936053929352296937208968903397922192993985113898795591267335312975036675967940659749290380444425583465625687437081995743735380338780519693943280161870743394151782963027738783911314463088222214602361099982790713219488620081756833061103985229289177126225985993211993210082479233312764732148344515154586645266185719330682111241939157396178885255867232816265653517903316483269500218011215163866479861467100460826037406739624479234586889681138808592289337455161703221279152713322003972409932514747087351300446576479938144724995956481693758172811033)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [5983515176142921789641566185836581827142121245337673692734,1328607263349584186515346261153788797548197,34236814113414843781916150740508502321495633583748589087474088584697247398,1328607263349584186516231866998913441363885,93546988739879149885294173953489680397194618632115,10883950701359793655933714800484411157907404785,766336931757090005166061658459212215467447523201677299,229717601367751992982534132,618758730509096447819173204214332219854482245781702749815030315007]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1985056747623708333405915895861599961663453085735007442763681294573680471902406846994341518328165596171293843605897664700321749671107868367831684062402626211955320399084841175122046651608832920583623837974357433288102456088553440718833305647590887541129780771576589938305668770981583786778800184684470243396805322747992933667169250367973376742877251088243183217053192391294368968333539123573624166812827408234999455129708081138644161464075567568917777434423898176404930036628664632733774801070641515351672570402281124219019982121015450912304412612833093917217145085408046560587552534920935425036814541602806887121719992458227505676710026420795907452812946762190308834894946683843359267688110591936517400460295753935432262217702286855903841972514369399039093560854735754593334748170393476474195530292781982269484741290197393885550252306707254927368554863437494491959663834045213010991670823087313488070230386697752024412833785942646271897371980069454997833217145799466216220805478762687901367225769109232871012372483239734657308624118370984749478519795840085215811057560331772413069315671228050538232765760485006318983396629676929204914311434975094161394788787537114583842916189453876646024959707671284295621241447683053356414158482105710929824538224614156297658597425451788291304624903633471943023901531601976206662619650923212466243476825407985166825491977535754645080533618645083586445519707509673690046016216440099507408920454597889849260519568464187550539781376362376763061545225936814439705870878416107345365400142331740807721082797751340590661191202710075787503586190980283530235456218079806563548856197838863880321975907125226515141769330840573093316818393851161884591112454031474029652664128014485690042449057533407460090118115795788899642897777602949103447128863738642638300251608726235141036883857983884774330524472785649973491294418227410214500584604755179740523133047018792837324390136475737713387954658186809433766052451884727728361546870270223634051794374535262233407813592389017918259529677130893065604832891160922285848968846957379082945384789849065568784129274272411133809983373784380833989521086377332821613185853532151167737322891873440315669020941411120095543757361654426810976715396062018129168763350486493897362477555185501622768845810345314824606224693620616764847512545985225505644888252079985843123892832349035782145558698474293500147269311320689499314666281516784531049376679446402917772221359198090742932559710298686560001171413773055397517874033032147131647232248851240186046948560097043452806640750594028858604278273499238696534948766661286796624688578353546917180192436216176970489201074665830637348934333293059230535184710902622355625107612064487090686807094102967434757680303310209464267265028843688053265555193823403694476420648002423316293193522342338586229388223426147825726433821782562736)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [162183503826853538392986498588679764058,51428000931463833567951440444105983994157787496578378095294915,1328607263349584186506933537030069501721078,730409567400259007524605415712378547316246296646285821,2535446285723065056165758925311]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 56538356648281670567285594144034420366712826569009166537664247386502447546531332543882547742906426740916340706145199131381464022002529219222564924970172445331689684601378931753652051418169681258742074388807498642661322543608143427880474027253915877090905046169802939581632765316776506827374431161632272409752382046363995620036216578558595409550516063236122256407019161284282605634923909448887278486607546174939819800666789246347955314095315328378077015007546141249564040710808785436020939120809002462830992631303218348053678563141992429328628759817983711121511501078657027095447968137787564332378920569939379489007228920362259830437281023290973436841533486147124622894010444724902617616938516447070147965950155304785226558109012021924263927359859020207716402529506813467340967610854380916752943370053419265033190836716423152680898883589665025987090156488472031182746488876917214324777241431080377447704903454676071564903716906350048637458253179186989569524449940677532718386299964159062727213272632729627643696799396939936961609631800703467517659539538605837261616635294991766753234727159228736799084984010234657031527773897484712025307297530036209000142207213051733680920616031329798516669920763810112326015260512297794371758220161001858760626440825361902479316738468923442976453041740222750575823450100827419098000937096882471765871737670648938282326971663357157026355420517864115923591494206751990265785963300875695180665262964888835621135515602495974585516221317839951203800937562261826872204905216235878513049274762373891973048996610967011906550356168761147898549771301948741317299266387771840623917874115552182461703307480166572770887082244367744898446128169770136581146423219190254612726132698460308621602812373795780710961168546300870856349401533763797238812665713728932005280915102786771935065455916483628336146494231556860066132847908040333190429406348768960974343189323804830301425433601969837693861899272913846084554818521107659410809095986927385160080847359592925612776642619650786141960693614323668108746218671166136467535332988564037590613873578911324642237180323174672854738331616300266792690484053556814842960892660858453468660244275903512129282865769392071595856119698402157142859480278441457977739234264302713241286509520996997326882169848389316279206569435137410446074842693441336504549965942445279504733860916800037120931527896403485386456733080364051239024043451099782694311940626049669221217988696762521721723302727343403288814729863305568059221927081551327945594806297049888873081046144081878833892117946859682762361474953245792990628790329570380129780328064854043936002345621121411328986582808474970183606671241249706096323137087060671978573455321263808199731665391397187362195446381859754752612135021814030300544605465355426917377776768253783717606320454537635659769341257381077833793154271445690803219759112264287378069)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [19797790994488957323237262411856757]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 374 s53 31232 (Replay.Compact.unpack 374 31232 125116283552717428342532403688820219980098587744731481680277635641342936074266774044530022701163510163096411355769544158750497101430488971655799513266576164658091948553881784087769638043171119677071861784315457312303782401154014881369831089423958439225784733151833366748500303749896286055369741341575167212593754030990110072433516024207470940764818222837604520251078907779716118734830154409847619924432208249963979467552430925457478946157898589247856935321237464665228286359258558737025505341176875220591069154164378580421044689191598074205003545699730275388914766382444127450847145368926923144693428146044385337347776601250746180276234849529936334833833807045603763758327207088792670573453075752163425880135645586810309210056536867737816897452610688603504258446645013454382003979541255273263290612828153416244368696928847499530114555362638731539579425705539346485599319607332911294019662763985440993876972201561272966989995989102115095283636969417829091011730662095038925817946192074852586169976440372169423018804935340585946535938848527806037890944406959244048035036781647880866490888476440476585411848880574500259728485215252759979691061162908426288705263334432014623125321098239278986294445520198400377070446129279271908186934171065233395504152360060457790081894488620523456525381184121217653440800120478931837951066874213907064070140938302325235273701309482368310530024828944643498246741350819226709134473555107023720852535262185486412752949899202042405325999855118534013905640189159049320816017808726677785214171887419824475254606926346719617876331215010114439729902600159713087500474131400749696192768400418736260640780246116665189404047916917317183830232204798737096203743918491801372074143595480645422218950148388768654026081736524108201115502696020516808139680527248829366943192131645484924166276382190721124290048439303946114204773408175362110378880838100458738287830090033174554844264701336601109532321967876089567148264152157245403534847805258667055717007183070847971118484627293003385660937698692642888088537763845064087174749138728786436225827714777023272041278000438091608025336647634105526232)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553459348820504882712846605805978420047056234449547137409834746380288 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31605
  rw [show get s54 31605 = 28269553459348820504882712846605805978420047056234449547137409834746380288 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have bit1 : assign z 109 = false := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (28269553459348820504882712846605805978420047056234449547137409834746380288 : Nat).testBit i → i=28 ∨ i=53 ∨ i=64 ∨ i=147 ∨ i=149 ∨ i=210 ∨ i=218 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553459348820504882712846605805978420047056234449547137409834746380288 : Nat) < 2^k := lt_of_lt_of_le (show (28269553459348820504882712846605805978420047056234449547137409834746380288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553459348820504882712846605805978420047056234449547137409834746380288 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=64 ∨ i.val=147 ∨ i.val=149 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
