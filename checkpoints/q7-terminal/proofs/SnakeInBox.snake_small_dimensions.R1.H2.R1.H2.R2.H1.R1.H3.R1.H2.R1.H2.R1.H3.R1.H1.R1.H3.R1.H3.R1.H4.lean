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
def a0 : List Nat := [43759800321,11006676994,41075380228,45370347525,53960282118,45370609671,53960544264,53961068553,37387422306315,72572331331596,107756703420429,178125447532558,107760998453263,178129742630928,178134037598225,354081671974930,389266044063763,459634788175892,389270339096597,459643378241558,50583172648983,59379265671192,182524567982105,59379802542106,182525104853019,182526178594844,332092513292317,340888606314526,393665164447775,340889143185440,54981756096545,72574479077410,195719781388323,72574479011876,195719781322789,125353184759846,195721928937511,195728371388456,406860377853993,477229122031658,406860377788459,406862525403180,477231269580845,477237712031790,85771840229423,94567933251632,94568470122545,217713772433458,217714846175283,367281180872756,376077273894965,376077810765878,499224186818615,90170423676984,107763146657849,230908448968762,107763146592315,230908448903228,125357480251453,230910596517950,230912744001599,371679764320320,406864673345601,512417789612098,406864673280067,406866820894788,512419937161285,512422084644934,160547758837831,178140481818696,195732667863113,230917039951946,178140481753163,230917039886412,230919187501133,230921334984782,442057099481167,459649822462032,477242008506449,512426380595282,477242008440915,512426380529748,477244156055637,512428528144470,512430675628119,24430219352,28725579865,63089053786,178141555495004,204530908565597,239718501879902,459650896138335,486040249208928,521224621297761,486039175204962,521223547293795,521227842523236,521223545458789,178142092431462,208928955142247,244113327231080,244112790098025,244117085327466,459651433074795,490438295785580,525622667874413,490437758652526,525622130741359,455251237245040,525626425970801,490437756817522,525622128906355,208932176760948,204533591281781,208931639627894,208931637792887,200133397287032,270504288948345,244120844341370,239722260697211,239722258862204,244120307208317,244120305373310,525630184984703,521231599505536,525629647851649,525629646016642,516831405510787,31947657348,33021399173,31410196614,31409672327,31408623752,33021464713,31947067530,31946543243,31945494668,33020809357,33020285070,33019236495,26577834128,26576785553,22281818258,3664450022650534889795930886291,67385397396,66311000213,66309427350,67384742039,67383169176,60940718233,302267762492004626020765850,274910391472283,266113224183964,266113223659677,266113222611102,274909317206175,274909316681888,274909315633313,257312835670178,257312834621603,257308539654308,279308438048933,266113761120422,266113760596135,266113759547560,279307900653737,279307900129450,279307899080875,261711419117740,261711418069165,261707123101870,560817778692271,547623101763760,547623101239473,547623100190898,560817241297075,560817240772788,560817239724213,543220759761078,543220758712503,543216463745208,279309511921849,274910928015546,274910927491259,274910926442684,279308974526653,279308974002366,279308972953791,270508584964288,270504289996993,560818852565186,556420268658883,556420267086020,560818315169989,560818313597126,552017925607623,30507269740195823584113080196436177,398071264022738,402469310533843,4089534573802983640,3050464403865959064571037159641,411265403556058,3070307716844950973030197301472,2476177510334592010144664064226,3723878398533872721526152499428,2287973139692965937119448633574,939895361003846468067685514317195322670919913877410035,2535607095586705459667439325428,2535602259293131206188419682549,2535592585819890375165622128887,1393966072005861603024280109615997102526718,113022570751,245927382807899233248558364260268839174,75975725320,1851213178413910845215441182785897046577426,3070233960267881539989504987413,103893209366,71143887127,124232813446966944188149453422171183266167672803617,301051014280030654671982884,567357127332136,38960820608334628917546,3603249178610241836,39551188449896945848622,3675315566593610032,39846372388271364215090,39846372423455736303924,3711313577287061814,3711348761659150648,3711348765417247034,333675922930111125498958139,336089347386791491111817532,336094069753274360757031229,336094070185619924984598846,340930363327552033328271679,340930363831955191593767232,353021097515452191936155969,26566410312165589324098,33650104151658133000515,355432160788891122726408516,355439244338615427194229061,355439244482730615270084934,26861594246142497984839,33945143970446965805384,33945288085635041661257,360275537912893099765469514,360275538129065881879253323,34535439789602838221132,34535655962384952004941,120960507810126,129756600832335,116561923903824,116561923379537,129757137703250,120959970414931,120959969890644,129756063437141,129756062912854,47815474015675051315544,47815762246051203027290,3819501138447864156,4107731514599575902,4107749106785620320,48110657954049469682018,3855534333513404772,4143764709665116518,4143782301851160936,4143782303461773674,48701314078768254816621,4215848693592887663,191337842970992,186939257491825,200134472864114,191337304002931,408630210234900743977505140,226526510551413,222127925072246,235323140444535,226525971583352,427975384820241810414702969,508035851194746,516831944216955,516832481087868,508035312226685,34536448719079703908734,4305826106662457728,3070233959382329738058779529602,113023684995,3644649027093734715112788857223,295012141214655439283818888,114095001993,88860627338,128159419940173982030434700,106041807245,80270692750,313127430947922561951928719,128152926073697919178445200,128152926073697920520622481,104429883794,398962198239209832510427540,309513495017344022600520086,102821106072,664306290536714091588688754921885205434784,110876397985,113021522338,5263591170488516853157416240474555842886439335,2476109802223759500190706930088,298632719882923624488341930,36749967911727208599980,102822351277,19311171596153290128352630305919408,110339461553,3793203041324257920268678074803,35569376273417611514293,87048562582899218348249527,3070233959825051595829419381176,115170054585,3793190947490656690368984846779,27747505066844585657975383476113852,58441194949686898069949,25151356648453666738968737533628862,46408119009614821452725243974273801693513428996559,83493556689,3793228427437187229510511694294,110874169815,1146423081359709051173494930149916368470526892401299937,33207904797208590684643,111947911652,107115024869,2535607095586705459660727423462,29045579300823467150449069700649447,4269913877743047144,30830530399284500837764649860338153,309521907705524744099860970,309521907705489559727772139,298632719882923621263282669,112487010798,102822547951,642530209001119204771914347996292357755376,3387260257173978686088150716913,2476109802223759500190706930162,110339330547,102823137780,696978715322273219143025261026268733772280,84415795587345972134682132478004564475,5709649635920062369695333141441244907070558717,101211935231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 943152759943457514799721670127474756714761337584172421834446996471243704965370132072490286737283132402336513323013339328925204675108004505455648173676229243727318200101699362384798925016718247159230580111819415726943328447886620617207535351548112591356470738942830133187010529426223102633970119111535060846377360786835694059370397126642009556398650943767072097858303946754457366027452768936430865608946136742444570272556351766924096875451053695628266252423457117247955640914865733185258862650484500263116982320634129123914931534389043815925187763802331392024325894057009749440897263934685783111567777267917199618774641657114310832808099194424179704797172875791058681372635034006612831209658057469103065741654043836026495692182549169306997497053986512936845828029384264331167038507241803149147192584769419151863924938259005848065008344941290512928875404713122622762449102663204270536155600073757215103058792678312144870375142501811824979849481614358075055910832970753226821901950213192655908598563689113754891952782822317197202644136608047432632830234337454041743054768477008809386637596701966382933825380325123645714368329847182923055560893375622108471616483752122349343533118829412940254009735623769851587040756400364557343929120879032524596761781084153909277685212127953898059037070819812120526247859383782305852864676369238464956144018541018148452789288300581436486485486051007006312213907356973059622358064073415912484993722928306584249393591567441610351885423984930196778636009162636272953025122907643233961022820093855292954709736005455132586301318195868617583704192650149118368638536786609624477130633832033155374186484897303172657315837843399755442946334172485510986363585622534579949996036960857903440919836607996342973500919144602946026372524754138843488204923404159876526908703547672837473863312720483489604021791518474199097915408414409465105600173557744421533805340861053043191745975508633396124362515330889261590349117815934590072537247126088989468884538759243878987252511053444531349004044119299657695094275516423966795763776587110072083680603316861122195985437643705815672324590050129638449249936279056208278441684883210093152756613156130402990409812892745292385219743192906524618565046561470300634300609636601594604960202578606086290167522977796232812498567845502735984146239170401662660021055693106006114373696002670245328866937558233963818468391186945750783328672066104046127563881498472175518588704281410274136672933645021172198959557995518662128937310044851325084248495641000673136487420540915295228638626570456701301231526774965976821990502955387099790590748771453504499386187380183841633016759926911659214284942088582915275236150369598463570997288220869393334484282571680052529981066084464659603492171385754082426332861704778460027280805759913994377832770253702623342935956608538298272041041443930012161194679197428642582682597290261184273102901965588294369887188627395654685921395377163746554165719520698392071617270238707838890669614538130744283145820838365816907433629427875818327813475630240718348233938278752898123676861769989130964375303455664563999622655051197174087598096266502629350024420562997600647607580063166886930323206814320155203133770076166474401256383464271221444016133862494973216752546256078477153063890161684694475711385746394201231139674315238150135223679114366655154262717046034813430755892217830193937789156395729341696090694781177586427668666981607639130828599442268429633855254805331578226643209047281025672831287347300233719145371864050986068607145409148829187487244898417149322749839848277915998937901228484408728932331030328501901003804619853712699733183049541332370544543630413867571635503744043135022008122234121041556224236681355526425706030266092851919957137146970867502316683736991436315542966315971874320728548628782533790737686197484224734962814149793474568131149007791866205015437426441696772774188341132314573470868933385242325698290221155920678309706063328960053265740925103536460153212389248873503711123720162932201586243601956628243992307772911263970345402599338090086376737536923891507436091426067962264383399318680643335391782130882316455487810536407864078742919667811090434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080409585238431989793608843868180995,5397422868257550026254447765783847490593231366,4449804951267807754,111950074379,102286004748,295012731618618159744029197,30506011840789780536677430304969233,111413072402,102286266899,4449958882895696407,696982703330828670541331043375582245818907,1236260128716436345514581411448730030123252846247350818,4139814153767620153341457404451,543220755534372,3724022260706406862396331921962,3783443383625320935505759408687,81092076481532481588218929402447565360,102822875699,3783443383625320942102829175358,123317222723173012348670529,1010230405321830141081739137603,3070233965875637697401241178692,85080734143412216745472401551610253898,10053910126881663160460827010351974620823389091240582124118,36452946262794277950039,110873252440,114096837209,96378524250,691532202473600847616202951691865775641183,110874038880,3733769820882015423174544134753,113021456994,34535439789602838319715,110875087460,3733781919733635501460937445989,24989404407358533174847019681223271,543207871156840,3783443398825456104031044735600,308311358446291260796277362,302259497341747723753034355,302259497341747719458067060,4233768524702356085,112486945398,103895569015,2535609513438290639127016084089,30830530399284500837764638853993082,3369033409338675835,25475914766627096899847914417197692,3477198975970775677,85080409585238428742427960376222749312,3070237594866759871129879515777,3545602941995052142389607207554,60064508428173338612356,38223563444901229499013,25151406184192814905302504451314311,272501313364277985388503495721095991947,3070233965875691740596769231501,19311131982071885530319834742985360,30505942512520507714423794463150738,18554916987880809282425836801972385876824101527,3733781919733707576651456385688,696982703330828670541331331641142769619610,2436553755751270367225032512156,11419206705730752361392077793995639194311725729,19960178992909348432845719447638692,226092004878982929274606246,2476177510334591968354629718697,3369033409338675882,168831915732862107413519435670656062124,268409573888073368427500206,1383071053683586575675502640647921906946739,11330118071775941227933719255681405331889820342,454574852247070194982982330,268409573888082166668006075,4035695889584263869,2476177510334591968354629718719,253892933046530587658666920029402665664,939964052963605136430976316860694142766222832213168838,30992789678531565876414271964287688,1372180688714140568184555177949721728783051,754365042254696018383667387512194136657517742276580046,927959281324822378919467654477123963538630870933508821,760351352782753878340561071966731363163117743478772441,304684728561435145441514202,1372185341336703790170422766253609283883741,7700185565362701071477117840137249236778696047355537822437,3369037809532736315,3369033377931727676,957901065368815115898462088758648867327065849965810498,1881894950536588054240387011400,17039816676437517644201890550110716361097057102,109264278464,305886274782535427839071172,302259497341767512012460997,104432243654,5983491223594193379589059571633473695410565624337022194668,110337496045,102821303278,3793203032468739777818263032815,85080896363065286210804340662056948724,102810864288563944305763379361332226452185013992298240029168023697580735897994164763995732516084814847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 274954189826804390109274469802390171631476573660709299296306312602664443331073467617368332841848869079613640869953943833652463381217444614999976329134015978211270302112920271907294434566188471996977012506364067788779562740949107177951653111137616350774145350187632157288199926702764380006690483899475960294321986918519422776192929856287303372582951276693044577770909419541643421834445663332800231764712599604436241302113929602273445589221959150909912087006763741311119122115434757775245630522891197673076420098269606791071930281191674684367265599787099969500073090335689685100601193288746182108884388186773132025294366886366403872040543780599882418090064077286119376909649975320216341423802046793737279529294914933404076735117629486966631638803651691565612163179405166463472192767477470328390774585718939715464467661263296465662664902296851678084494641011624729695916857724745969365176096823283583713217958783272373222763714070265390186039294038141660449284327807566872659805260081438538600918023057352842100166878544240397172040164181345119833828496584748450919009815694870338457612360755979616295687255337595538863602892602916561287552030626196805223235089163154236422812323572175627342275890541144634015784472446776669619263657342529544613187604791231901988451250577083804598982750285614292633210815176612626979824605009424369180342179711037138895952623907795652391139970604806479212934955267295630639751378858937198382476117659338353243227738683184676420635357810280052566864038532977087393601623768348567074070091146258744622819880734903055666030608489211143640479734327447335803565914117344900377528606612006427491791351746803314514955078826259178673248948303981440186538557627377339650351857321942075746030432119781996947201703106282750601472745641029368324027900059369824995773131272238980568205015483053889347235945172533798253463775104172444919008590463668024862623419862253407070539932521607514970574796212438861288645247834933681508317698010871398316903354365328758546811831827340299859445504445183905823495292830887741592351464623466325571010038253260186405356150335864443231524931127739073074697068197381945226569576332947068806542383998972732852431877417548431149427743922220564901852785548205991515700616311130738423447827940929011278950272864434613657747239400572560687774437756872965237747111631940801842896174506585785341840677340325072042041480875935112828466708486965691987108751390284189456604601902140878499483038565003932189718206924226938133369023181563629343509849061377063644547154344736395625045006638710919334178160676918440694796126823598382493962317253531528052818276795786563686361363663962690995337664560285438596781417270270295473667253832718960178821026627754438240866744154009206902059901404574691006226080890728521579869354261111067029332787573350179600720001394669706816738165364304514535884240807902210099044504359574257786318177003807960989907610132285246063331393748286056344571760112133696476133690356703570281180390123835541428336801830730130053140077064626375912756660816676472582103833592869648429607862714258594234502323052417339770052896159762571533210934299987093)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2991065041759606170366187475990,36601799413621734380573,115708040222,3179184781248341435964895007776,3070233959825105641224507430074,25151356629110853625134670737806567,2232416505401050035355406680532455640765676,1227285049659640996040828244455499740268032523545548021,25962752021863695240988312292726014,2436495720376259463441191376211,297423793991242605182686548,297423793991163412155929942,297422907880871151198377305,305886274800611399536579930,305886717558497965584782683,2436545287220325404174139757916,848832104043869,855429173810526,2535607095586705483859917182312,866424290088297,730406641676282529169524729790457055806322776036218235,10304672454430535894237585413510525,2436545287220325404173333534078,63079919992796474721823203810170675734704615344048158765651347,2232337407897719323949993558984027379045786,718444254030882932948745075926472785101810319791691166,49419328352186083218501129730041958600896924547019755087599027,5527193909903742233366255318348666506952384723231502023796940556080634,1233269166507521440042406387659256420219416856358688255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2931159404545793010443471859701781540688344549975053426707816024417243296551753599018363797541269829094907511626323949507975438835690615838855543020710584323402292426304111282935267871024524554388159499719780304366388218512090689325682358332178941332977027181188166225483149435631032049556459790677784642183540278410192670884466984973097095879424383479738060476380431189074493752507130675735890551406054418977945993599133373197623668789610647751621991278059228123805474597561487795395263384866569327405116199418432760507486836364899348911774379899994043058013563846804377119676574936282450129581778808781710438041095255598867201098128931068294231181163651942695271230564055711029941217037732575024465946765963036147948230913381099989901565683111312716371634753625102005569547064906308063371337547606185469073526377135952731858898399965465362259830237267903482329704619372565308820077270923181516925192632313814227597893314598200916609474005405315813775016250492314769277628764121261333556348362703246031679178702458407319553658458006542534389413646642038506175078632127772676340140975287732354813531888020079944754894470415127907053681150385968557759040731734383624333826022207153674349318110901817759203553215354696690039404298970796662139037683394231654463737565205196850461828643191156593557156923623797212861158115845144845232164623521041048441173137400969828089007395446824163302579396136331301652684485739403874527200955404266248461809012374738496801473756104763970450497000775102150038110466575061127059040596199235107490880999472122166856006727751746744825677056064415596087234998595551532303627635548550900457346540164148569145435374707053504569640234412208487097913483083950864126153921014132020000243598780969827162937086552557976639501194222503715633662958252794949540070913218220642440831610828305922406710514680648427914075228139722023816273944937389374412930138588200840740674687922888288645310101623720527764907278418669201569278644884096737759197161851958125644778652435019576824994792648252870360966932347090284791268703324243708710152540245578419575165956778679655257179006034568585963355187859134023200670569668388450373693120625531961726322764516425758391902153132170719427345913992762634112270508045583078134547128121316090024913914336094773452163980444340942914433585828927291236694936636471204340315054794361453234455316225093593517515452171290963912412389616990697005512582359693207110944232293792916602991221218131715169305823376289638427397480100361724204893990603531963471271259140102331275344427918912276471902506821829237725363483304188878267418999349247006647526605338751569168182470937328025966456864381796112054435678262839173715301819690588821371832989671384285734562290364145111193173799575795259774937876374247570637718599102613557845567956463537774698805864385844210046617)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3733767409819642805337719969282,3109852876785516261938224764453,4558137662456600141,46773717442733086019573054624416815989096971671151,25962752079892577412450068075026042,1227240468551460741290388404027428446436516398133155458,253892933046530587659531738717314324185,79197148890,313124479180596406437615325,4053725705950598878,290177175950145439869048543,2535573237251032055952305592033,33208048929988852324067,1881846581402667292528825210596,3793203039553154298817187157733,696982703330798953934873850656067734214374,309517775130387494726538983,3109852876785516261938761733864,30830530399284500837764638585558761,10883907104675211447023223784423702655264495338,166173459246060642724182800826098095852,13827670832345931437733634192648360555548186350,1393966072005861603025018141508533948978932,308313424643772492255565559,2525695102902987069333284624125,2436525944407193544710496950041,19960178992908758046963369266321179,137392305621217718678003742506512669858378324645663,101210691360,4268572015819476077871829358369,3179184781248341435960600041250,19960248367123705682864207402866471,297422907880734811756533546,3410838096533103672262256404447579356089442873951583238587734287062855,111412483976,25475914766627096899854511486965665,208709485287821148207919912448893032371,4594091676042729396,4594091682484393909,3070311339341756365707754543051,319173093982479522598754254,6204281347958338979142557463102609169917285830692262778837,80427705902265829152585056978344515544,757357465340402643027584087295211118801108526206687203,37635375470912281024485,163513786309909755584467315408288716778,29856974723800044570508589390010348,11419370049242648361624268570009117486297683955,470623461283828,9220256520550021926574905179205625819168865514840429172735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 239829829149029610211080760926462755874903555992902447820070197429925862974164460225008647830790263927728033981458361372400872062748058221758618556644652936029352161786311555074779379875476697633196349380611796758131184015152193222514416758687899001220743388001385170222300723539244247175392023130866229450225253369867925683644044513727617035794275154018163286184148550353740496798505498561105575083258342433353994933771930190131358519617721566568447046965589799296932957105016290459857392429069718428613259891439325685933784893036479075338555905686177573552207889215765105523338492184831352393935303162710413656328231418093543830395131440656843452864414893702336585539868803419198268355060775794501052895732641789109662351652662194095732227664174945272389289044972948317678105147026137749705566711854354074449891998857970105471886668890488491378939655167246018418581139210981643377718599435983380339000285979294815679859819096968811138107442758956753611086804493755407719793683897916496825710778425477259732388654187114601638779825055573278381675909209778390209755208762007299718575307258055911986572886540658644437261479650556848024162161735201627712672757752757954963401752304318876527682084320886147384705106623673825580318570664367242505753600477916901516626261043734445836961938362942132866537075087968848722913109478837557999037320534261107217456560161579291886800107109512178495306906484235321077327940291180260699338026381351081707400300592964049693975315618283400790735858509632050047829715110399889178726074263294660087078449208938016827398350846882896874100058466951877586215673120532177218071729132701881715357060571428183002528394567391238747892696792512269231675561207038347328257248413226902080242846441035881762891068936646156581735414587902687824684886076836306987547553046662127950469331822752449449359337079331763582240785509522423493630691723609572302604119902265933459324836124109741990512484674652513309838346571850161049991835665728789983506359468249321527852729514913510048307100570982354971982590725372057499859022080951163076271631423749710645524165778320770063012168440889709500473943602562859706441655527332988867195253429925437105027184970909961532934731187773003263277661810274536186128026545566917096355806817437408763455248676859948411988572586420709086606305565933962722297195728668836980868385259860416647911739696287891862577313867932860110821642141461671843512872639940212362740714719953845887001853757957054686097742377150828144682829454850765782032820219170134096572020029567690596243337610582621070714555502858364757053773144984237691778889524184215188461791111931742742585303582056818575607803878963959205227518900908017547910132310538275840915131236467525622434660065988718761822987391559019814075075027595277783146574982108542854752284902942988039626181757683766836765453221392029142819015532010074703637870338452754479049833160290094387070133478000677147789875742818622603951607635434076230155067914914313208206014)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30507269711186178832010646824687619,374784861645812063100147790,57112416776864827709626,89160967219281377854013332265369864505014658930935,101210298616,89160967241086034059375957081554354968411266488576,3733781910583005487027845077249,3855347388884228354,88860825859,1119225955967157794397414496517,4100197654363700845708936616276,754365042254696018383423840109187608549190263445789033,1823251405698537182726809496945872819097512796513229879461356235661621835418442239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2757166982959293038897918291032720860392605437678589105446338543505727199580782449579116448593914738540092780871499086371379385236334017954166898572030271336557264411535594258759668550234723261406032294766899116779055731919578018403501243036690735816225617092021430659794917215952778030677528476540381151133389498575651475798282972327760653791485468985496414173779264255443774777273451525382686555156800519249192331422033552194039757364239366022139595499825189784004105831590393017340163697812196790825171543397811226838954560581290909000170318501859659157997005637060865333107215052569935514053236751789885259340422457466338383032937964515810846655459129045962070660644883739976115474033063914575639256372238458458166258230115013951043225723918071727209191082589321897312241364795345998299136403417875748690216445835202153286946785660062356912346501818958286975994818814447703390195568230487343384339500508895177015047684872376702855863467728445199083818280762436637863405559973881852313625467904494050213468976599529143589317966476301642649735800930895386404973057440951384938929056521288790128766056198367572475496117551502927582668954189830357284516666722529137475972135302439990988192988691503522641519627679089240812770614419525584742309884146060456014976018380242429399106702917613930562667989552900995739008770988676886662229887226731979084305532597654376762235056862693137984687203086722949897378514466989571543786588272239550854330755469034112928821042643281650667206430931484621072941122614984772825397366251021736127422433969005448432631204946024892498087532081614121447574956187327309535848456285117199928192468970590443017303319856684058273953180473067929873143145895864500863734022797055881784014510253565339227251536273709234463274352344701755246734848017341408463327945602018139434700993214969870652161355186277903233123154193343186784046792410027605940587710941278515770936960002181159202948122147193021558829637726908576481491027303089614017656109242089482988713540558902471819819536481461686807354266072212121007289857026856637584701336077112844634062523592841142652847147987968516742142227355725999327623342357898233544781609248265734627131252208578407402599692385495809536747659830440318831642016228228749302014985928825361744394475355203466212515049046960513614625307539418882939993184936442226729609192812268518145625133594170172078867989245312148653589898342642170635145110719694835662389410763522992760258171150445191747968057762741097437946040517962658500572250002331026385622357886639918090124119079242798631526028257968877292849222301155600268956969793908419444249117741759018908579849279560532649283678681062326043296581505218517327676290209834841932654627431613423541307966637480700343700671037791280229577652888065439440126903542101900533757)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [113558526489,96378264092,86178109981,24502240312974299003035039470787102,89161324145566014351841483715084610563636315691626,20771693327046291197664256910563949,205376111140952781382079254139010947701,85080409565421719069190764119618361976,275159607235239617200023450577058011772,20771693327046291377819240342887041,25962752021863400147132925538179876,37635663831053087775526,50825448282548983003043283712344300531099936820654136735177511,5709671416650001301268791019521783254786415432,85080734083981416368874858088590908235,4110115682525797128192438836071,411425558658689626179774215076869481936305100694062790423624948627,297427483448143740028951470,421299389520744698653321825782609445640135535712894430606665849821,411425558658737516665426274103693180280903547856050876021193186303]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 398971260511783458423251683832384587044886051923240735208094176976903211379876527649817851406504445282888692429720990243076948185161992014704029959773714851844034233032685092688437237281402187311938148457268583138282401702494063106598293618243096085707994060759276351483948495529987351294501015983832073627941345367029727964773976007676320348286485752525336905162857887086890179093237746493933098753593347357127010256072233400544324029663951258824370789229995183680745354087324534737652730084698656334563582946397007264729898263601092941129210400813305940502141350787455575819704729589697363189672632772385750207863703743593458078466013663863138150003458947081557505954912922999406640618567051640954737515642687635338911699699759458834193269763343385982310171684137480194908402860413654797284683952124487967707915192256175595266448546464390255562071479957191013292832296635071750882526814860527318360267345153882777138634760678119269510918533419168270582408617720624003030468773894039117126321535192028722658493969931424510405072077465093925597824678846480241646039640967979725199881937357932599792177494764186694471211348308458473314458377005451403686042118399483283479968027649358664736545137533923619318249848339592581468967663610762633720647982643864148671506245130152349439805469234366573970129474414594153097171855473185356110580115522680879066898405798828885392262953830140129991670043332236293731065779901844367703503755165727044233459310147566794370833938001746888687783913236817457404872294439979662453302527359660464692885252541286784865109574865621542174312879591281438580669397147668509840251468068987455121520745444622851774380046045711736501308774197106589973801299025514182761334088792023984640804395582105696352478405933578804674847048526929725492778678667620345027797409848135101377555099954968629666576276202589008062592093427362796042482792377575129484905669710217502660615508424636200917965876234509583132250499776447058221419419313366719461151974183384393759744369657041273474146078102619161251850391794284398916698560831754644351588766799515774939907766410591171442239911978087204860594404551727724322988044520015401305125929944555791695937128397876564738898208757553112861056276150522816815870312309227686060952993771688885112642828115330073284944279711588048649577782502896047483038526937345635447707686792804904795533180262490691420139145132889787252553744348630628218516021596320982604236632832077012865576268182453941063919651870619853369663226975400267260870912493976476166155647704579469080350996778548149347507494731603888559900518833361841218926642846556761173018433695058141900227467951807791537946707952901136045902996079881194789537689758924639741250489392663321569581762939286484959684893593353542287414528825164454552508474237785172629901402642462451394700253)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26043881732822706617713087550495767,29938104376723827339110959797410842,25151356629111296455078831629245467,3763646032554925964267913387040,2846488287203335201,170161873994442465294372205366151093290,116243078279,2535607095586705459660723199113,298632423996159799636761745,4305830515712662770,10883950701359793655933716718963804822016236787,108189162740,25477232093217512236695176133123322,114097167611,2466273989134865252411707170055,3783414369257986177419018444040,754366138470148780743535745030676850762997980126092554,3783299521305122776650426031373,2535602259293131190792034721048,19959772941322316965993508047920412,3783299521305122741461758975262,18287661981695822283105577121369513093571714343,128285998612079783929757094664918703415,33588789527185871495945218524880198,33589928442902789144187557320760647,222564868859684714889198373214251775047115491265295344281695036080732064587083,2436525944407211570102243269965,1119215073272697198016157261135,295012731510465797989473616,20771653708129330714904572409158997,297427483448145943615610206,36749823792141086236000,27586543309564863304951944952028516,4486097662754626923,301056916103073189237759341,30993433484731068329155527873437044,128285998612079783930423636205862559109,421298586002604886887529509972433912110275730715253713286632185297,13827670832346499355112106696472461363037937106,1881891328335399011481569402325,229723062540942268855721432,1881891329073827319744087924186,3424318069866188593587974730607158977333741641597260622681548497231359]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1354171129752497770408482827866914393584268471264822779985489052423840395909437569136068600425027239864103657320220483945440817096616303020508159393106693111478816958872355565218161774379396410990932631194963134144060320719852094250298081754734153182698752128463119797355148220531288726093034520264276043094891390530869075527428419242853304290172447501792576772851428932158491661423078823848776309674387763101781646224475680706411766471924188059234657337717948129350217202563477021153439934847819639072791545411073821961135788401395733212299934444670774646050018171946778135431838330783933412049166883638786525498711559432959270466083898489810081952717114569534732982420654108146176760422685799212056384937702533880669330414194388461719992178296004379698709125292739037755559382785602702292951264424807889366847392706682604644900179608250142940842794008900948873801344455937608660195379898021527573487327317463707196615137830777764342697600872036415568921199979516935857634392378231282285013086344622922800769795586225924816131776490103537533839330446149308796830258950941499865929309634596023688600973336841554607729608092105361871469340660831069045992916868636855365694259965994936062504578442852269517797712595804510204741166716970026062599093818605552010297766285297539160247934720038790288921767015667920352772347588387722547375930177926861100348402656699974750237065408663846697416780959276843941687429010632365012496669343878885755083461242637857405950014215009875409874977698084505820051641782351042318922072398717943499365825096654307381118780309037515263233565331212364567824990564248152994948292076255246034305458912841257496454393784128082048338044003752605585281011286184192073518142306216217867699347309151858398095271979145010870561167742176625334324212665260550575975655384451055478643150781773072759386477258980527854863855896154637644788544890455627269160450690878642771725058344469310193296342594019927685516048866153265869980089469091151304234930694095555123389323055584091808786951219019403176913110895903569240943109752938974108608478417959153073674852009294189021507572407954566471695038427751065447003102269342914693934112723246692994137605539174232205225123476511920121713585415527102861040067554888038391370830253160454257834842604989010779703860401318501922017538855134087297522600840224296635076891524275673909282890286765326039929254108119116473928172128525630315668909438638925783634850044921935941732463278011730430120983064878427259565456935410759678296685241910444959258773702137044814177182880633641428912846192151294529798292985294899325444536458029391427623705420534724499785830308362333266743321166345269241237542994526774953962720740427562356384387243259005081957099420487521751663646364769601796074223183045046077072333218303575034936462453394699780590876170219586525645072776863659265838280726829578202449118605835680689277573706176888982454768897289901479740539268737914714443796673466461427583295148)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6228798283457196873474412733425486251139684682690781388335,33914447000181500003836463190285874,2535573237251068093545417580111,229723504920548461806231120,2535607094700919389186859900514,20771604165132049991791881273351783,2119583066776778653395011477101,631635859755516942799583328910709858901621,49017324145860156248668817289694317664910795717061438430125700,29856974723800339285940660092444418,9024255683240382517058891347349312962761341824216674836245,167502525477800362327216208234809532183,92816327200402456211434846238802585491787050557218,2535602259293131100622416813864,51428246214571146014216261367731758405376242167427850516176893,167503093424890599386037849567758786558,302259497341767508787404799]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 248097038176502828295711231331779875703356492503146019256609939504738201475343618319261892041898185732323298446881786055104545145629174253134307681029362204448153467254207241950613852076998264521289513398810253676468673621067051270162708776872200204620536289402707623927811502366553763827552295091089696490810826011316555139530115482171686431676124738050839015055686518998034638532139474411891372376197777361878615421089793660827005682086344711906433471886567020998379459357264754899402235334413928531996982999538334546722999191092640985261033784609493298806220390797153638778319018093800613164960358244614481523591914485815965968620679310636839239486817864452830806569148677084725870287639781925423678590111750404034948481906233930236824103603098932328434326994124989740953925354943987552303240828598777029694684608811943517075659322956692607067089626319314718919625700777724794743839177300078289016914538859891941515421911916270136476643325614387550986247862388108588399472942924468418258798461061910156535170611935598867826905743166347727533680000988436035546782947504275371177321397923588212174061810826837768540132305099328842264755804839566144918574602632289775496319761979947533027233949507959699006199392075880898555503206173105262448763287695364897547286343318177296747009692058917462272345585159631213268983141311566468674798874981656953765911624787510200376879944042063637532774791954069188118473934392608853228774666101715040852890513494619934137595858656455415922407343550478653609605172140195215410363220206926699921154196563008599129813076472325511506457659655880932787500249512669823826982151536556029202084615481249768608647670890784185144219586158575153031611019482551360359380306461708505673256612139315700798512758883091725224022467118599069775366254101689490523414064377247193069663419769002350767342644419466023632023832888386711918153956418705351250641079527870194033861844227221978710233118297339726477286412266520321180867418845036792318526541376528207697314244789116430643005014213047456127806929040128553353633716607517292145925966735115581498008979634242942646343725855780906179931049765314860655076495413419033212478317143375520462472904409611445479351064088770589450312499808982465574412290693948621758371886628204993961568275129302940368747864677975508630308452421583808018728698064849542920750847646592919845785978717739532989253298582674879139835551986453032330422712985930016437560663527281940833958198210679312940604345143282724159222704290164675878427985533685265417772812012055703890617645519354420510254808916924042455921057932288504044980675527018908153296868555714456582375527325616039366258699491631895738630671004504890663005596867346607169350006831881658129033626653586876037255439051502069302517999112731008641595777047570029317472253)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6228798283457196873474412814555124665746366378479786532990,84413118002228051727808036518541369476,418007576887983429814453869232108206041802229754530434047137423652,1119225955967157794395803689254,7761356311791987652208357748317771480429928745,220752746231003623813235373325650784409639203156933822033281535981359356322128,27168563093223231798000855699399936237867359848638786913810102162023129597,114094940670,309522350427382513131168255]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 158287291690885823678747052389056509850286513329724127002358824827255505822598049223040257640575605873905244660051537933009770341470459463559196279880587774120533975860958839269915940354328600438172934325941607481313790003335835571263059046416217890410460062229189766001235546382790059471515402116347929605684319466163972502509436802009740556632401885264422734902165675947465254326339589448255615823743523656596785709744042317205927892400492232319580742460770738851609723282386388333743488062466270045081357815468305676063427886229387684020912105931026239503761533608638027498834479091003898465739043328510328303506707684506797612685419220787515494885500935164113843495759376805013731228495223718851989221058355639194572576283049769172987001373065941408063288884807213279296909219893482328278864997639613250740718670221759249003899741485258826440611662625774343117090857777427725236403439946082200520156954243067777447800168214961231267996548851380388966694586117833222295682653239038293028099185053119859790069072408009089156505250460833629657721693850721658606880971468843878409711894009965656250145602164364905616880251596521874625850857686579148832941267398579236206388071744786419253973275739081266338820829334414863966572545719859483506718428278584530665665983455405709266503293979591597827537091459797408771355932096428730960408986468448964641807768183665836708420464011145085076184747295951809233807163875665339759513001055438617603041487339729583307294514052911599646395221691727367733258078613662218673371092488868508705916212742877570759944454055637668831373190291909254104026890480484928425430220447846135644557784601929484145683287948584481845623208303068813912947461070624642243383128243172479740694528191507670762241493035583607812777299405822141513567979621961167350316981990209074738183381484207630907264985811957415365571700888256204060016875586216738185782122626042786993009883396596263613521005536354763509458125145969788253534855884734399573948828307895738819278804158537891211735378005772309972132480265074336955982582566278235370107852561761433359597383904559280541093411309537749634887803743943240668598864598651112155715835869257781223438527857892123950123240349721883965761488402349063965239524472066005143529237128929254310016482046688254097127493991223028831662639535822821799672333132937943856369032528641621800673757033178737407107176024387116221486252957570147298622640545867521126428087655578024673585252679982970646104217684099190699011678930525744335332828310180365732861726993664554885098767465539294457363983664082716745194095074016586438512025918009050744380180012300008753702397281787309605019305506155613386873838512491367773084717494818399010007769216911138787676171289360494031174508019130735947030270)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [332930529426795502957766437534652505765262894878364959525376132349726062158343,760351352961083602719044126979992860801051996418089732,275170398715242334524047754395171332870,70000501393948253579081917205134789529997045746378698210968571834917889118493992120605963335513285416,370938723545171805569246619412827845333249057264294511246094994103395732431675,84415876667405124492317482042158129988,231612230488260736070367641746224439420008342411717499851001951939389381550979,696973397761124231229279628158279460758408,297430878405763610013017001,297430878405763593099420586,19959772940112653781089461259183021,1043088755285645739661412823654188462462081333618343598284073405380186002123648075127388513210,125340573790835273405441310455932900527785839600719381167819129002180783288877546433061838,1143454774612157640676351045404472035099224157325829074,1339477687708900227274218787780761914680278,2582562669392956446098026391799871539998727250685627784959246549185866056816723912880173499644559433701155081635306021887]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 853842371555843068358554139969585511703902853625030080338217223345273306415139309574773249194175375009027508578853015338252922548689543533856603385793223009898862998553700179320035148927226625661658813066552093742233663973271725889216213596321991221824524929459335897276242517389115451027724331987969450285907439802986010751898533004764775244718680976868499109732015097675040860650970791504592716531769427478960174910641663767955556896096341651822039335656562920672800469135263868599258796441029411436820709949006892847901680297045815293056581751037859018656435292668147194629662733690056957860298874723942196850442185405855552966842110494729019391688678935547112493765276905220140582308670454895998528268984671229776374581654678043151236645213016544555544224963688519676603860233869961206773863633659477164897124423546174296552257012013841069405414774326401164928531093890844827126761818327393995027328927789703511548817071690105365121866778367548828050015024065863923018486233412109451320526318685584716762277633215523993508277814859278461151569521620595223501019665604810217971886085321838509876500467698858816716071412702581715984416340288474132354052973197517972997720750170503383346319732713195168306214190521995604566920308447877183055231959948684871479032960914946111667510714634916335830677520791379720551676562646418505449491705855609160501559861416227069883635772812923007840780589729636616133931537484539853327568517081736938165213792603259925128815955460317175087470379967030641112526485610554798225969198002485041790963466279589595471174804553665599514018387303810356997938597850486021667279395784292519735833509300466226795040620588770558457325244530482538308542306074979183312994995341013827932814700007037562291431267338176444443345045829715824846448129780137868561484748790832027731329916323851595249807521119648679499899172854509235718761734765818651537260637444534274271884297819835884279793947872660989833938202484926379460948893771426089370144035840840091751082124464191366276204421026155903489326119361125656304285640828713372182548722772540781366790632699420626750456699727315176516337303167761090873868970008743668296388809161116345304822607497113900344405793206583300273832520769212946480243111767114745553788804914841781428504801011309136903587783551457065553723864402167552271485096191141945839992061170708706428899435806325999757022187721144244999315526050169375111089241335987933660136546395575632182203786681982424039492310295371045681947536908966873312951930055425803930974246907294754435826046198130219055219895755039335964558393182794262502580267949668402363867076039615805301579714439673424808033045639983240261447100909979637584036096455466962838173404604603495021290164741540381357897543230674735169010563602255978493)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [921985396014036066592049157471427003081497150840284262,45720619079157228185984231255595259445895384031904449867489550271521891435,30830530399284500783604893213959331,45720619079157228185984231255595259445895384031904449424749678103983170724,418007576887962474803085767160054293742947653301713797192931484931,418007576887962474803085745358056544371881781446996605558787548486,1239259863235805295216423287815742181789113167888917834,13827801532682143024047942046662374452480255352,418007576887983429814453852898554593836755983512549277322263274917,3179184782133857195900167726502,2476109800747713465601858872746,8478200891871938438614428901215624249250705171894277508000792536259048928811964289084036714735103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 67083536926540709063988289439363289789837321231930190776988657755585524202751780617863777571050658116624669915603260302936314446562533367035770194793644359387454413422956852513927460684430586390109960217759945768703032413857508731204138770574250561095154588990870264614266576985595191847161956671440579722088640251499501558377050775483623849462020770760187807307745877063668183082964909019597630951809350391285466248402851948211024192719565685006489680607667115451540737893224303764082192860279628442609922690117968251595901429739467715752581636349763736004239793170732415345121026482990969041548367943390054825961601130997541546474606442060088335462654225010299736531632898478964515230462821801547663086597950250638713807626302093103526606312434965960036833259376638335669192615522219732699992503289267628899241804230829155230818200230106570075978282312280218482730474359566658224432178359053986904238538377356666493051570664736406456403385856123236810097031783312010227591318732506378097135542905854542917118540283766211055332329011679891412781202133470938731462889567442336915501364837421231922473230617101583028362150352560564958645664389943976075600504722224034380911157270950766970521358111198496501612947235628083962565191812911033662392448156244668288778983289924136272535655824267780967104327146572712406468938690957964179007334937433863014649157748760538138410433818038800955862773077428001988674473192955144264439360603178835965475870625740741746392825453164148625096152375666543800589502930621932872188646752254692689560621380165161637131570936564144041073860476381000783709754129204657149099331876087647115236002397318619026058706442635747612541727799112846797702477775561494275678214164214502769530967934849793961176037934796088514663830897607946664520639668432769622629551565142854454991823182707108568385676839745063059629157717773196035977299854784827028761718631327105288321850892669975672467092449987850438804864974792579638702495790494106471821644232550750322748381669934667343432594106972989440152328936057004757192269661534659409492005124306361274649271272800006992239575422408953181556364998105798481297147511306434446303205139015479141126167695206822926141999882083744356799988429602544536636943657244881808324404975137853701247488918688022585867959849461003464014148684088986574847676952952458718894469504055726025723815545200554389439631222967846188544728725572587907178519907042370695051727371069050044918670534336540496732761377658240905511479951450329517463422710001498781446524183847528639074789995042541107483754775447611416781553972559969575751349828506889073536528260298649601822292849563662527679592694198798089195064181381045816530489153978163782645297787802718273676953505383476900824599183836719559089584)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4558058488492598796,2505892907718823536585675253262,3268298328418490935280196298255,305895129273795576603452946,3070293205454462146271476524672,253898044807969181620760603019122353800,8600633083084024581014113005086393,2505892907718823536585947916044,696982703006201152764478089066827624720144,760351352961083602718395089872676007347485684376938257,297422907880871151735383833,229719520423795522978686747,72217831317,84415146025286791021509352507558471578,3179184782133857213492353771419,696982703330798934585419080196373282269086,393664624535472,28042365964654776919986,50021979260426796354915021662965329788984474164402737990576060,3387266301803076757033658820541,6228798283457196873472418648042893633510283884733345441772,25151356629110853607109273890433007,3138925056693471419845859107974511107034830766371102959604,51026315538081356787464268183341783999314545653775464777263100,18510957988480442120316942388229059393663346687]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2835396168677641552756197314434379305905924341588158985243189331417001798087760032198563401798305578222347427172028086326978173645677583783908963976977018109879855473373442912123261222120375079865933686124383697922496710384708867152298445477734454450596528361830519675380238327239941173177071357751884688557152807356105109230220415905424422323728526655831590666750081155822552656141663276802430134458674772219250178364498277728860859477589598227125098534121616448897673184501055874526335720174957179495885710224848388159439565013161239745867153476768140660882791269207350741661371966600484167832807006721377464431304322236051674343494994028529739341942418045079547284917867163219775954666738504736312022988792398133482625164335294157925238137127252527983627243029580769141382097329797839832222480651664149848432529189933327519357801973479228031807847128626867638742083212332085008410407570696380189846143379363585116218439826301011643911934963395876805745587243754591477401083454691080253917183822218980860694319528824410384381794442126583331791239896963072946839130567236294757565239032731801911273621273155784079009494622725962227746199460027994961611622920492115732339566257322362256316313812705028992398021430568632413297123252947742636839006791418956823837992249676748811994493825936573516514977788976951886144421456673379416885384281223601459629613380570990994914653439830402949553036177793052103228383326046751109566459638773735235637157243463836351109650535602171650517446195116553129182661374062127352723579411310535180635998471457609226673325204354346250355519036467242536232181027953775316542576336934828695677910496484968676700307199738976334078506570873219874534452198312225964916368410526470638331360376491848320511907719342984599263256313320843252515493400264071728603264721455076850072865313514072528032911492201583841107610052011593955187570393832957807090957295251499521787992967666308452830020243150565974189750400715327956579288710770628529233285344930421768930336544730819341614134688823153612506005316075274792003872776496295174022698227920790132628194590018616941049918011356700390498901287591570894610420786346948199133314052841946755496297147985660689978538368332124091403999630088057234402378374612102487039422547746728261836931671613493832975749471586769273045694353044299564374793329274294900960820011596291193679537802845278963980276247997842152758107536755549785155653755433238006918550170976214500845305121324872559557993128817988895676396812876388027480857089505014393737459003432086421467039538212787356894350260404941444523447814553030635691323186432306260950817369577336291400424284177548120465348928354531713545686829864355516688459771533857681871115599065924780097927081680752389072779518396509036960507909287440657162335737599539243619197565912237494980683926544)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6032453256303929570597410307100130303075911583621195311111,760351352961083602718476219511090614029181473382082681,642530212165224627797439172829179458300103,2505891698350282079590839757068,2505892907718823536585679481179,3424318069866188593587609132190374266298048494743904656145554997127679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 425570582222646514952235790650427871905743283775808472071122101562827711212270528771986612948546882374364150761834164147114242961722090745185925581345858692346804471779144313862445385918065028665062541457252791518305272979213515742066004590668517870646306890972481759047133631771387721838260721320584406713593135768020699266763737864033770591985526098819844420837733390876977587670438946441623353423176701934459091797788731697434225360404453041776138068402098257627137540828443800052825021739064367523838978448808911590984923129350124256172898952633542356625449812675631267129507528163747459360198732863702059310030392759395162849352806864065841867053286324937859696487088301857288874769268668268261103127595587033051767478262627612626975219939190913138201847875386224342642113443894139306242952792241964399187688930230109205416690267769060201691657136816493890687358182929345828774901608331744001972304602330754675173341631921096328129910105458764382894149278360084475236740252069779007448044553246265850630170256459795028470932615986126256184713041821536731203250258857467209312862667298990521991734899824028711022200323705930489965477200396589595963893381244011703572401112641405172501505140111581268552491702205882645302283326153272441535504119145126382955568223631097874004329230488124768663148586431230424089873512822481390846956963691768117311309761608478683350689863723762413015244912051884511771579962900098898979142452714679861502960777912707742487194026791843182922467719404548870803795385118161439160090246832596532109299433770990124399228628373291996328613028499873721439908594593884303391291541356323523034342960985136199784570858639795520969600460983587895411867997925509053495356751809645621162925503419551144828373960023482401752742368225855398289469899863928898826437569029613331738923232194164699128372010672414821265648874163914568050685541296862122207282757484061767616669225247429041888804510446391900519972012010159889484438724929573766319285092816118636937525185495177645434796021490148117721882547079722915308445797509677366137213122788887879762787268269320424429815286257700868034896709656131955071169801502688305869059980239382373074803941691337809089422656837431653606279081367801282069821505975472100425806378012383705228136681317650857830051143105711289645900292908749471999170247075307361410898671938432917034933056364308001769964511441915323147292793073859859383258685402446447138722460214042068625592627782656310813418103452784117745694005316672847479650875224655359750529169855464130274266175474413239061549116882812723373222745978220790918712035333820396639700784226234470503360697464502539846160953842568187123050595716313266548927991178993419212726647686326555078713650344302087656932164009507578286987190169570222366394912)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2436495720818999346603846380037,3441161381785053702,301058836564314606005332555,62276402098446836204821953048224699103814340373698085098269265,92816327265757275722103808965038937574162696120949,9168669325553289412126479876532858,9898935108905744071087423971830410,1393966072005891316005288405443274258393799,112484330184,631635856185367139739608831080037912554187,642528218485460509437607453847659352500940,6204278354803342651740678856472527645775058073579823180539,419652679073230519643298677293666256029719136130683811879642344201,28272950394577348311286552221691917866889115979663511727769839486429440801,50624531957232498571717838048346392166633722107460067122883383,1867717380088295284506242044710073562408243238272580341233735219967288855699008387,3070196483124643542324197960580,28272950394577348630069577273959688591267760595700188580074530999668452257,5575801603267945923765754221320991539612068787,824292784045753886134403398306540672819936944632898520495218634957064145952625393673657808578640849284025,28272950401159768912624538690253534820982058154489345813832543146190187488,93547479525072848927917097897441035185105679592422,4697656369363697715240303823683392033341413032440506998704099801839240140036541637094053747436997407103691775]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1232581103038411241859942503021488337975889749865018346758043589868120899438373244443609038807308836152967369786016893548399685237209858413796080073145245927753351992822390647996730473247264253574753127152540244950279701266717631736283249231361891272173437499497053724262604783367543089773998150444014238768042219307168550952342983012482200303054637724421053549941791271965517196319837841884741050249583345850767857762186285275866770137813618653670910973002546785832548247030763876034014769810961919617480498257133239017911241250667371605124568264856349233788811723477026890897047297870625608694474631206533332216533414756306167229292555507022386377997767106258678945289890726877131617113914723841224432715337587186000374255734573951801310066515788591611693442495604324291031341565244761766398927593904428628525987436207642924441809014461705225979000811591203094406184056733603967068558341374666410320581764508001929674991139991642180868820492359024680584250637168452706201969184578921322710588001875656647546289043526083032149959487529534302915039774000246262873712413036786452873405947707412353361420329921133275200047911873134451388886882175617124863212181502312516715422403300021279229897038493461227428368537077745852429669485931061901192411615326429802784549200177795103247778780225550497990893960119321467928631006033867171292839127896573728457704999994020325691830356753183961976702891685301166985066362765851888410423341869063588952643221806366115968548942698758407907411331086978134492232123534459000213743338809373264441459798384304004608126987335650647439027175495718852064782470741554734414079732020402561632438583726030939016940327060298498886019539709786229036168759766207911630035560309619067898021602629154074922557551078004139790754128170348105154802065022862140874409105154259673194740718169186389749958637035339851849604189963103694940499770206455843367479676330295179200812274817212789584421589563974826502122620434695864547697132804838085152473249857856485270740404935973602505175051333729569719263008144309908386950444496517179886347248759327827538677957316127765027508958332139176969433626194384471043803799625504923876140972293053180495921250084393364623691840282903333618978002985920454058268083609639934425377045962268913486977586596356110617257101823190255729623699436637891893258438823960077027766441804839027598690900878278750789716776197542773647772213897766770476861427667891093467181721530886147221126213772213745797897821701869537307708439085882584861782080215954451108010581072260803626097790379839052062448218282932080808196593702421501954360978431476629850952516123600083347427328543658953980287203094608115583951640146751703713055353034031376129822386182533221964506410650570901487293184124708240273903076282338296639319943656032712568506195012)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3397354830181569539081439205122454670053891148898028805653804142701684,102284045429,115170389110,736405378224553106090090568076070486402106980601572479,75109738728690418756195016480969272448,106041289857,313125069476415562310036610,108808341820198209905568899,1747731447442171961022563767707703599574163,588049140975613677539383123599038117719207,308310620360366529175760040,3070196483567473486485089397929,29856974723800044552443613613894827,27941585686795167938049773041405622998293720903037969914421764731979050205,1393966072005861603024280199687984817614051,3410838096532613273688448792201691218238342099444075218290386030963947,167491895761844033225625291761456164080,416362072330641268760975383134342420539999371571743202180602932696,4697656369637070668817531966889347555294904270529047099050621923129968987970700721338998940227359846102347263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 52961325211018389891097060368729985819311942255891777937447715926931777376523807938782935040070649585884691641610677624570698091763580289907223593101223480150833889769864349531654328359663415846351573294262092707374939392900960366496195192043864647113252642363605118538717456748124837443293763924938361694287741070322974363121027744723969239654303291922504650921043250515715005790973097671293127908138348400252523651923632038174654293360977170331240489721346360445820558730181672930990831648085278452395406449893146789682236242557495543394071940559270902675981616867139933646627465385198320685931952561830615185040154143740311729796843152939787914739739117168693224987578004119972311039637356888340972842201862217598224202000530906152922102865309757520387020716835638010765169087592997769062115760438805491073936728774772801006704678437331108713191556792879814308063519930188579974500451716131825899538588883740573711379611344429309987309287605536308943468225432292125228654578360359468793635042279807925338328489278327339868999001633636952230767696027072365127846394131246545287421201171301071191665988754979030943658930291697847650600572058831367559638202178957648835599727401434472566270132808475429357398269319763167387972869321223282096197478062917311218108522269261567717733602324780727974693347553503943553469774053356612703374729571706625164779082928757452271933301899438712338831692793468112719280227728679705107701130914418316829636533408230938795987338789444155403738937308400378084013779905983426392411359915464465673028930039372955760210118161519766213837516373099150957931630900547416450817111478665667382002334309157606848118312722173736476826796354773083926560890853995155136199156577790378460923139813781033359003724527516301747046297801799241580188057548228328538660600928909927080996207540216061026147595902392390389294797151208298895191105150858014076084908879575617736581808462597776489813751065799678432018715799751338741657052920916879747866196591891817835741535434666610234087890634780212177915452371881656380662524937082125395918459283975061600027418417922344156021526564856209791965809204997689179391222318064214858936783155336944854876997329727540228880621729320059448220680246603474637002865691587140440335709075418237547484083968388919612168267413221589604728187667622780673041893546340833534613002865543871180436843484932115859298488977138009261543653191402584118550255887916705842620883302841040161334970268184371436264438245598509770886971110546402512316206935779416625274378562385745269124103530162819269794839161762557700537622266974321332512187610954367872512145951790868520440184925349830855213834152106701070296367753596909538540148213486647566013718678024561986876047451831737245882185975164304489434401401393938124629087614)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [736405378224553104760862572291154613498299920321228343,170161874024153026237221331964535844409,459410703171527897864089147,1388518230740618571661052367214966217616964,459410703171552091414867526,459410703171527889273859656,3050406367162404153156858981962,1393966072005861603025018141508527773888124,83165027350483895941333361380701470447927381085035173734395589,111411244756,86177918677,4594197249559834326,6204278354803342651735359023802556905252829018847175388949,2525698738978613970200258129687,6032632858415539006978396838534061516708230471116265500452,960849642022630417811289494383541572701165391170121526,16414148895325297148329633801812351761980862268,51428050049146104356344296907618482182463365668614076290183099,10680978268856977168915911196721875594325020896244310183729417042469622893548460104065889030090704,290413121781298101105312710041491581673324756279911390129193909553985219342335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17024176604732525349796232543660347961247100749450075907864392568289856333404396531106544886359810994153534494277486052013379538443330580647073360112622765208903062505331076641337749723362284750689826247331285121353513508972026259484053621774752913854190977025279126373175768270779360384997530188070041869886718290057889273541245929985777608281675073636906485593887532675947063561883810102807352501578841564502033700105337380663739330864494838074602525801837060410221093559407635730793728329886268518219547908324377856586627844621503684282173594178649021324012934950481215058663077659939704195293137314176796372779095993750030334833935562802535800211514772441030695642310411132059419768230378564567056127878729575177575301816227607936890871549942630861011713081968100887241559750502813043804004731044033720777084511962015214386675917056790625865527160889822087632766662262924368432964188378123531727240604204010696066664803524393264026083218076633452016401944831095564792760451780581200420201074033122743094259238094453935067222544727263473165608614421709746809540783228227698440242105949594268965625145541013587494802661653075221338577289202614081095962784319491388231129447515483711311119957290173697879339384601382447450525883410870903221858637577815473989696292337400081724487500896767878111048432782867897583000556356348180814298690973745627508152328191495660747384222858055726513859847233731278570082261687737738002571656316146147816022258592126123688713069024685152190277823172237348276397069145070092935005797017299241516709439739125937877075116867878937123330074719048741179630249190380129319253549324809509165660293665669999046800453986175426505486030781804066472017756329523262587951652882798318805148979494617543657364503784566864430027336160949757728705027602887163713587787808876023034404036587605486911767001367474262167514517299617460868701267716800775919382076649551670380291730136074479293005058137207151285960347371520447717212500602723003550438683351828313309363396639188587410089366863037454037661486012230388892753100941504893237673709360495121144945278476532692367552027658942788026087812567589432331555447584024790808341697947780068437845864805722659288387096992548514057534014519508677118463102975719514707836696538989144171515128100750660923392979955285731844946042296558184086861648344088535252265218172827891810533436580043260315939757814763920494413233055340501230326148448142144492749492048495817295233427268431583284733681253381899099304613448787437677115684769253325077132640324304678298592724014513583749529549252916427172200606237995990534263846044869133492046203681122859157839974690557922192742680890046150410261337021483550629437289518776354882006024194459597851407540171278120067870370615824982937807077777093766365806069944088)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1747773322424286366500022733507257425113154,107114836045,2727363278340502469417544589505958903096017309347478016692765691167371934361464947,89893234646551892183869372327310786626822981169403,72754704654,71786506460144258936858119873542566160,2535534551182010452659606696222,20771653708129330138457019615293875,6032632858415539045066095667158986389817647827295881015784,24502270023535241852161637049774569,631635859755516942799583274856517872202222,113023103471,642528218566996242961017271830360450478579,4233131280426427703989666167390411794594715899396930226444915747140092,1633520869011473447063803865995507624391167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 893129399768455195823713314160406872548198148587205581170385807723223428727245656272187249391734483875341343145847496814579122529740254312358749486707647856588656516475593106505774520440273556834714892104571549824227160003337922500474906037599105052120713841550770603999050824356508358531525305157243850842624128272317760277849842375234468404922793036225948374912601777758475232353489840822139912516923783531340842324858716690342089676303538981860752233935547276052660295057664151967859327896849497404391888965970073471067577109855784898756099255236207823315195486870802205822815445618348543470141594702479258968539409436136770674858298833455557264554087345258660568350167322122712640399599570512742225692711200104683587603049942288312483648410002236462708615845773711301966690224907447325073662823176508017465281944557194806228791764925724049405689412571631158624888640968981234605758534892984734355969694176569653877353648385130326811818653577167655749577703803497801950433447199974358735222914060634373188700953290406128521619703221846077129662296409822001451915225671481627238629820667933956496408936525225972296286300754886035755117837434259141215828986436439454731361773177389328074893577721201340309066699317218974365688387367881726185891363981577643045342907693523294082323950454950465437518418790977430130402562841886397604590652474094672601282313638667952113936499034669014330526488255223964921234655695827725139633853998382481191735970514190973356151914840713581886810295465353056056345888162144059911952568229897699489117106756496304304093270839709864987957173271305340285677516895100103844050783120571612024713468164667851791208732317372288936086677747576533407772739898040427070409954592510296884126593529981125242918274061832337643603765017989182738621467163859007298401027551063988956945280317455839575310040748366524181164839607866000183719509035969646383671208500943828732076672583816265036772787752891381957431345239992731983419084832629014018918016195018779461060492322004225128012910028858812823552204946207227374414745157363718159145404127992258930637776218794231466410073190375944534514096034988994340408288893720087083526889023986508484350189032338908718346209773559609597132131845143247077185506663013671708563329245094545351489569073274961758406521317752549454444340857567598899144799186331355573020619056427054193830244823796177951522732380118138555306633196059080529356918837625588975894170394118861155876344654348274273465100975206326922042885364253833736598952242107087666282366261304372416332390725206033295090496186954009607294856034565012191336408470123107587535586759222326041866149945966876346828905132436008627208630414694168236281096902818409111797756497281381112391574017805564498084832095210708470036161103453466044506348310378843053)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393966072005861603024280199687992602735132,696981374102783361978372308610254248522286,85080734004733915321735863648983724764,736405378224553106087169881244993455788280489075159825,3119739471842978618173023204116,102285619989,83085918475215906520611240202051531543,2535602259293131190784246821656,766337663667667209640487897263326357165684066402317083,419652679441053400905319795465443461051327947264615195900692542322,86177985395,51428050049146104356376964014842892288254033646688446960251891,43119338835974822836695080267181897560535141266421,84041607737693415303242702137082943968221074895862,421300394028679831359586750813354605469041601790004553333118841855]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 351939614202328938798296425139132848254444021078395024046153189632249955081352119508259067135591510207326241108697648695053879791373269353084299010782398612957059867358561814407462586746564256676536484645622729278991961361271014981392496543571511148487132207550824557966356740961452708296375563140813856251067302249305903822853988204873910464240018879096789676773009525361879025491289864517485904724279847105098439192565197232482270523754787508633163797690427918541406101008698001929508345791391595087492405213768397759218174709046251952742941911176729803433094821987041301020171758483114156392165570945025776661725160358466251484315540857011277341941136056775296574846597288692213463696352795590715144244997610161164906354887029275925717135894105856480339274280581146161869541850869823774455068042791296660572003979851223187541814000322758656653010621666358044838890885815616320313385745834226969707761960225484243708745144131007933777776513260773566839450148628629919107363420741143263649304702515322060791648051225424898405495798389378453325061215102716365441676552727790529278923440035015492330198020626181664128286938852119460494635341326268211185018943571061439330338385796684918610749600150180949129464312905215430117102826892592583806935062895105532650950288867264664122627316872361945507711097028090595123928454636175666549412325856204151848938620325315346475360864484592167344299676881311360145234417977958748394245764661713315905777627157712561831378421216487827578870924481174321647348333802883953210133090280023882806313315830574887716464357282784409109290617560646814901936528305173295644658480481270095918802134022821452182262287615892282409331718589235360993307940281248841539889040307888797275894421854357094214834268745757541277007069603919759940632673732075746137348658478849047542399325319308311901660813495448831090341723862564664092602552364124189182840773168074141694672792575105544033297321861530730055230067120732979195700301395640573425922797611814624372765987334094152623834589590336411652819646278850497251924303461323132087930950805247206827593882115002240070861733216722601490164965639623289964128623801005159104197824711387212056559809145627051287483377617706860740521401188106958886618865134085585727636394881482627075217104772251037715806640512543895049941269847764037408822503871517786089624828775559648879044528857995826610446063014986601782863855703646469611418851219325676825501204911906381088995971752278972331154244859641291181461781573433564075010033241904473957891774414897766209818104056501727615581692420468367044745101150586103535070156684786296902859029449709222197923523522480905036194362630472972962898961045832210936809524443628971126956462670231178841755505338488197884544408268017900123236937528329774358642762023816398845)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3179172683282165060019737015390,6277838140764905316940547365093126493685239917892829328545,696973397761173752458366480077895551169701,5575801601938799057626507395550368768130528566,3387117599499919468162947462456,696962762638974782829834699979535342908794,6277838140764905316912633414585588711278043863729092572626,6277859093584288593749328416464170612131464848307037025755,15255049193482736258607201758873066147771561439,68702879257152825490092552210412928185180731332208303006299623,280279554032872847959619916563961112767816721094119917550669699091994088879712546717843835140376382506170228014606659158734157311]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 35411476857199531156009276170315716479070460183267885397683784427946975602262245396086402580574614634517291275729434136376857466840585217820740273400873748801215590262952951751184459939402595611854902644401251035142302517340980958140578224789999065056154097491945726546180934266522817617797266744156854491041989470910214296566875968434677470739209339328295435585869847146796867789326750721846081113136060008237090517811974330237042903339578818991712111951285830922837845999091175960823972981909234165199077258874455294014310565276480777738826171888828831754251985649563027349690240807378734476732371815441488126320631138238892337453326768750316527199401830414561180754515877796495798252474622540592941560920386570847547424412984633299627676358855929009573105652596860570981205066434143375760917275534686499914195538917742391625866545373458364531450080272025978182994347369230059552824259088815835724925305303717818218250255985396083471603909636315035439210592654471133948688558542579162188434344709112149518574678943313509909686041836405849645381499397172420933431966334203813589393052277485471131492208031525422880191850712154808650944951270822062722855614572793594870397662025020384249130639678324028216688648109784875859993609318485927861889268707989143742262381980884915716269879382402955403387553532556416288802449146851333521808271058999220952717261059885001710838874291027931831879847475028814795549411036368625919113794229198388882635255490477302120133469986149270021354515390854653821217621596620114286167291654169116355002274128756140110495436595762196400259741807135831768060614096465278816082311557004575166597580536625705964019491266347702417294437056787804074793695803500590873486823571641368623643264813804450817289247246023610127343162557879627447716871840593685570308094844159003857801410561297908788845120942970156230308228412696391292102981572449811337655571050838532581441325126299426119818070875778475390289685730791649924805957441193131645006220125489152092560789899295574793811701839411221002942040453528685542759088859359261873028183513136257338186344678778255154082972395195568826257526197222681553352047724911965042766417400671859379388040777578188801573635440624043110071265443351591448020255017179364872965554696513486073176861147724658568737580015590505119210551930546324200555217499616062954730135140259279443954868461801726725528654493240552274472921572547264187737386474056678554840609741547094364242912776460144826033290324824005429255260760452075403757025622400272343456844309887111545345802004854965098606469286984863880471707996959208408677378323661981901434095032367098066751957464430628078451601653004437005439369989909095474110708531754267774654589567249499999042902596801426396309455614514596)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766337663667590981068436696116404871982169892546557506,4594091680337704515,736405378224553104757941885460077582884473428794816145,664302963572076130396118206641637491357392,2436495720376259463441191384837,111947724595,736405378849017539087431173503101799054545889956607869,736405378224553076843991377922295175580315278057027545,3837394576445683674,736405378224553076843991377922295470854338842920368113,2608873605876342582687722120117824226592610895260852952339805608114511113490020351]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26295311434053492410471846960743685329978312919737342592465252847318671860042414252777876853082816595144124476167849330614757470686108756274495814074171838337146750094058898517150118256206587844726449742713895618925110095309586025584833118633896118241026665387195419125115589791512483012414531510956629110480821540015255842963174227766278508351756339448678038082291530442320525920166187360815308823399982861892622711996716967701838525468177880150884018629200522674642248156924557015300726110404165020151593561365718810490373556250253524106742707008818858686263205621620071268641331512285703606884497829345710718494900325156369943009617821906117292712842603090562215004701256386842656596791907724395323100464497764742359929687964399589743770529494648908440850126562667445489017075494658433817372867220704367560661541373549852516548978269066078695677381835438278413234600281087090409898705689675062634838106078483394395877646718371039348880598736116607491865391140581522375998810244726493981191600708576971098304293822076824495237227867435486000670009921447113326550837161844235725807792351852307651814296081435380878654995262243829146767866435907094118481928896607139061294845103083121814331127506708136547669482924042481307631406627008132087372450783603965156610877769806285875196644520864656545830638111491268597650508915507892014645761052421849097745148862546221354874708664983058411898781077629582469917972834130022978446450711219221766110787660380414687918797865576487468646253952773660890216259668369277516961492180788430737158957622765915152104036843911812314276723902802747422427481518760711361773842946727059855988646838568980168053750210895073633982408199990214701709524722993134067514466121475346015300573999604863337277210610988664270309181992853606227607717798692898129338575463430961158997857496520852319811431618254355689178457466444050580611833037595801273517560811909890581759495709795876754719436811275894624680581297903641396212009660066990280829351095659618659470914404307797433805710929043288118271090052196301467791985225909534801803745485820866459446549003063072235982373940520719387153145368930658860077431818127471085254580948191219512271031269624223412612336035055727640761901221534382043855779500393646443967179861543052084555328696536885453111955913041184875300867966411465783170984126625527637555094655515359678570168078997869323624937051448330982061966803233064108459168036062884954677874197471612825858160858765711047982480733375208632940934511111610284079907221657324996231748937517640365620389153767937357159145425889249191331544031723928580948694463776662235220274261159435865163498535182963669326493108132837564420801449203601435335215598632608293676967275922090237412905716727350261820799390203334098427837)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1328607263349584186514164822832150037280896,2535602259293131225981238655105,2535607095586705494856107440259,3279003203606329477,307100218765186205999904903,2525695109101813856376252479625,30019174585553181907322048366590090,170161873954822339850827792395515410575,20771713123201273769947311000172691,2525695111463248951900774840470,1393966071437904609267349888834054372472989,20771713129250330969517005964523680,20771713129250773691374776335939748,1393966071437904593549247964258858303404203,942933098223581972654421611823409420334458030217836725,115708180662,1252323525821113308850080198654436314691767,78432646458880715076033638846721898682,84413118002231678505266880406065494203,231611678348552994432374354677871262296246341532215907023125591814280343075030,305892768721132872779905239,96379582680,20284846099372637051291845802965209,3545741969645007531852361316570,3545749223199817133236352661723,27585275527174011430884148840642780,51026340058018049525286435277832927428269051487425765735020873,3733781910583041524623104555339,3441134987063933260,3440877671008909646,3793203037191682791817545267535,212686864998865912905658788873795647824,302259202013680962824386897,20203726429768160349068166264699224,696982703006131824495057818981187177658717,571756618833119661709207629167189523731703341307935088,2505892906980899719446917429618,164179455498216199022476520859643853177,957899971651361646996992392136584837289429097515989371,3724022261739514547530026891645,213361133611971553575019157083079227796,7847122555174921304495582102251978806248394548152851151281,579281887903116234409292450630268564555305263228242457319393212854,23193218772739057254490073275923849692463783495904163720673059850954524799598571960819,4449699383656233463,253902588107400971919810565182718949887]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 12147130621561793246675295946560685887168568895072505313248890357169480413722431486144208269217762405985723107207113335642141320503100419898840087147409467585651405993521440259723814565556399176650277933856395861771248118650280434344867920119703943405997273015241227060982509106537425583056082960998019690014605040172874341453311244759268820805150918645464815214283104199490980764422022148371941147961375627352187626209659893176906963488837400487982547120577200899607066101655306906370027679678416399819907087280467636787878751341184335189994579510186307592412638090465874618853703841621444140058228564017080561391328490727750608320777265078770180345284927905893594259511705458125135669692811530820219774234444929618088964566328121734385730609806832878176905372117776830417741221440643857507219899077403953393827544329112308918168174093446522419442154428037358578541357422535524918865269467884939226032671097935479357140876269449349972497017596505482407749650471109247548075357329302051427307990619747688948114584711005558507707636954256789318817559176847295921385899622336371490467283569433196961128626789210256128321135818818430076457172756844287473607382765562896852538739931315560453536844102198947708143189821066148318091352924858466051620474320338382149850421587030005489896595383229485428703469421670528305881387808289294911935987563509642728309588390913654411467491276224585884638850108281374122345203144756114218300864802490237878695451544669357011423384466380747418073125355901743084812119527573871837060996314400123962838738929279104562817748231665095846663375048518907480588678380114271906612824792882504431471120735181823428198428441571082185343769788431210543594937267108849911726566498505458452452015916392886250241859140614881344952291365539487641786500885363293215225911674159895365023466241767653179564027473306858685084699871186623536716374854195720056444582393126469138279057241031191393422803074047016660017218206213884561465293776598601664921001859592380088814915960431781327004706711642818024818864523148771105276269327082756199931095841022962816289732383028227188608257416827059339260470312924180168450667858506897303972477430055219714001269760713259124238306815276171780355569369751980007209998619541683648667592259143586300543197106473757997515573961704138756376944382061702378781909657200331469467816538452607369368531708181488684199926571666687730618786481628801749696778248218462600980654353704018781255016828040504745661548523884509750388984441188346797354173818330551002847146013819222055011326826988926971588360136971662868424038735413771180045194007360866162116084655766544437279171679944887863986837508040243813871890049519717327649942650568841905706229031784162146036524156625416797526145790441935240583992756087156236915204233392147578466898972284949504992297099051809191921253082745774708911360755191483151976735840765)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [90258610181095901517754582452162010660459846187541,2476109802223038812074905942566,4449958879138986675,763344873689746624621011821763075294219725111837997933,206051029296172733480382612589713800060,411425759525933183008250327706642297261760454171094584469612280783,1556418339573577060321653183872077596769397471206008669506259911890573498260946946868904737791]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 163378640510901639802052512632272611539471069386789100497091373675724805399844713058663713645778682536977988658647429413523057012906166907686334189025902998370697335097398594258293770965087505914593302102734283656670171245679132839563861828649789205293819480948139953552544264782772402051388230883700204111324459138023204205620243727109564907636855183978776456389255716087886500655778779045897794675587185289459863025347302589224655786602375516117855248820303092597169781144541260261119255001244797604989700478021980982660196037872196279296465538647897321640268764166225131361792376944974004043045932261612916036283038233408490351613755560225959521558765031134194123909425631427375975983549674005497153715619193991582746041871893344194508714678313649909674237352901384858644232439126154452689306655799271810345857962586719990306201648105047634990101259541009402200828782733432940905635962458017610680720765176161997810089633457082541373930686403987651816573363871489796761056910406284118749392059897080469554803783475767199428375390406043935817177685157622604958388617095545419421006384185563084548603028546281962316899424602766634460173018558057133468886577101836982249580500554180836808533712801938224191701741397624545211416708355684540816259966532115580136518232228483920651448422409731042863875918616787048404569515042298022303291144635848623657165124059022554555245305889683338586853896858920993737743514415260311766688758554043956827560496811778689447198555400485741891225602286227066284524071424326085981618081395154703605183509397053312048993765536419127746506939375275365867476121563271281251097335820601528352448676454571745073378618892904133845874127994583000598267253044893509421179582422819201905916320474750157661984108275243198251189027231055563582311527350809438161863168659213709751539362429003016141307369988447114344316320467244559820979607944022169889517992158935417134832588977880342626534457788151187137577683730379371893730628818703210636112203575574240922065281352045684306899472073241011877091406796414448174189948426493192463452807134131958823181272253844486239595828286555492466492190225122078475264337925479524075930856074136281328093981687434832447633024699441688197824799870608603116108463162551401710528063692409714194383784780750669105194450217072819949859682076234681356435706762298412309008965078192633286967873842585360182178364169130119013911030899157227934472068272903147709845425783102531611460909897851198457417668104034294146124428628198254187969964448138687029452727615258069155325170248426387408715742545712220916677299974461934133120757329177078879985198433947766076818059727854656389048160335992180218476771204051331181869841884562692224830022534229737915767051573040118353407493535609469680491005)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [298632719882923624488352884,2476109802223759500195002760309,1687964715001827585640003143300299516525694,696978715322273208258412699375977609837696,46773628239753619989043458146156486531266333031566,57850286539813209783440,36454639629449381002394,1344958098062232793540574402355383505927536,4558164037853527409,3188933404174859634,272502124987514570634266953187492838774,1709776671412798657163530826311757879655801,1233270264150701024643830110311481227166203804655369603,208702750844343544993996754340237458821,302259202175821545871097222,30992789678530975436446940519185799,298632424716995254828842378,2080011867345974157466462842796447872040334,302259202175759942882901392,302259201455140027139866001,85080896432399607639446655659763580307,1328621885507179072873251113716301857439125,69064293539572116587848361848275569286248957623703,7700179581607436635128629669801687877106157874762461461926,3387146614605051960194824256937,4070501601268664959395666345386,16950243347468194115653557255138048141103119789,4080430516551395453287108525487,677997497811968561837310521453008289688186116146451149395954908618,291384773442015392587496907,170160737961601824378084030306925428172,291384330485970442934992333,30507190368170103677868103079574993,305893801954989170959236562,6056805547795283637678841968809358742809982173391350382048,1227283948269800053292459452204080452702866497793867249,114741705656808581752764157055650083207239662288371,674707491684873013705495158921234945838485539323824527884734414335]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22214266929142736980409612786182403694923966313481676377687310340202684093618951079418863099437509870768740467295534233023148566555022183811443594146189440842486288535979520594469936894243782165607221570901141439920850046804827318922668536929845090901486481348240759299720366098916592972724235371462538601920053999378557118312255778041561588848886401221353352499717858488634277288024653306406801029974443036347096229221548338119256932786917539139616356314588398473198126778647520682014514153355624176606454456198423023869442679528535853861652965689797592847321584209889079440460834621065882293256520545454595452746991135995089460896194082993826487199607368021289224196395961831607773687009773495704101943211759301034881747679212677377069671820513643409558817359665392945558935918536479569424714554894116581761909443881113176530389811234464292220495043255198632046209254654291254640128829322416273911460484828538157344061337674481447080956915815191939950779350313023563420151213523507794686357192487567402297402664889358192379379239779437123042511466797704868271766506052782275238594877864765365823726399090543680469891638833589330208258066903401305092021915911573104502456300808794228085539901079834579553069221183024639558599801377886931870285602841165455973612573682747916155204236613983000965425837984488303577551509979069721299854172226743732843240746731462453732888077142973623580743330267754186972856935066251113764029215959489358941103273313539594766460691617544810905891494645162625215025469905695113154811752703571175928174880569953869853374752392426488876078633465099532893271767349284944501002160316913787241792470126358079903569249147447180005100234336252969726344334505268718684855568788811308377248508441341953793809470992140497186731431720186631644003758601756975083760150537071915515483672411071708006859740918102450969310149901598006673949307725241814445542569065546604678139353449977061874920418679613525339418419039024453268640588736654799954371432545345232007148058956268007971447067843562385141584359263257511260852945658247578081142877966779152689242345809325381605332635485692616601159800038636608864742928061738137746439413543250727614507062162231916598182354186549715907463589067900284600372258827235384002646814297919396296674486825584800862749733309638277256361792925709905581844075572014518997981790584792353375995461257652622215245694099659994978851005303530230860804900830537753827897040143809164497251197453199596963175726084911412688287541510509852076821010687586758129243786051479170967336946762513725544935629175326302403236323329508898402901723498549442480165463937920258929254263560055922269402079368455086560854225784686969196134943706494928287532388772117471430396017349175153256588374266001750718524110770896337127341858135744579860825115413026509699346005910371698126745489013401740834600826387217113644456278551261696093725219802931716759215051417512016073907197889827696362070733755944)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [406488642859884109298719730355523989479579601484390588117119024757,1245242880389322186357504486359539926188499116819201658,10053910102033458893395727403383364992814758609892006117000,5149958712383969193095874798431230860132299669343178449852647628750494,3329954960299301845751265828863921003999074610857346832879690204462835,2535592586705766489045004107509,4053725705953754870,10053910126150867587858478109423440476635765447972141907762,56965455423790133952307,9087004830548429895833728833830711,50022003780351795830508194471052795406525704908964135078608857,82763366432125068583656069513306675987327406684098793973891034,24989404407358533336978805289992156,68086423378025460602577081006811646656964430854925588321549481224332846457059118457108773599208947702,745385938804556358707787338568468595630713895198048255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2009976979066651468445346519451057873132165727054519995727476174532014192453237272326735745379679884148626004929494472957476550173217991573031122959136580976722817808747592027461947736397711865475864799704567465035354448361024252776953838633392214345759810563580025306177993414154638346061937878242305908207007754667165633855204143609468880783236497533657247033586955908345424527552357217409515310639586142465878576312019657102151913033695233398688145049921188598008046540013350441337809012641420477273200673815075316837226121188082559498101828486623577218470644478666058187156068744503493503447111524951316916113242142177611219850823304481360956647976802042166689929216223340162009353252689537610202777101383765419229831101792576255127587497776138492797528718272413208327652350412402977633180705051269291907891226580017199922910055459714280968492092707561542966651857656760384246799302241145467829362256203272830538692924988302552006432734177444337568868835232147486885518754072795677914029754267322014400017458097770123160257451395877691728110801461352252123728243131284643155001736896845819090095421444133506645779064686760662455408064150013877089933171187721945702721875512100457653141342197008257330341345452768426921040117560421256762547994928659194540353824930830485890480384075528783335287988951288991058793250941966193650624092128192750420925047655995730196963423647077612588103504566929227309916896359241713233663213269247212379369907654055733373647025566517673755036165786128161462998215316593586098376321514293557537334929334378436137188236065321801210803256476749617619620547900820854759769280998085824112335467165170151452278964828977568521534756763423409545574523277586338200135317809481133153039234510558216338996203010503185895491133720050891875391612378537750647902761002092854201752637733029579789508508055636921770223037677284229485099437380227115245258199082493088837154511319164736636800204028372346832433944217327420134239786475442437049095745855858058855319677640496993770025017149479941843400349216217978179309607352975217255271181645967017663775195886792330379623980379433162866644596661926526160406762290953439946226486373869162392232968434397972430088260913357111164358851265834290022904938142154822079909385817906571742159433920559944843475034302137587543206721628142851457358988650180656281670518513178455609746067992778340561873985261218075201458902644793773703659649101083738848652281845913775301953470146347747382759562024178658594997857283771629338100505797530678875418691626125922269844912349462033101829047195934761429453410811100374661538826378977400313791493436365777601509706602291324039370216763497683178718435003709606745415972721869054210385991129732268982240538760958974935318207368792893270637855523925)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6106201633343279018482955155232564455720531971291229339665,61873318985319084304270946481447768244561617777290134451798046,3783299521305176830842949812255,25962752021863695313052503131996194,1344880330191684399660150505410147036610606,3070273862641348312204681232432,3260933824142262321,2505892906980899730442037936179,30019224103154753232419264168443957,302259201454988289433878582,78660091959,113023041592,111948775485,113022517310,696982703574227486887171118535298458206274,696982703574187865551030903098822479790148,696982703574168051256699809261694903009351,3070233963514508496958359453768,33207742581858219573332,1137515968105344382965258112406519603320772107127144544,374779844185467209630335237,25151356648454109460826506562879750,1388516236492699362529829341733020360393019,82361631921060321014552796944054212217097034954569908159922544,739398533577806783302546295925881310740650123118657913,61632767007104058431908593509010926155087126188575138075497385371121541751691411632879797763902484209839528034699,5527195555408495818761965670938149736304303393569478235309393849500159]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 58474261242589389033536167665827052104575654276010702593298529212801559898098131388589362335269867021144870802445209796393233853864560509752180368154316446147034441253441411165854443916215148375496715900592187750124120873476077779240080137129150810433920978118599863655046866529782589288539898390553298494869225832482770378985492700127972261726517872950865794998602708577385538445965281656911080267193304497206260233604098962173644754569722463735842519606113532576025382857300651377571545039739129118115157624920927899133700926663400591564635533538486031481987594498815489204082292133115788842815226783426000747571493939203976276164568732730765528322942029810152981572643134595500601215884528144460403384185700097781953210922848031259171269928317599217124764793470555263518982981483060741089842643617294505994761192233233095458691318409259371732751058862151358607327449118098916426166060303728717061443527561447511502941020386594478140739921409003434580378370809897353284794495350566281649231727076332447524009511206712841512188617548850598616075917854632079281982865021329863404762750296445809025100595422125423026318432031849534337174658165433420828233730711407088060379455195022239336713908437460759832225148850640490622356771343124393241912792183212678095810272361262278480254958951661512915663370903619337665198887487530383479916135270250153590583422616094026114218133106191592687601244197053424711803786141545699817607174387309695985937103899245397996073057000795606112982502987623397320173911805546554648199342955650604598918431061038235298944557092024004689864005851397030001114644000382940200392501175187828621703155423150182186720758638818907763289642787704954676614542881340721179562557898086027264853737323406998283462461173530277195766569543227573479645062116987548635478015180537545439986302209933444070490349147476916526805316491884391706775032616023987443725435075732137861202658288782043871273673598983912700659269452291617498210146880955043049735382342954274191760066184686627143126619088114068367101394564311642711935583318799222635470780064613840947138904526630501563806147481620438890530781384829076545373307612270071958438876086973378978013870926852412496612133991036900684525444105116231531524953099638451544795974117329701775187118904670594806947587230644613249738129164477979911733178521808641607010497077940332500823859081101183846227223227333071683791214878206441062747312628164755490966529663480929055741364296346429773553220877168521727675841675523335831980795480206990899355326449771589827101022642624288309653297324331695301022621447347597692765172731725058541405094741559841193618534372930077191148485184890081952199729299566932563225917921171437002019861879156830761216147989014324383395778110471552147190254178865466688244302469345426304754853951775267822129475068738143880267114314262185595256394343056696520753864)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [757358562983364475497611009979794061795269529087918670,2476181137111942536702882366226,20771693327046291413852403729580825,11017896735337477416105151907799273243132445548,1143475603552965150033549138304634039846964877549519739,609856457908538350852340871352281628951422,90258610055884614992733476965569006873202838619097,10103336122059372797313195506806378612290527242371910747121,6899502389391845847865327383912807938651045068115382794698346133886528179129156021378676800408896552053916663,49620195631672469195609296997270154660962361102817342270260223]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5954777712705428835073601510964976894263970741327328276003059779434956506195413064530714862214017270444674409378511739529411609704754004531570602612730704888996345233738974335676320330212523408574355400410440007201201979594839303072860771748589372814923019660163656136390145194228837856575222445847723133055760350082470662612388862706097421624675442357639719397491214225669443959362389494415014632671719745152370435635109980934097783409248890660083793033814931503275847692618000758994654865945146806868326639250955546926534300985057973327002901249834443686788503860723309442552230043509739025314750310551616799288469938375212997113269054614158601170753080899654173819854434227528921874252841574373263365306830570188588808882929530986228390736277840569552206247544813096019499493517703993325752371376303922547026048729355207972413508388761837720683031087891476936732151383723469079444095184238929333439931951011947010695213098771351203420100934885930093551119962417484198081586333142598251854131738723309482060696974801733102342842154380734787633839938667562055019324226083543203641747002123014177045393499041060121855413443979749688495973689566918269682271788016646345977047136920981489539312632964706605687507658905045450568413071294272861302102136074529022280205719496813133210818060611004067200205257383000856652875789555186821973390291933646971883962706683741959492082886003074980958173013100853940288259453912209388843156920222361841604765501659843182154832647854851445567933076389958017350979899480259480383696506216408366202329031711931352339321441773062365549193467902152141921496212486325119048649648922530417139818788076245416651319102767187758616579831603717221542516759866665679276077875081160975840685592059751456555294574866175604197255350772613167081894233970007298057993657526970788207840903667086060882195278018333967182757670449329350364050474152582953932945441758384486439672086169643817617428648297869378193507578941367802552169203347007142135006828171704694412265554624061258366968426037820130804807696603229102748716402131021851646499896258291731594162166256731357186672617781552666413433697326570319652934741517147823157294637856229272106907225041386155919766190801450632350479987077335577640294421040545168722731107192896771845057797421306857072247550090402432704558684027121347140212548327493821834138133831604170221141576517604671275791032757166598395525332825068951854367376702413052093162627061687721170229404326577776598630090589731205226141243320018392538305523381967504890533605058933348366052717504612155459519349685828145539228049411991910992214686660746088187296057113427333294488776176489201605148074778211778013515436442370390287953517674314605082229414716599445604125157914897881133878519766205135441871940504835534428831761720)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535607091896960290760428536999,302267467199971058545214838,120899075936034176599934328,120899075990083970003453305,164179455270431599260943411406057653626,2535592586705838553247386486144,2495990594116372502409727788417,609138569201027,101554786866472840134739332,295012731618618168333976965,3369077396246775174,30992789678531565876379086517945736,302259497341694941020898698,99601335691,229723062631014259792528782,93547211888893918852326490558087535964620520834448,90989360950778638990418441758683389569708082480529,766338759793895207818163932016913275198939269174281618,766340952314025483427975786281490450908569464260674963,766340952314025494061799752560817434139025946503431572,766340952046383873938383898490569347674475676440610197,766340952314025494062124350366816891522439279562081686,89161502595101695495829985924870016304474984695191,93547211888903223610615714352368234239174193857944,93547211888903223610556261798411226005620493534617,730416875890124948434272526328023205152546983257195930,730414683593040239093480299440625624214126234889504156,730416875890124953751833665455932947845516060326249885,89161502595101030476065001121689417913409116980638,11151701211846222779353574832028935407933474208,89161502595101695495829927896430674802274598798753,91354736354674157765470434164407883248348278179234,89161324145562691281852028671873682993855463310755,10883950701362633213116693569113482288924870052,418007175055419593965839921656764686578561210763376449612833244581,5983575046925948305280283052598690430601147877160727233958,766338759793857096192825397993761557197819544119166375,10883950701362633213116702718734580441974457768,6253327191578136832137530462358002959570327733322556261804,730416875622445222001699637695353340217490945789019565,1355845140690974540594698501302446861043120,45278812949853064897940811330604344030831182349143883633190060091518109116,25962752079892577412441265270212030,1862194608564346372147537093860866489566662,730414683369989225644726015376568344865456340744422856,309517775202462680950523337,309517479982376745077556682,2720497454436795852,2386996253282308170458212517326,309520579431865049446630864,3723874771756449871246980302290,11419370053896082270756466032342572712672019926,229719520333741153487635927,19798018802064361204399836962637274,696982703330828645150346840363058431247838,730416875890097725844918534317744043234600259374958047,3585247972092790240,3783299521305122776637540648419,6228792289838982212123275616289255870409386600370178770406,3424323006380400067485369631848225448192308953309878350772664072553963,730409567400482257352161401881891671674875980834293229,730409567400482257352161560338216700203551167922193903,730409567400449586256279448773676288820791882183230961,766336932381554430852242638885598331259304027282621941,3909388382436476407,3909388385120830970,3909460959330715132,3981454775251781118,89161324178247082445589344555845156997902854145535]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 6399825266884108711150336669701620359996507240005222046502766320850634764550672988182119835591339751381841155020812515297943568881127197028865400596698808682018425455527878862127088879750517996722156663484199020966261864736953502878950725329892780267240877356653381168847179883351935249845340008109617584906637932945671511874574128200380550420924854628873991098383933434992755042874164540795998507765723924562607178584472308308683839018119587749594602885235856288948797946686966138134630374988966679468556881956837131787430437167070201993271017349996822030211317175005621723246947786015194264819747882132674498915169394814898455076124986487698084794886663488359608796297338642010212177112100935613663657043871812879409323432094330187334333481434618940208659794793771895470748493317690530979614799576056534667228379808331496133781598595603408143241297105570167302703332487141708335529777415605584961268222693276724586863577991645216710516360571900660399033043847339404774542045790009844587789304098643927313502464797085063652854471363314174913767903426041694984463630062266058540783003940986593850862092290715443414209419010169060145708461920380010835886677200790289204535792495420948586966077096369849096704677116249241502566338642424648773302914591006856302798258353585289041711401847964885979575404569617929778852677533269374856621952333066764732145556081991223715953830739750460941277926153699860892598113004342163532796878070264261799171085781565245869716263351398975153351064510303519116710868983454882015312180698530343544310651570312807846849582570610263491139592864062898065605039718115258270138205956593887561913876781462985178547815490487815064187132798425587386126023262787685894579582229895658959926979153952924950765407238752069632783542140738001180594258055984566758654499104709076424671754108881721337172060093442244722436030894166466119330049697916019550728596796036383716000155126717981015979943964696591799817155399524624818038606528312493105388129925515462757177465337302197302182460760418708477267703977368832427252066635317236069344118465134833281768569483098423323471253486152061039657522620528485570296807163623673811158017570054071347664931948082925322953181339647269162183113737379167415052560195530894092043812559153884572614767621152432307681665425160687667963750914057221464288351689196149361077999488771165896990840246334489018903912354897524946958219352516178978325452520341164920746531703098311520004610793199454161841941006426074312377171990292401178486413787226459324174399216778412968914912363737857531021977044486607837435574109747659345825118475988343779954249504336270909919926310945464340697235901663468002238645571360326739846084091618200518582481060444195158558905058434589649782439093409649914178362160524853616520321289485490666558093485552771957804576883877557272552413702720983341573545272982362230395664801596405536223912998899600206922618993721041614350952811706785183168734546395150214199959654441561309859656394819827471122389137752158231020138216541055165802909867518243746405685757)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93546988739883139191953525155757298904456332461568,89161948610005665702387073800369906284812391302657,766336932381554434844875900648954961715654373483103746,3044796213784626692,24795396734090349037063,24795396734103234201098,3981597725988636171,4522104459341284876,4522139652303308301,4522139643713373710,4017487967631132177,766339125169250095364699156840760689368766813186180626,4629977527157016085,4305718348078335512,4305896475406321178,4305718350764525085,4017487970317321760,4017487970315486755,4629977526082487846,4629977527156229673,766339125169337207650630917087407313268269345848313386,748378000529663021569067494390665309926924892127512108,393664624674349,3441027207812302384,3441027207811515955,551988661929525,3440877673156920888,3441027207812040251,4233759698275747388,302259497161586142177216061,229723652836803212342019646,285334240503047353600984639,295010370147111172987045440,766336932649185156627954373615082995672456991215601217,766339125169337210309736143834962198190293762310030914,89161502595101695090062892370403803418821651220035,309517775202462693835425348,93546988816107719097274847903237564048145740875333,93546988816107718610239525887426114776232692172358,4629973128035976777,4629964329795470924,3909460959331108430,3909566512447374928,3909388385120896595,3441027206738298453,3441027204590290520,3080589700819732058,3188867406899856988,3188794839132423775,3729294964137346657,4305718350762690146,287752387290181791840159331,287750321146750349220464228,287752387290181798282610277,229721881805248148834567782,4305931677227501159,4305861304722605672,4630226043360200297,4630226034770265706,4305958048055641707,4305958048057476717,4305958048057804399,4305687561752757874,4305958044297545332,4305896475404486262,4305896468962035320,4305958044299380346,4305958041613190780,4305861302038251133,4305896475406648959,4305896471646389889,288967806904016967266977412,4305953672291436165,4305953663701501574,309517775202445088764479111,309520136601859309996361352,309520136673969689182357129,309517479982482315373725322,24795432762887904937613,24795432762900789839504,30845982844473566054034,281709233787411594732619413,281709233787393999862154904,730416875890054164384067115393781959489271283860784793,730414683369989225647322332168104265792961461890205338,730416875890097725844918851230394100291950633550759579,2900637044169459357,3981597729209861790,2900529274313131681,3981536153337480866,4017688098882209443,3188920201174730405,3188867424616597159,3188867424616662696,3188920201174795946,4269924866682537643,3405097392878208684,2792555040958531246,2792359320372528817,2792555033442272947,230923574609438721526711992,230923574609438719379228349,4197796888599217855,4197796888599283393,4197796888599611075,3909566512447047365,3765464540254848710,3693384928871466696,3693393751003252425,3603312936592525003,3711403726232864461,89161502595097706432044507672419325622611484755662,34536394497730003781329,19311171596151813776082063695726292,214004665090040764055340759,285334240503034159461451480,285334240503047360043435737,309521022117658833593452250,309521907705524752689809115,309520136673969680592422620,309520136673916904034289373,309519841453954130643535582,287759176700890805498824415,295012731618552189046376160,3675377153470547681,268405146561409287078233826,730409567400482253363503858866168772783105331931530980,89161502595101695089587523395318217393260387518181,285332469507516692287604454,245926084099802479618866738137270929127,228505427822304283288061676,3404994012745975535,3404994008987879154,3404848873453012725,3404994012746499832,223676071791196135663257339,223676071791072987676591870,27303361114261061027586,4197832090420266755,4630177654647834372,3675377153470023429,262366420385347147490051848,3909460959330780938,4017688111767111435,3909335605878343438,310712679784986916157441811,230914424916282972291712792,4269685155697149722,4197618765568100125,4197618765568034592,4629977527156754211,4629977523935004454,4629977526083012393,91354736283882794534165588256157614827807695587115,4197618762883680046,10884054152521198532148038407863209031615006514,230923574609438721527236407,3440868874915891002,3440877673156396861,3441156975148877630,3441027206737774400,551988664092482,552017923557187,551988125058885,4630252435397297990,4630252431102330695,4630252422512396104,4522135245129926473,4630252435934234442,552017921394507,552017923622732,2900654636355438414,2900637044169394000,2900637026452653906,3981454775249946452,3981632903649838934,3693261768534935384,265991427100947726281361241,2792555040958465882,2756530665876768603,3981393199377565533,3981454772028720992,2684468656880895842,4233759698275682148,4233759695054456678,34535385691398438569833,24795432762900790101868,170824216025696089387781407720653670263,2720497445846861689,2720497454437582715,3333000207026308989,3333035391398397823,3008628865952597890,3044800599483172740,499205662721926,3729418124473878408,4197601170697635723,4522135253719861132,4269898481625089933,4630221644776753038,3981632903652067216,4017696907860133777,3981632896133646227,3981632896135481237,4017666091199186839,4017666099254085529,4017666099252250523,4017666099254413213,4017666091201021855,4017666088514832289,310712679712929322119514022,4629973125888493481,4629973128036501420,3711280565896333230,3765464516363569072,3765460118317057970,3765464525222463411,3765460127175952308,3765460127175428021,3765328176921724855,30846685441210545358776,252695900209068110097991609,4305962468384458682,4269924875272472507,4197726519855040445,4197726519855105983,4197726519855433665,3044800612368336835,4305962474826909636,3711405951026448325,3711405951025924038,3603317335175972808,2720363305428273099,2720497454437582797,4305878894226130894,4089706112112347087,4197792503169238992,4269658764196857811,4269929247278516181,516831403263958,516831403198423,4269929250499741657,4269929250501969883,4269929247280351197,2535581701945684806197514225631,2612397857966016481,2612402256549464035,3693270590666721252,4269863279802075110,4269863273359624168,4269863276580849642,4269863279804303340,4269863276582684654,4305808519037667311,3080829420392892400,3333031001673385969,3441117392730277874,730409567400482257349808612600475520272410992922478582,30506952683683298844723240940554232,229717601331723192205461500,32911261507815740491774,20771663609231055453000540010465279]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 33811865700936820098077786546847774160483078953703376240441181025927870443615000523558223063352576180414832375618710589815300383313620822008414281383183067594514757955742021912343675822019050123580644358056277209360188618920270111288382623137612669460851571795538678476709711124206143086869797719466502934181574890575889437238631122281653365356671104688029648628701986699589789368295529412561548538774787001747315454578169115514528621601716193509245795119016091123989942255378068611589576811706060887815159581163024158620163933165177879278490235243722646980043762350962453429038568149309458706906365035092989883680093696132103434083675912221186225411409678871296031454354532488877810082299066573765020151892239781569357563006360726483162256569476690464872683517022700315167759852396991579627330948979605810013625718712057067430096480640331521494164873008262594532727243393425438804001440275381951158968740524387282114032044661865777126843273470206297642618800668280359370919916304484908825759368120340182708812669351309629503712524035437717617692336705118209704646650108331859420151823443882773083187360690805860780253625866754191677823804824479704608334022020420275291682084430825496158484810766223462361040737622095862682316227663520556687666262536633377635805622796756402495718825240555857220062131138216797028235654569155797693165795546116575609673875911185329855938016313724010191490214648704825742197532762306967946481263310932059450774512822693982274131723930679290639572275675038800916364536111898335603092487827564690413031703356490341589744405314716122808049962668624180457137744172337357562524192662727648301254070505472192761781145961042803779817839222180356478905605447401253209843899105686125302299976348785782320475985021931460528686793855256662595030463747188623294976297817481354905159680019774638314824380182297503372074925752164346763605571096245945269182172959160512560721254214349130055631685152098424733644680256062683205217677479973725678104916386488732783567512611271357039368284233821947876950754670414614036830421989909057331830154941502933227317032232396989669838878061755137303594061115038838143554492356610340584355406642152290146337759915866516650534559920392062154039275146787840189752916138798007855880896750722430664270433770032094515866514927743549750477598495262685571638004864867039507571105515320165610492173548903202225619087773017609356531959126168813242784444454499812281855308600621691387724893995743562387461938729485627885902106377354967971086947423747261196854693578301730792583372070100551641429742138128821435276063495249949926999194492524102595075676361191494400145965369786779964138700204876904708082721290553586448281019343139346304417769509504486832517770536333112685837261863186506178404276622247718517559270349451128716778544338657025252717617878494811258329208317803736796153950198301127152094990549922444576761084653966443491605491826139031664485064712288881805252790039213430228959298255621140143545959319346953614848513015604223184045655851993881357827580026371889725132102536661896819845165126627080288944371282717407671868912950768176735746258083951660847886607883458421172842947639154523780566076033571037237686606090224434109450825310676748108597229820852041622275819984930225118106970794186196816141161653316775934943932028006619966198225828727530717276009260120301924956922044666655373217151702777803107480811399029901815663410005272837100816308819617606974537969737795920577284126553012070299279842383774500047775954084743634392857768279986910044154127330705355129017461801194971508868654933418622187739046899574544604298674648712630887454401332579751675677544975928466837088668441531221460537142541913648702218212288372948356513018173222470268114176350239215522864807909344658334729292032698942789160848041090513174985331009378673949151230)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [32026574447594496018433,19310735835213356224248912769665028,51428000979357243115391160265055951854027331924859379946244105,401550120613468830216593310321861264954846308141717121795735046157,89161324145566680345063067690050030642616379262994,5983575042175710932461587165644822059673534627814281463827,766336931757089991870455365595368559925906855139624982,51428000931466026712513475300814949483376548816313663596939291,6277832144954081349542966459772943553263623089837875021855,89161324145562691281851953716849373235781619828772,282921554708838234358564902,6277832152261946353574483333802149543872483785447622723625,51428000988336709175152227794499391451729065178422661507598382,32026574447600938797104,6277832144954081213415398183443945855157182923510062663731,32026574447600938469429,282921259560937452515379255,5983515176142921789640903113678197749963684541578219505726,5983515176142921789640902464621241078602220825355385456706,421298184121016157315542351188998736994375677827306727564081252422,28272842533393897718565825867626036943660975920564163725274907537084139593,27586226269962689858565979924744267,3008767404686166093,942933098223402254382926973892771592694171205027579982,1808406497124260297399197097681526301389840033522231431289787077350629911726803025,2476175074772078579379692521555,730414683013133729043926996096874284855277140212336727,730409567400482257349808612555744231929001581428492379,51428000979358339598539971976149275190531936737954033285613664,766336931757089991870455365595370921433407463132907620,6130712573030955915693399212762612995265416668969259911271,2476175084216883655499779557483,730409567400482257349808612581132707158576921832212591,730409567400482257352161391975941404490331581024454770,730409567400264453373326818489824916075528298896967799,20771247579154222137088989876897913,411425156286624473354043033917644878002037587802601325418748037246,730409567400449566980931809042967048743719988735395973,2486066520439752401644228036743,2535569612686029385852347369611,2535588959040701918089651308687,730409567668200066827938397142196431852191942383126678,69061662046190184176186534332720804247767702456471,2535603467923658741049421613210,29517817290953390508188,2535588959633159713592530454685,229723061982438738307532958,206045836355585378224356339145839986847,5983569055865004528529073747366566211729336957900044519587,45278745507201670121746995458557075629144690988319645388559409744291186852,1862171343747461118648444225442476274469031,2030448968458081464560428927146,11419282936956148545323266902971534709932050606,309520136673901510871500975,19797929663123696977594531801909426,3585182001123543219,5983515178337894952900320151911386714007021269242168101047,3289498586860136940543327284179421480449238729746290195307533186255036,111949760701,1808406497124341234838085480286864101600410400085228216850228699489337545411414212,309517774932090555475052743,30830530399284500783695056388933833,3050483746679162979427009874124,2416732204175910064960669370574,21991167309742628292815,114738405440553738837486826554005549307949912836309,25962752079892577376419072032884950,3050464403865959064571037173975,30830530399284500837685475359246554,51428000979358704973949341259137512457530772400521613042141404,11419348271171733279496980118618595822767458527,115168233696,170160169955019124936543673270366161128,34978954355660457265386,766339125169228311974518975547560062868112231719913707,2347403937116210759795710052588,10884054163820286137544300598537193891946186990,642521572183222312864880513917073539647738,206049730578229280672846980363557882138,34236113164679748052298261955100421738802555722517073634110372485677336859,2367208559893173670125339953437,1328607263349584186516527014906291817433376,345594737020416487194463807295117545332589880854183676737434141951498474375470,267190907484909716280068399,5983575045099071258643904957981366684490131288438453717296,252696047710892739140274481,3723878398533872699535383087411,6277850113386318331696588675681399370511672428783968602420,3179210169280903084568458479932,62073965498627810864603919151416217993560165408737422954350926,89161324178247078551356794708884667793909891352911,91720111693215517910937156962582047467537943120218,344689337977176516191102370606055399317192408465148334521470138327699458771299,6155232501684809914174646266520689582640158381629097527659,421298184022894537794429093929508508137110503105782110759141919089,6277832144954081338653930718302912715498885219382977251706,4521756979304843644,5082363017418739546989110227257405711530175721872135943369791468620193,2535569614458574141591336667554,3050464404603828827519419238820,5068891271607950833121986290308664969169979299874111787364802379008421,117296702698501884908246945271399996262132231326139,6277853106541671585358515820397503887792451613335248325104,34830839625847099542004,5651756272831411761781314064449831644213606881661981289324717798146765511784906561853425479225355928584735231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 541866656888090580442461834018912288160775034805298044632390387745415416315035614790639465419942433854763544011884890907225170329544539116929212782407200680821405466143839484742664271945632250493753835260279752310848955029137344869397098375959805455056696979415887841184244446246476970962384830683374961481403403101682248463274626839442435991947055940936601756596071277309775114664173608977431404251166474434192487354451066421871332646200712706612535713413084602225515128759160861571333836155178114287310008777612539926589417719046351522504743897127063551681649346777145251338299916161872206382823671580379713095916252918117114424047052307428541044457548519283110733048661064636311451969418493228033921908946474664628972377912700677160878099016444541170991678310036669186370163968065938741109019426996435703537890408823476662143105619301417282436312804246874077851489602043620797389645270492303919680328424927115473931025320881938313180600945636589129621104454820759376852244247151997477840239113433618200650925909261803826390573409501594300246267278946202229781850088217580084886538831362418227904373819234043449356563369034499333436573482998470035167518454538695897205527909574744148137697831558005914724869415012397528711827827321591087498383701085890260380750392596049528970786766571675115021300472190355070070089251845506874941088648057727201874759413436311407898502340446195915669294600057840820178822611290545791213357254829972609085587275619965897809124491792651076858992757060504822882800298464694252886340766482128738755024793148047969573557511957102430621989013253088183220745092007922694109409946773767683199237378319653570874313031305683713048740433387475007196034125372954703648846025743711006842894934076957404063032878834529333294384452893669026067882063813141354605459505020143267278256707603126263093298587708895937558991306118832695140951432342713763649605186554973667444126349321513543988096232033551172264254732278014529491232510028074652176407306421885349829242164359164544217804632149273447919262191108888397267032993138218820491404068047204767985123918677836150525393148433460843396069154026135023506066153356867427022442314576294994762443428245624662606233537153642053133690539699071217701901901689237913616413197436342249427321103702035782811161739189894141747165627111502364560364417259310493362190580307331532254889099508231951702786606023157678083778950638645324486048725486592504234661624550130438895828746434671178926482613477160005262096735308971721055741526826883059496516485315612460486150927537638138939008413357352289757041539168315799842598475112214820255505653323534929680692538403444913356472305074973520017051162216487159416841962996357337493387173657161022038203280360815189344209796692545133907311915329757566937667480387043746959067328085473342839113442033420448609851929386547979066811884000097532108516172678127873061865423463295820873246242191777694363098197004716894991783871062140442613234409319890109975397017604339475585582480931399680345969665335418323431697408301282679311642712230553412931698081018386474886661026039658629939500873441568457977808716697651523878172003698068121045216637396307711233022)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [422945094896203754796643998619454092196467264546895253227292215818,89161324145540094405923646419950279812209198385706,91720111693215517910937156962581993419938194147919,14005532277671593440627958146633212323527576150,154865366161579200798224777933210765976,766336932470757397026398769698147460309235656213547762,6155232501684809914174645535759654050668863963598406175577,50423664653801962816918700220440621917337476813035617259506531,262367748839148635733117866,34536232504494134938546,413070661334368220004097753902883791125742842126353659150222642130,34387469458659610217428,1897358342810419534626425399431158592659143320038359767942026478417747463791070170,8378068348933352759343470057739638100479070807554604917322892317787989231204013899284202354789372,2535586541190792222838533606397,46773717448178933767479611557104703620357111073791]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 19508711452015372744231248363560908242809099165910809788087236134104857397407623449228235808330908879417237308867347745801887388763478793959717917786745489379062341124259581054456317374735827182717133857905459497149712896672834523170273610686965604428389194006096902897182127016799094410141510393317814402428877910648778249487730682366489173074609683393343250003698187000317524562069053017443296033785223250898332311868808686925807071442429680740348905347424588138414015704448048767420346929769602200645753743139177010011569381467161505245182705748719830947713407644117331406836049410285077823108411062529736735583451991822076457904496823545702687650267229043938739364969525340661737600917217697998901323521831998453774086333163382875268933086918340267736028054849537725247008116199960084508104856539999466865577215713823096012319917666353984251686709791829007291937962574689945195329039806435881976210905886773643685539261560984134738018619484639442401832388880691009214259905392503756919305872202429105643237866344072501922237580377397262643335772923241690449051780902031571325189261601039789320680789781242084139093732685292034200467887126045634477520477061123007023583796883246083075787369478279715723701739208608249608686549978672265689585684026960208287195129464619372926333982458875555600062938043436776725662956847815084105863976469410881101280992896014435582387675809792653408459296841073699571090808758742121097934512850021422714914308644281926274619184792580786225313710551716970621778431797764864147794365409331631912233431742671189051108721039789136888684913491976366735026354126216259281791079132412411338841430024563943100598730626672905890018613642068145697658639918898038195411756573969114420017611382467431706146619567000107513917020893884322731008596907766934975104260648753326641166861210915815649826346623543417641590192833566990133862305852993716758858076602229852820020592406070217835292917719475104537998942903685515156722903690445197062556255648318202902213956943362339816791376078964887360468972767250275801946046011230973908415995321975116805898386098706906755835334600244068068202990640152658068355965301681766764885506295357324650939179326288622788506441187859010268138098769272702743147896072425937093602167523951804319327735410729183186917025834848097734958641223231681876140284688010701421614511853291530264219949509497276881118065445041775333087462059467566434407197382004435417014642745495055704879648137565954629291252342864055947279100462724564982365298764501323835307306488096593545011156032431000200888682585828047335680346156020096542179022613791716096106468792076872209905805535468743130104605473104755595003119728033026560025984847744898792765804832438738190567055042772748044265820485107085149949177796823646196300920874397277009477562049310738984627549469995732458085664)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [50423664653801962816918700220927498783028407343629123078474828,766336931757090007156577317129150077886357402033212493,2535562358689038393856700075087,208709727993247201168622592194142784600,51428000931463833567804437130664281717691930944276955260669019,421299389471627016382533449272327373694970359700531401890399669344,6277832144954081213402770355194972748808121866444205870235,170160575603248677474355376916205030648,166172485690387573315199061949041528091,730409567400449566980931838759572620060391595100228895,766336932649163373234610116591275930187843309931482406,3451274724319021057775218424465382158535798715799144789407291205897513,730416875265589702136651937849108457674555274434596323,421298183728655393948178520229680894180991947546828624127230627302,421298183630551730433460498298014117841681216570177107795729337832,661546164085796694725424514164281271348545679046626814,282921259560937444998794751]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 42012308322001005653129885014132772462144721843750580205327133770845322991081738092697204630968492998172287659312339420826151535533606737208500545687637474516373757791062215717102627737157346580714724047983423348219324324527349656187156348860117758597169552261571737526509378937512100480506377475336874061793835059613442676801732170204162426039655309396554273644798534537500889584383070978793129430084919021195953697929580893447024866120248365508229331246969546576774792222284953943913094306994805155999018668134985760307091074949399885109718999301262590165504325061585222006048386085766088270154339413901012862504459546893162345639197644269193645295072080453098016030889344508263545594164343952891140716915459160435009940671857114864374538022461388964530392816649366772681797009444417369270636317289829102419870679309713734923434185849634723676486013804538919206397638649178123184780374206077960504810066961558438081258960035909226062617875739946329068084001553361415242249516006995163086142969620574656075372267452646596027459535408816966353254115992369467486784909337006402779849701348224684321020873267144006963001152274339237721768240858919759570637861607874682617127315629823806223681259119961818936303164302254607155706978897123697333068077355543238476163895851843621054985906665032189251936570719420832359292072952825156244088832408809094092035496017527462907230038464978019368210516770966795515672790237023060441599233611865330166725470965358593227196053767572855724500472306287506717166282513511822473163233643253194135281088469274155483360772186612946026476683778385189400730272656455921701882541055952656700704950865547233544587632125971892302088158691755105356921716486654371701889190129261132276279979741105946645428752490786182349700095818221807501125017681671112819491693925681015968676874690464256316702882692479545887636786711079555119302619458467405082118491505582223129188096842840410273140116160897616282042001146946814887386243361337764167611301765539491133610660346486013956723705572000511242615560873094685732278007246359384837768679671914919010692554109153750782688165034608669452400948210048987672749233401590047892984543191760895531671710319742507752138998123947097915679862286915576140890516078097298051926470963223916254927397524236063754778263433043657579081210561544912589411062821143496706332888859115851297573865504382164138098166878098420798157774484549929686436611410268079280390393363986923833407001133541515973039296784802747230231969432136273242643446958141333176740931668172650844248851780426188280037537743585571417083019731302333315993502330475240949932892133562491060253922428281302571480147660303452714688861625726251810144879248271634927190972682187953348404915876141913381711509884560225288457283215410185126311551315489406010333508546685910833736058515979085526102563660976678443977)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [302259497341679523966373434,19797929631686312068552430937886277,89161324145539429629488250038311780779395417788104,1897363773435904309699901276538955022370804036621854695219243829574648576154160853,237951202477067261623241014717791850207,421299389471627016382533258700243137526878976520026222217862565647,231611125831359919098776647633316592782931099899820511511224955810681916903193,5983515176145196476554146603058948049471129915808065408917,158852968940057705940721918409940127641,89161324145539429629488250038312159105953372721064,280462238964166782211966151173994472213023296106549486454292972532275608440748,170160494612290982733039075445945356207,28272842508709722175504189706528330501915962597720639215919886108344602570,28272842541624232843091340386338370169646519272482620706136325719973580751,70000167531882965753876093863911732635980660072411498856519614210652133133197937109339913454231637988,70000167613368384000490220519457863892928949768137335226820598681726241314215172027386207195307593716,62232746115140225354510646007606760448037893207251581698394037375751924544763729498105882121040448901874570907647]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 64266448752691903668804896607068608262155927720556629381009054086362200244975168506240259447934063387726124106713616240263109378448266068746932652601196577430455275793750711872560772249337404287774155533416185497638784251448749249280023242857828441703860338151707306886306979920136541542225625484496331565019100070579187656361778630633660272055579704599041151886788082114043148402380698794448324587805955647960983842157148992152645305733664775142224492342681383077947230388210401160930950668303656741577557480177793244806731710764654587186034279005015517087572724985509586172908619490043821546991922194109685727869146683383907815600052169100903086423524545005944003665862671303824685445428728795834001905071677035890607983251969547490424700322796372732030310896060892109666337229892949252430990740399184409979279580108014909586122480518714927010355291182505464145624167314235685848621568996088946152292091450228213231331948094137165608382104710902654750121290738830356967080583355775984541067869672007927465762148318962422222010194106353528660846022665989563785549313772532866342204576948870619331235567846821931172819517343301051587337652224391652387591638402133348423623875603705019568079400323155772103682541675812866288890260428139678929264541088929417281251831798794537841068483300466531540676198587521470471969748135066172557704616647510399558033749484915063826550743300159273602017969741515774368897978834589158588496742286091591624724829108421853871972267347577330738888079672903954257735289460211699199639115066464687653741008541757595094854089313470117838137682952584635188978760968230666086086286943204668343021285884038849355644851527371370165719378372107629486995640314501455143114530058704407029238513718423738599798561277557536488953821128073168826197793916383055285094806903680038439686304752346855310440830231255606164164379477642533252608193596122880516471702921779838753807952502484843307500106966296834168125972857977095881676131065427775706620245765829388494215387373506387002208166041907872461597665869618311954554010892726591982468848371632870175292975569760256825980033325470336793406133180884958576276320660409868776141168965660003689998424260692774546151514834169466854499151578403386700017595777723235578518058778140285837427545755379186020508852728947754018722386621801436705800383980308685026013533719473659961730928590699860367931290825589867524440521038005205279549743103374965776886646715336335998917230507289461223137444012772657624132322818885851039973080470792772474256281725691420142501113667908695248964804462385581441047019890278381578754906907741318829435610340375564129547257800916689641588207082875169049632477917515709806365346996720727074158794185066014689215051175389459286779883838341629212641461048157379394539502855933508517574648)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [29665697277200490483786,87330343249949997210080694257227359475344891727980,87330343249949997291230159058227290224380807401592,34536232504485276045434,6277850113386318331696588675681399368149822628209842081915,421298184145494178868726821550733486340160694311347457464864755858,2535562359130607268531559878804,37044989691937402343582,730416875622445221999103320903816090565966163761582239,1328607263349584186516527086963885855363232,2535586537648440792181858521249,45278745507201670097221073551818940480949209716368508463306636406366818468,2535567196016441084359037964453,32616077573839368638630,2535588959632709263450243616935,2179001770810873717127442747560,3109852876785516261938761748649,3486193907448908483625650737323,3050406367014830200567182577836,51428148128868028352033365521702021945591149815540150162051247,6277832144954081235180841837956775880510280441008596340917,20771366469761225126838818269319350,30846685441210545885367,49016956322962815300711053059523268862729346876959641857577147,295012731618481803659202748,288965445720975645976514749,730409567400259007524118538837021818183058147154743491,4745371912807984290743808148952408518544197262894327865537693865627847,401546906197711382943424957561290585355030464805769372207542063305,691532202392411744558381065598637794382028,84415876716961412427884176111985217741,5983515176144483010600807339238132242851222794460019445966,20771544757311301427809017472176338,526610475299108911650747385990798687560881577848182595605798736087,11419342833300489350771156027577834396059390170,9574297667064659878285155727266011,28272842531748393161244619825560259836906970281131203519899192375265611999,144231542195280531001880487384172187874,2357267555795653296298357346532,2476175091301586310111392452837,3289501876864915305293542671904062281928171734263180800372326504747273,5983515176142921789639573236278824489248673232319910138134,46493452897151321438102473988557840620360964845324940224865612040999162137,628631757853023670918498971461063785071595393489882996684733796639,696965418741909699177306970215297899221282,3119763651097492908273139470627,1747775317402302949560148850773945526767918,6130712573030955915667476264820362520239670162125539397936,295012731618618142562111793,25962752021863400093087530717991218,730409567400259007524118112936075556790036485301489988,212691976354326668738158339175711461703,35340230767823258243315025110095411444672737980968189371790812737893716310,30507051718885703715301507660009817,730409567400482234088155981409861575241662829526143322,730409567400482234088156169616642098666747376958329180,730409567400259007524037448807852027827609651947393375,285341175325743610146017634,25151386377154547522457341328347491,1328619228268290530752143922775737203052901,5983560076399212512517538216245160475028815351020199498090,253892933046530587659297551529978941803,180151642673565978258723180,131787672507960654454935917,3060342537476944929570284130670,89162171617453662999765955119260457129989211312496,19797998984141775146671882688680307,25962752021863695313032711385403764,730409567400259007524443146532033742486675143034556790,1676988607523698393455331857067281700606331,5983515178337894947454471430290699179874731637829972939132,2476107382894056614918649958782,3289472255571651649074729772434261779291248506778782908427692311204258,14273277356262462628668876299925995374064325030,5983515176142921789642232665826055296569809103286908637635,50222797398269590593539023177174841407634515227000348137640394,730409567400449566980931818951324099539061614475891149,401546906197816151054921432299154385111732981993522946457671193040,159667663055061485612992104832458563502816019930816111765887399528003404678958747238226876794301233933050207378397917509619032416842804646399]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 16484999604422803599731808103763447189713407238390285532894397502772685531622574621800648496865777259610128878560383058031625065382173839829901661559344654332789058521472812331344321906201905820211793505930870001761085179481232827060549311702107155587666964447314031026910294597533481783214356306898727050624811276169518600044165316495911493447041437651386417900049635182358584699759257929417961728756328776349663692136973257653436530581504588034062402034189799849533067224283338633639621151059867177240701184834760455991394510559314928860439791982150793241327281167098582942042508626833187270979536579537512107708170712130155315105257190330497454788162462250575992342044752469492347658209640963984217639154150670829669207903447963869071341484291862162049072608585479954198945852030745893339905527950273882278120260139156838301673182337872543543369650457649002061719056250154289555577484977833084780035464933552909576691381468897562117767057138996563018024055100447487036717214893525319359096351090847668510200132674872705058448069910691475984919701633129396449247882330816135860420687121904780249142367133038410168259740520717869572041999959511139198287803750295211680727165006418610848112957359925041895707933472401567473096762882886703905150184428114550790900332950278854720619816021172495549057688949872391172774554153959736870250360914548140246491456274469133064943513661434511415349421956256429873899985438129712236735388975796747767101810189513969113947052969424405811124843599580586614561801081919070436807118596261128419620387728244825912251460064755949208310091365956850024712988352502838293124672203728609027313530185959511516966085789914401886392130185271991617096144856333271905910997855908149900570191578565329836119834283937193214023639670056431825128599863100899220385729545500581133566299475367530252590330899235238031294993245768723927106593616541435305600051964123401485411331174218794152338571861889191829190503120765389902159916026145055805734014906768701777036211822291917119166839104698111757944365144990614094790037224655946313936136499866002960539061443154988185377623139018668421945901215819424353045694357472165304062860694306239853041911074590432739572892846819104148427728032510880079367750573279509353597079577977366575133681635505614585681945649290083635940880250621395605360365458461909069016901450234745447928698156552404025742351387296592515206330986840253107406788222065288054457369945487677634782564361615954650077501741235014468474791148562970779203624364249731875686081388652642960432290121050690668292317426968520958125290592712037677207117860963703844358954212571366796246533216877800916842273158130654383428125543809421434480837184522831467491854736528100329203485798450428141785959673053683299313874548619922833854590828345750053894682414900329121200500975853177095920061552543799109962494418537030698056021544898875707080252979607221248376854291183465319848208859464625270063352179386207665070540862451571551307695447728439585023288448200325033037236174898897738751002334786942927068)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2347403937116246814985303052842,6277850113386318331669339339300540907405522012245307839020,51428000988336709175119560687274961495370387821422344955384379,6277850113386318331669339339300540907405503982449340600930,1711237549684088642014504604483281108972302957227271230389927014097968879436921753239355806408,115098963622114290957009255160314224250896265269971,766336931757089991870455365595370921397378666113946328,730409567400449566980931789169427677868669409537446851,51628868186996207084638240009920697831281594331096579734131669,401546906197711382943692582838555549644644811572253015586093552613,309519841021538180491891686,70000167531882964782541647750826314328268424229736899801495719693221303721251503916010081613490574335]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 850465733595160102435472623395776157088195103822187068987070757723768416331576387487131614465690526240169291062252631473779207363729365691207533181745444566184081877034581935527726701690722234230304443745493019880768337719821116556170416310940660134661813924050835470559144043314960325533847005962340701848523233287038247676253081261616595761058320514428787139779452513150307355302234965283016290338595901340307544574236962163331827983393372615394028682618719609859845143997980273932410264074742543455515738264409743212349111822575996530449311683751189597326098424689546874790801581291004999124483074703907039247720811234587840309687415271947236595527058884785336569344158406481440799444437464762899578874050165828778517470490359246063064464527979365746085611360808413707323318945959823891977258288978221833263161368078469387075496369940163001317212652232402309344888812649663232197836328647561398001300319585130364334709520371925974676563140607111491743460119454203351514450880491704050461502444958536256709000842418747970377717268560715405474833324955630318727693468736624477874820948084909169388936157201354668224181565839329303573736107279425103124595184768577293966984820129000166000138946415801963126535413486958368587665700685140664243685649060518261930429424562597563572375181865082828276907883670745166678028983293260762802992547942554797133352405293317196233391583913968578498811581219280689693525748491417421744306483154373849777866533494580955567038104944544960692153670523931236529049003805682715821723143227731548927839509058985242984907517533187426548713293097991658326879949996370894426016992827575030926813644742701103310845566694509354957582383235841175939367030629392838256630573266227299860848980911998349810516054165682114573941105869138256090965816675041662638021522403726259938033595231934017438752496344593940149779504610493543107681921630287617267231767236300997207576872791860229039359078009472274454820259858107071179868578072036642864323557170024341064194564040903466640075403794852251334320481079449783882887658752896610590969221981562925802472892782051962208474178148676476916860937506520224403401552580925319265542988985400066832620234480091886627119800478707198766247714443809409296240509260524191361958562656578742738649724170753731080523192306864773329279545680715870949141367134762992773021281843206893870762691112728071517004751289122625195847711401036161828602093360125597245778575124837805854752743856990974251626432290526480305511264129634898521234867237255661876321343268987154206890651665202762996615426220223974075051064222178196363705883335076153364928727388510421295597733817184900736799668659772314114891910557869154232845808054663702854896985654660206447571220492703191738209163375135845898748756265410172)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [752754592447986019965421933611,49016956322962815300727389935961717925663359370127202277283007,730409567400449566980931789235926420177635590349411520,3451274723314684780098367415476248778741389620831738124739379496637658,696982703330798934585419080196375429764317,696982703006072368314323423970137694262494,89161324145562691281852025045096152079177614251293,5983515176144483010611441163204436958309682826278370956574,262366272811394557813642527,309520136673916886854194464,2060125674902756505697456706850,15543159560587103150759470892820495365984449752526467040062498673268266718458782045479,401546906197711382943424957561289287280815831098862239587754726697,2347403937116210759795708220714,93912364149211875127799867204297196713574231070131,2535586537500866821995699328436,730409567400449566980931789237128409174757788147930570,6277850113386318331669339339300540907405594069839345767884,89161324145562691281852025050261348506207345595856,5983515176144482852707793217430555928402517852843890595312,5709682303026069676700873045500200799454615029,15543204031986375857471284050410727385285463089432083782725423929953862903033630709244,421299389471357602071637584881287053424140732778210828765241431551]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1243666382146283479468829870900602450079399867630469133777123255541439344044299039920630438665304354685355300051216670995586022163358748045764017178734522054253258133316374946032342732768942191581102649638939987550013701246018430536050444251992453778995046141294355491898503836899845317497891066269541116378303965281958829167780377215287060078546189858626317879154104061766986385235722348413651960260076345041603262176081529146696773230362337955082853718251110844446801726659483794684979008643710266844072940170576718680336945273867159361755703286706366740571292675727564395122110922123174183016652604390496512983815209365084934460846851109625150010043830007853964041972226807896089083674528058845742093202763456430084641908015020399420430194174296847767492737506984935202824331429182290371473620890691854605920087429088515150334179128004337622480282879143969990669871523414644682382579682358952007036355001022617255624498763634367272174387573786553862399875646340305013139825408947162561846037497367002838117629154629074710426173954224135416920120627741233474951524583940936881414276088161114432806623349692192751958787165465150326935615995029344050622107690196929335395060870976893536567550303266881737123241085144531171919151658055648139763309330318231229645268733592247583032717008249191482275552390939501260322761782025496820885291474956469122083930270511099132049305373326032423720153220708870489256996736509822162328171319638668677208046173714792308168483354336813651039163574895346387275443348209585260194397659081869237275011628220276029785435709284842358090847468775653657817096670995727119604189511889238084609762753104399852444352021115984455337247313960575759194200485823200904315957491268633582709712841568872779669397292008620913355719305432388396757416835960109742210022850222963461916095780823411022951313441146186958494192786699627120819482447739592956623862506438602855869639095795512084168654434041417892031409534669232661292073548790558145350278828518106807749706652318311463500806663099364802189526411747534144467919881758998382798996419628789966151400363668619019764220422099215174920692355061305388221234521244989099011599077505620273283311952199773332604152246718418253262405454005183664466866003636021142095367863260980492271064809937984606167683872297301566368878009102496558501732986167330149212526741855970945466860416415078125940128311731395261424018374318498317414059089088022675020581453699686244169841007729410881977232420441592525008239011959273413235266117766803872776617007821395393454867132619989559704210742514494830502774305380182563595002415591792441868881158135209421132765217013425432147398992758822122404490785761030249394936685850793894963710277569168021159606681624844136448482401960414068966937255768287074289946548344663119011055293175907494857351313)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [68463436490493846029255085895156422201,10883950701362633213116702276012700680565184107,2535596213187284563300105213548,4327472986983875401420886610184321615137079905044867923548282844763766,28272936911307782876395244349327384958738113773730620523953592295087822491,51428000931463832586587983279861103669660395626858515943806621,84415876716961412427884176114132702878,2347403937116246814985301218975,1301323521556566432948277552972352617535144,3289472255571651649072537252342087825283480973967580963115630441944749,27720702832232670844978589668479237017878202944924389880083880419554907864,25475964284228668315065507451950809,5983515176142921789641568052145083951466299757714520037102,10304464451482188981087557903177464,5983569058788364751239630670546793288838447798325621970818,229718043531108428878305157,103972638541730896039991189,2416744297419179578865778579350,112909476458519893973345432275888567803802251384729,730409567400259007522576857782542333846979341903091613,262364207046274271395108855,730409567400264453373326759067494104557660474564302840,730409567400259007524605475115366693186122057373341690,2608795798127008771931571559181445995380338162641041352695322979201885219075282943]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1693340995962505932973090485407786670794127826061615133787596543538115483100825726157310062982129464532092606733104912533966781260972461801166913446167581760956105574133931607586687688693652908944789125762794248654779342817595426031684355129712667273258553240106478748780333284126208100879066524886490637254714399669735085524164637694687316476292332532642534540787345134076255659443814436659707729437457649990403050486406377687583915499479720186473523105271905548798324397392887921270860454848403764334748324903230741959034791984549684591149333525173996432837939449934906260347527891540590727046585989801193225687356932061584344631305633658571012715299219968578435879053109832160999476866468332579158553592868063887506509672234233670444026341448006089660802523725363960883170562263591468468100612826989707102047226709003071736713439498242754866533054305589392342403329483328831637855634559950389567613694169019830454066906239255661381360950154646927622003073684933378228592595788412406990246111091346664444959861886348308564674368842424389491199105909010937093093514697994857115711744498832087821315615455060476694746130356636288970745200654791567621381011419310023001230881482843937105489978466901613069328441270439545067354246136003567109589432972063054252714429707237926222995566055115154468563632498931776544395571568052904999172249812824956839937752916966377541833509574099314647987940593594297773591341146003140950300694527503341652172809593105330918480168108472184907687783212442967613786496197589827528474582438632900164210232867655869606782841519264925023670654514494442695766404176435694585140091052812375305659297537608948888008729677645624957540495923104332796516352231801203133798632237189748786346583171545044307329147709343214805537100930672768474042168154630691592054457632263242079834835913242939772937160154218923067216668145995448639043143082586643822576696559307464661913506938859488148224977715014763556216294267446817436292118218735675521049412312426213072719371358486992147721903979648286755000839800696624972193504917567653330193750645346070454214044404850888942104988450406261896043405526502143203337301457557786233808926832939177123101721627554799948019197466243605989123935230627040800794197503520216172858026553478444524362449332520595696040206341800961519430631336430172937820344176540841294458634893774461111690267482291044384557692870045701056164577666004851402604495623979934387709004104773126002986171411034316620222902803250773496052187043541886568551442236533376562076132094602039443254491273025207274514993052772029222267492235529790226933126750168682205540112545660191530359908559910878853839978102517101513703960626665868870163703127689600806806136717153571845694824979065390775673807577659779325533115469877459429661531114738335193109944137049474991909998092581028133601142984189472274587401281172056448378805006427572020)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [401547910730331057251639921172469991265043057373366299938553485355,730409567400259007524524345505966306283281355830614110,5983575042175710839903452431461087397707472094662082058338,10883950701359793655937341135239407274717763811,89161324145539429629438702206658773327964556646706,5983515176142921789639573966831859498251920186928274495800,89161324145539429629468441790085560651473774074240,421298183630551709606972854460166768250504516281259051192184363519]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 3833862523972000571931994125571085610682040591170080421041255412146337298830285619244301164619195171245238844531310101269578799759087839615166491628331441454017184546334224735735213910870329271103324617103448963370795433802693481556544483664052081801348067426162199961718122359233702426961773503948042940306017186945124749811941543300646099717783858086731507206479807618687654747529193253801640704355799190089860865188830084773934382490042825511153916798005740363596753189526450254536503852130318600127351029482107350814708396212243781995537434062464542235626877084429179346163985100220444223717308623040297552554361354393651084292299014119976016491447798664345570230382215195799628416686004599170103776195906988495551727125533677362229466669406651108136602006033650414474551474199023219296874459967337204604762267790614780922733853317982410922166734054813155362593573175366467887907742702130636265094017587405093861279138538002774791753464162927417730849057143915808504445395456642485133379750563559443964812229560123164949162437781560676234652719870444723577811272351209724554713429758338773019350003057969065165849289292843935005605345293441851124594756705264978388416101649218735033236564512874936787317913540306793746692581780988381635502071350902254755748581707006162333481732798742621765040693311550196732186651757732183677741366143204684047594166049420139656207797266433521923791972117577418066964554138597576057933396506019930180870424144709493877325629978342431745777805225188596149787490909449149625015758081855254507474429758635175060057906117340361229391659008631193445308892962166312215845698707790504346454092810630616735571563458387769231499667906521265681641197470098439252012726338981235434265284538319831447246219591796920300228194543089534407782689671613878918613023330455042633682034412606862524293339814844868087255475715865375775749964655281813058494004889182022450017478116700613583517470221928760630400335276180524210675816259074203823974695486695769925949413007174297752600920275249778512702783711215323497697224882924440669412988867211056927911797787750081305085050011566362366958156293327489692324844253716132106645849185464063742181584370885939722282936729902565291592650283716431387375131059875171753853638177348349417617383292356657042376411559710502357686393978501348893140790726880291321218024193140419869299561607521309759518790396152971611604732251235310707034333552308292705044059523089150469385770347636880391360721449222364263709678119871216465040868984160521514177372088292769527975509693403340840984604958591021691616139311818092915079975359577658335248784271109129039475707058878836301927618478671819624259806940888905815068422327159596914377876565355121602367894032487856827817989402100371056750261463320592966295216)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1328607263349584186515788136310636477831742,295012731618618142563162692,4327472986983875398426999614049487948223465963494361061049607627102894,10304424834978504948729881152903978,302259497341679523966442317,618759936350171741440594342722360057719320193646343081768478726992,89161324145539429629468441790086137138616504048510,139949308749822101061003533833106374730795984706444,25962752079897299832980531294296974,1020149643147435606572920232848,4826232000326309536783836174567144972876080403421656797862911839984536,1146424908415172569414543294023179694298453340359056285,31074127277566175707962853549497248,422943688187872915649127823642723956535825713116481029502686616524,401546906197711382943692599172110379259775044975000930653507050487,15543159562397900698050359411522307287729987536642039503644824543925006016713356893183]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1342327790109132129464087042199035528880544619197711633115543716106112641404764421543744216480998625158875613536491682893887112019186619500674244917047162737091232995770905339314542492100416523860588901472221228930208403399991658891242080268577211598101777847110631417376834576495032847374706016554430191463864669330856897185748865687810563028235099819307819851671988584536954368604784715999595383924234614332848713136780595635739237001902395597334224411488564684297001979882207293001503816349477787179993597869500287127690425218248243163569917470700410497666509255594523697444860003096913472782091039533904849898306497736515611535208441086458103363715302387536766656090940466867133640740631198875058048415023266919437393930604917800156068923484599964613223434073554433579140778304391418111118413814961825016053030666986473870449984287569885897199421363981031084741336748734740082131304679123974695199498802565733342556623703798604829337993941926750724873499217226458173772852571188129999302380311757205826713918584430002628627337383744207261436981951391704635927976386386447750850789135766428660623009788739221914316448970511511297989863374243314458759511129489127901454284611284939636222594068164509570251171336581029250836168447550793477574611890440403572022123154210264986269291877487431314744136678275535817396024592116166507675467690142029723102398066625290835655253367693400463035826793298651063020330233549374772800012417289593452923475675937452775691371156798492382934504287513987122455581848225808206049091417098503764494443339834404936442334235129927649307462879766563048809139889688636550242763678265898474150757150675836532372660046947084642239773529699912002540418510550369214130157384465098102987202764703597249475214307108981989208786258649263338684177993835770989844393697358489206627380551748240338358922117874307702086692659483842202808017907013324745539340743204583849786060156610815305322071048962509814748855527562296465165916645738876464168364322325465547609437501997626572055413923886359122977382938733360585317084982119425149747787815282764518518003498891428409745795127489965216682290358051462822500570415128782070242691513126519969316320776992182463143091425764217610358094256262607562106124382946321086349910748848159410084306668334019343935413283045719072889071275923694283376018541275948794347663617285970708078785384535670191049246142739923265904458876560234354380782890693263238927747273164343243762977596344241801432151401744545716497855718181238191010350113499399934841782072449473725507419392407849849432100219654529783500076249864668537754203404235082377118511010213766919983246407321328205649366550019240191149394525230581024393775702396236779647893195811856392503056879390188689062162620811355769820998560760272548279332865993043849626747174124304270695272028700042877335950400838150988439821988)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [31073919300012798323253779356965933,1709659700647402259153704159668426920418501,3387146614605051960187308072140,2832579700150223467455416327373,38873924897380027760685116249407496838603006878156064841656298748930579672,75109252228188723651690083224048458975,89161324145539429629468441786543785802517827181994,748377999637567859470024477945621865545712703810461100,696982703006230863325420938193424935280046,302259201454988291581369775,2476107378319264084638681161136,8344693541051721933875831840860267881709638678090728110353241223838125383575338873530149904145919]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 31521805547040769414870134568614281942794883441872055007531585606963051561165616345920539556528382435586087110034960720505138594267965201935595881717515409747721190081182950100915693928351092656599011409532764261195912354838486873485850891993730752687401609223680758333684365458806132395760159710803722718420966783763654530191030728553791718434791222079204704769490669720104620686166678720333737462271372103738239128331747856038607383404441832956297676216970929747040362069057454031153475667946112111811078640091979437657294723154852964726365123312080441077230052831261669867285721637304604954570594018006384008553200873189496181965510256616365673096180376377037861815224627538336670594866488234103705215868042259629474780404824437664645431065019004834092225215939266488611318359577840884275996366300541821786511056499461017703508999934025363757824250493506237381214570631842382592323303372417905334551886114878896534424332006400873814833596605881788477625699412991176924934216441734032065257657277398656615025591970960244491794182157223630957621434245527689892550893058636942538431750817394383329354965010494705267907402572571953033806550521013275404388410795376994210167308111926582173466480390629866983256075986668324317824409033278153366936351622352284520841141562197656159298789547417149205725121990666513367731144907047598465630012356997643792370919631412699584762378820730573421617812925513656189778834810677944428661845271590180268095368438863506019162886522172006185591778840456452115233443769409567231017647612893786412550514511807280872081367528868433257533828760873810477839083006026823494327481729335249424968982512145230046341604034497053060052979924815284848731022761941354910484953195483869878929711390470100465867870108365106284469559736187528964715758283342433123332145494867651818582051921047419910624241211711754169315008041286005395172578121549153538534487083325219267791478113405632656089939465327555110319934098954783767768217343461754504138991192427707982892427315317709820695568869149320975872300405294640001863511600965604386542454648084065045095583644444686910911051541925502920597881938236074123290808180120327886911637871713110853216634621381622426352345988518654354983798822730118701380680822700558755274808980744306870331835469863850863190130045981402140470916287472647052505293678670485562880538410367830795971515189072701003662928937044072381525236916970247372002319019581676920682126459037612291756285879271100120429615690902461980849354468069555538282720706268016536540716657432864081429295297727288619417966095758609830401972812511900875861660943836979237317792472391550545313696956519792589405708944708598003905160350701298397652013704705857645723614964368989007021834336709125475328971973974369973920208591367674072641601760399550966820354109378281488568)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [10883950701359793655940971897771458226235006557,20771495222784769132556326953573989,309517775202462663768596072,10883950701359793655937343349407168864084451000,2535586537499713865293298556768,162184964318824298441115677722242342753,85080896363065286210822361660052201315,89161324145539429629468441790086515440985203171249,766336932381554430852242638885598331295332824301592500,730409567400471345052414759012985607093288136810061784,730409567400471345052414759012985607093281537861246973,5709682305685905030634486584574513478660251647]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 334681476346388375802973702836125135436515190175594116931749880053852120217399040274591805706090244951889446731315227449732026761970011320681819139664825476858692435689679573782533108499541336829860839938149899581651029010758377702849062292631425238072798979621382821459039786796447017120737766469635946325657638294013423744079963333875239270429593962928475608346485214671468084629242276444551545077858532418020479256232074152149274711380015488409840807652070342720412497241616867185564322525333806666787365253136937718960221360708552373904518692499142197330627950284434453286876712958628924890091935161790404675181816168305709268311284856458483576884793462303893982848823979612464649434636414768993876785356558001804352279226169747173419544924864407246181269068143655750963283175690142165634092279986118639593803925887382617142016734591812563459136993951805430459911193381216971225820624625277798052209016624862411914212362061659369230453131288752880349288067008767931372358666287527185473561133454006844328881477165775609835524751423185752592101818877834663030859257934400584856279052354727345196977852044898709981783006160011342299320742190320740940701879579787697808292638267469770078099256944835436192977903832017717735918761830342282887785163938068509185549408795948366892029920957372145299252797446416707756655270527189086467248002026814734637204843998348124554359772128278131122810813214925165498216865912010941105823257556601052779588222909348037719896753222769027562179260448283124183388345035652527987658176097230406336901395335246130984119063441512626446479121481091444729802916038607060284656450643999661186172175104242226032198598558049357860574747869049692697386086116145976561183213405903187625264278271583628163242044736830872828338388267461330996581715353408564073558186557510985180580988762561582319518355877984862717725147948120157945733897492158834124833314100707938193744850247772128291510823381605993320808594745451797718233935947840844132359677488322748808324862041234060188549696014948092205410753320622221738300477881220198183674378213485791245405944516316331571106580038190673850461560082446446184105453861377929129424241963384515213900279366705584676440337269112932070305969276608929529167356328878842186046077289493204410602475838152353792799235552042566936735311074513518753726352188000928780773029720529112793374571320309597385920047545316541634012806989073625262424101219766502278035039974471871328761370903933554112997606660382499922555796686465915376735192657309319112199041639193808150920960585415596109249332810391135012151248099009208798549663720094129771792646246924592466985596436788671155275909809840082009540137272671719397287246672708224732084805085908598883549661590315515234638128104137937110403263530952473885150575963586047140574365759035806272)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3169280050826692272139925970965,1328607263349584186516231921044307993059370,309520136673969663410495538,35274102256442298294324,89162171644681569589942725518248767735924052091126,89162171644681569589942725518249146064687204294971,1328607263349584186515789145143343435375101,6277850113386318331696591839757129970309468209188902429183]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 33221038123218936339320586801825698375849717785927407799250384012519497429161824286431040918268243996697410240305653640143279284643802557958229692997520714381825769003750585681922437097711414360289590982796646334611340530042302787673236055765780888834555831799423430318054246438223412197403201125942361092693419923433236403447895340093191282003642957276434685086218093965243014266928040577355490829192114233798812024819808111335378481992224458898079310785400049113253330820048904105793536810842532627227367350428055572014813153379151634973521121957917754789481137633631126978246327139743211317841057890837048479037081512148731274623628196164350528004320543478037949725234447653269084738034308375874016644626469620874369100188928374761565696068917897083720891803378809858384318743360806972869712624413694675443123142692780785326642192452699372036801139899306310131626818222489586042163683104417910840608872086865347624778961389527870714487193353460723947022731859383363187293028037611420309044040310224265207094504294983682210925918982120492124443678525313473449656714063680968520130175383852533208202009205080443399828888401963198694627142855307828954651158354636905560798044782318238571044131190024427661980839566090478643417596679821552754804447103136185172822139746048174517575823296806053806989677136485751582904228127882824653391613820342269415201520648261160798349856739664601013830185354817359413545207378969583188739264112570596565121984966864937449329197171642034853664525807965019308653720282998142541820932390764433021744561742492961104639908004149354586517319816445263448778681197981933718841777706562756631053089891576281105260869217387220212678376943156006407148595797580319424142680346913778881264357332874485774501524703535913059354546763913672446302647332161380366362062491081930817514338362239347500663886717425589485179203312871306122087031881199745500550975070213349195954934823125444078321450798318878817663622606061468626345446895609242508472896993213870228979569000386139795262338076855483280478223707630475254084126287047185687190097538908254600140569775991933905901821000749666490366214918888820446970123256767721841706368235643548898173746059418742155595011294881655723760597499734541101966575518366104968946031873238030337567724445529239704336497183183734722395655283583929330173000143287098670366098792071637633014740188721104640439178741069484055795863818630616159915090691093721306619329940181312017433915655353626058539167859621639084759926077000118647100712616449096845672398497265145973284753536497787989262220464914311652964048222127812193879816773935648694864353158267297042865311780854341288325051569829616185641682230757957042871915940340364768090990772222868307642422425879577458604276350281388288367273013559666787548677447997088177096496479987148880453820878004)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3070360906481564695563203175052,162183503826853538393040543983231460025,162183503826853538391977685675079000762,162183503826853538393130615975778869947,23193129820885861051522435316499382137245234860943056086595037557714476867756315534042,730411029259073086173819842135244027390153761080894177,49016956340944036970615542033262004966600180398338656361669347,286549955481165002611778295,3289472255571651649071441036823975297796137843004529253237505060135680,401546906197834115833047503753836774040515122358223737925411955467,9342823226685858739560008082953650902578553365811319169820,1328607263349584186515346351227980368208669,1328607263349584186516231903029909483578142,10883950701359793655904699548174316288911237919,8631745295724086309281732628199392599970301745340997329696,138853539497137137023005994034135166790060146058021,1328607263349584186514755767187245510845222,10883950701359793655919207838240998195802825511,10883950701359793655924044722759622166680855336,1328607263349584186515641318989174626214698,1328607263349584186515641030758798474502955,1328607263349584186515640562371243088438060,10883950701359793655904699548282402679968129838,10883950701359793655899863549747952592859587375,9024064154185753857021470765382562054886431843937082565424,9024064154185753857021470765382562054886702086304346039089,7356709005723666779127588793749108676748517839303458317106,9024064154185753857021470765382562051344656981784848655155,7356709005723666779127588793749108676748517826107170775860,9024064154185753857021470765382557215641378523268149830453,9024064154185753857021470765362750175012812438869763842870,8631745295724086309281732628199392599970571987712555770679,116931014937173593249950652626649273246399264088889,116931014937173593249950652626649219192208619365179,116931014937173593249950652625763775476670560887613,8631745295724086309281732628179580722457865581708501214014,116931014937173593249950652626649273246403559056192,162183503826853538392914443193665086273,1328607263349584186514755478956869359133506,10883950701359793655919208723684713733861303107,10883950701359793655919208724333258470629204804,10883950701359793655924044722327276602453287749,10883950701359793655924044722867708557737747270,16949894958146623171753659314652239096382907210,138853539497137137023005994034134878559683994346317,421298183998374606945601491145673715801582300019717857826606834511,16949894958146623171753660938253947958975161171,16949894958146623171753659314165823947810956118,921981010126281805785822344399033566591841218486756183,401546906197711382943424957542678229328429284613872106959499322202,1143474506267054804845427445722460899795048647583753052,49016956322962815300743724155486470497548487222759974820012895,76737275128542928578918331477180608090170557540810738302346080,76337109970736992588796196844554262909488902883564872740528995,138853539497137137023005994033692318831501550445413,401546906197711382943692588283074637769950471702463167160436810602,112546510025180884495339659784159946391293237551979,93912364149211872288242691472295641992633460351852,957898874365326075903596221690113152255319369143182190,138853539513476012496121960499535630611039153709940,63078301752341513110085152697199055866774158303397724837274494,138853539497137137023005994034134608343706352116608,9318303304974494439188160847440989815719595044974355178373,10883950701363038861308766602449890443625653126,4233113173648848159145664838084986857917860841717828696435395025101703,5983515176142921789624283301204579491106549451413462606730,7626428220916063218198659006342511779072071951016505795476,957898874365326075903595746310257143942895396396622742,3050464404603918897312943235994,526610475299108896304890876696660224686866012822922328149200888732,957898874365326075903595746317510403604587199498970014,5983515176142921789641567565525709788854792318959586534304,957898874365326075903596360397426877003127896289469345,42187652864864240415680784161268244988214997545325627150382601872497075111,51428000931463833567804437130664351061676944075450606588683179,2416739457730827779128292959149,10883950701359793655928880868669866459861509039,89161324145566681805406465100138234546246275457968,89161324145566681805564921425166763221433363358641,89161324145562692661085618889599252600863341831090,89161324145566680345072973637217964022044182864819,1125515574147532669786540507076918081724293186317083572,1125515574147532669786540507059993120249688377871197110,1143474506267054804845427445722458538611807212761146295,112546510025180884495339598127614926422101883511736,112546510025180884495339598127172150490348852503482,112546510025180884495339598127614926391313410188220,302259497017435767850230717,229723652692652838015034302,1125515574147532669786540507070875666235508885589746624,1125515574147532669786540507076920442907534621139690433,112546510025180884495339598127614926422099735765955,1143474506267054804845427445712787132054890179363496901,939939942245803940844708867093093603410868023568720839,939939942245803940844708867093093603410868027326882760,1143474506267054804845427445716415237679307373975331786,1143474506267054804845427445697070063382231872357426123,730416875265589713435252339556252692831160652914385868,1143474506267054804845427445716409629688945188356907982,730409567400585707177036565277137161267645373840516047,229723061982396948007314384,89161324145566681805396559149871050001846465618897,1125515574147532669786540507051530491938433383971840978,1125515574147532669786540507058786112891457414489859028,766336931757089968608802972098908988984157474399347669,34681896691124915364822,8729825010339503196216667730462081033346400251980515533783,8729825010339503196216667730462081033346346182392144618456,8337506151877835648476929593278911578430216083798206604249,8337506151877835648476929593278911578430270153388725265370,8729825010339503196216667730432366841198819634216749130715,309519250671616456534680540,939939942245803940844708867093093603410857032210605021,9367343155339712961293741635358403317898443321702993519583,939939942245803940844708867093093603410861431062422496,5983515176142921789641567808756195304899892061509153350627,413466503845205005954573284,5983572049020357809440839582188171018569377373290777961445,372364058473490014717535206,2476109799566707513718729499623,730409567400449566980931987306332705766421980171363304,9220223585243821821595066423980575630839682302000386434026,89161324145539429629408949333017035740970981680107,5983560076398944571457570106818419875450317355372986131436,939939942245803940844709481114979866418321668552156142,89161324145566678965839376173906506182704782795759,9220223588897575914922323719390741634320433374314219070449,49016956322962815300743716179144841085824884974716788157604852,3070215826380479234160023036917,2535552683002224381966991680502,19392142779445742668073200320930807,5983515176142921789637579881290767033821726700568218330105,5983515176143769245196324943900388949899825809145214166010,20284063674113648869788077484565499,5983515176142921789640902464274609404974003091188292150268,559520566445533017147990053432864222723595140972996292742581445629,18904463642770898426850956665152510,19311151821751001351771730061255679]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 72671310316128826808524852083623894121695437048608472754051694483536564371348076996870384552036009550796424755004345470883328640301527520191725682817225568155439214673817351137756992166970940336908259088220172962412728640055073015917911658352395643649023298359633796059945703175992895470760022379222283423022563762463322027542269735226615501287798983719176438598271869323252377306531893146159797321973452260105232725324184352629066837629684466638575416939278907710432814040701840891006037023145133282410621858975755735006583435802842887586323025797068989418898625403165207668814449726218541949176568634806730229118881102251175786837938166005451621492097041013266338830765299238260565509683619760201305329117634111116203858355803018667156851570046804392827679576271464758861044701123707911039536821136830145771604809306353223049793928596075853932816415271878408732736259482584470793212451851883547299440722841041878804683910671809212691613257253589312877766947822982913457864962883418687229877166851163315324855216505919345819087779073135005069735572316931322832830287204180233563491774857772583222667635617448317809834386204769758790973613827759003901108142471997361756186145563614312578760422236968481570441068499450241899085071473659023620043803317860818432843446887087801568512905644004547251549411327559139959152993883563672566399465398478683621640442751227784614808373424878163746020471556412965481605262834080901845593672522436857076794530160046201021318915772983747427648994613140286080673260199456973759784872499496459872119896053938938562346526075498434836247228529628597603057238205881088427426167361696710661712091487477080312505159631030003407875931823936424655268962170507720440840315709552637782897135017129193361531759605908790002095589172463405430033776392969700552154614504872279894570712019285602821289492274435063108881750458185150677896898023778346054021824537825101887046677747225454411538944314252578638585524841533018817011982423976710846735814447572087146794772232876584547817851679995596969348665285381744910950477553026613506564652648755276310235838933660679505612021684819700642160528629838438737400478236605811767237708998345690667456648179172910998052220479544631414600270815604768824427109467720383059250515517944590236229084184145355727843348272432144679725565113404389297449653599593183959101454443140020921625824827785455017233885792547624033548366605439790765251924658644575819492194640713213724873704495783995022916938994628045981832800180896297106051571461130208034242422150139118537583515910077543511950393816338341887445602977415110722339973270742861678555746243415949692506361471423300716439633860612853412065183394314380918169230019814150677165243516094447599793372596651549098183424856669330059680087911442131171435602524794605398791903483551276677910992899621984169425672775603400254047482843949638127264722409218171297239770658513408606040853265696148262231756200609674628774485079251168800190015389717186619090934383594213436833050529241201883030595869120499698288851730428257905626442344584499002583813550423661757908642874904928699164192097799915036651418874741920374772284603209774464808261725251260180846674026872627921551266055044997067088826531468324869402211944048625951977434780583986814640830873417069242201005220227178704687123260111923240284866867445752630720603566722698706334326024)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [49017471265432077054710816051757064580312709151012447620850688,401546906197711382943424957548662108366116099241188129929962611713,61873098219147268530155164173821907459388879371126567963714563,1143474506267054804845427445697066816575111117266641925,5983515176142921789637579232402256043454746751660706391051,6277832146415939804250871660987410213007639937200044270606,4583592480321806476476334696144320849386848659396019141249600946988051,875220383130644,892812569175061,58145434444992562619414,58735730255351268271127,59326026065709973922840,58736342854866250916889,59326638665224956568602,107115242523,107117274140,3951620676003615913322891600926,108191343647,3991254102435333423181805806625,3832797777406804747994717905955,864225266852901,475121130313705348586365991,106041500712,58293620997097221678122,4090301396164705704361229640749,4129915477421837873158001615919,4169529558678970041954773591089,11151701211846222779318515686635009911573865522,11151701211846222779318515686635001115480843315,302259496602893468249777204,1361291651836697116616029746903686390375477,5983515176142921789641567808914670972741534570763036550199,730409567400259007524605415694244807541929650198307898,7871627507454605435535994936334749694707055881018009347134,5983515176142921789635581739168751276321433735606907397185,75532365912317497031495061653982165712663832325296156427838531,63078301752341511236811621122462340938703429468268999425811526,158860433817634984885136272187930338379,4233113173648848159145663678446249163127291804741648040508034414175310,49017471265432077054710816051107918520971410482973433052161105,76938142437955024446116297798192632106506997263970824432280660,49016956322962815300694708869003785028018666974292668457051222,618758730509096455127350424131119084138345244144208741831264855130,93546988739879150777799424676678452221174445139036,3545741969645007531853166634077,76536407873010556623147594823575611510329604645575123876602988,891368817851641871514445898865,1146467661620308494021907978173896989484487166839907460,343792443449162064603590673719658099142642186788511313484485915426987774076054,138853539497137137023005994031330847359690576127258,49016956322962815300743723491034543696894592745877182383809889,625340748738381258834189033095282522427496294722120601018248881514,730409567400259007524605366137956281715462819340510603,510168285867793020336570601768917071966444191655433183903756477882,10883950701362714342755117325992741381329544644,138853539497137137023005994031920782855688665589236,49016956322962815300743724155648571272107735347805677245326847]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 286189568735267497811964995656320985737577144279272651293124157316614492773640834608495284813719141063158646178996787168624940364649584938836576509817675006246918108385920671355978973745769571436596204984614508654572924246510378579833236909350320543045056335818764687703742549632179285400973691721275144240883180873738025445198094670514704723288151953771776750830263834607778575529484410318022874535015870464659381550043380255373716211691839525555442737487847391992337371026419666198083761494401927382425915061362263072334410542518734786165627038154659141341029626557417882381365089276016682333154765947410084391719028174210629474194664832601725948296344480412968594506424176024588397045786802711620487288582670982467724154800067713003470140616922133487529517074394873939934700773856668180013035080602012381688924407583056050365962380076992260665706447266886327335332720175762187516233914733684527731384552593004284448986289602647072382174882815934992276278994917476589939606321309903572594342821455642659858238457836815999816802309650051893990870113142113963761420930182994998763262662949447954602123454432703373013166719379319658903961257333309539659791328599400207673040417830534650809395147866293420621260678678271368744493312251091417930984871687860002267988824441715173670016916244678411373103781379151616324387488745138930874089286409395157063036384940918720895950320322338914214653863522263332574995675096319204249626268587189703643897099458373503717127801368620435021246728516705228824238188946266832817168187896553644077345628859138465307321797491876728416365951466428950334854992527026054327820052770298270611984272035523198250186662203637367241086235478924176946825155377538493489141975005209858026735550068938594615781055340269916665353676594563141472086548673458737487247151925791229525476735042742303448685226871352272686306681165293080876835089223602311512944552176304171732258227093960931777588296224767297433703082996561394732080899529318333092157521963100689302826034317515454500463544894971997269235296581173160357830097723499343755015514058890807052870645390173810574693430419890248259384862571560103384827812233406019397199385800000828403035175164075026221024542992529859642766996108732916678203830664577699130828323738499213890332004572756574816070560013490407091279676494537789292294624350752678814103790333225950232343523524083946109870671061739213736218456500384579720587423131962129119176853255271937704130513519555597633568767520263833396374277618882836146142554467242613091977656269902620565669445194281953251079828362995586056197254478871822662076864483713135781135696669391086195498784355790749940957856844422536877237361122675083174459023925710237305575368342972857338511520918076506689893844989412767231097542892334882294447870239571019640020046431070470056684358081920877832174829542377967770328359890354663270216531434950187648534102313955045793798414718067156371785875182404705461410022775513171296993938864917693320165554154731895425889854727473862934998690484749774194926800177351598359114)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1328607263349584186516231434655548237047489,84571098094305506172185390692734343556699426310608214486312653,9342823226685858739560007595938135927838392033866662438618,9220223583416587630891339833974123808769427501955807078131,692806435588550706562542736897073336594129899752358437470333724430,5983515176144527454198190035050264657246584515536475809556,63079871105600322815575009580143523016667754840090079914780437,83769198425434822613177771519035991524141118385043537669285654,10883950701359793655933714357780576583480665987,5983515176142921789600356953861825200926588658738703263642,730409567400259007519574823469461084061441975435290525,3070196483124697587720091854792,89161324145539429629171264845326740833194711345139,8386743512126955567168937251035402503063416794354562230262,8386743512126866358741631415814143570966868680619649067003,2957174390448499705123372842753138131917469909564947646102549107715339316907042815]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 28348144330697604961400564861152830144058539211434400740741097642212931703883951764929052652968693191302672177512870139846352432502690325598437710419493344530417139189357700184209716188952836479494918108473953155139916946129495938274940208573842328328975865137382878595395091584665044192731969961403092923801043814754053544406406036488712074297325255208196704007289555437792417069389130792462335221231135834882649580676849909415070338012509164760798789008108055298508924861235100508428786615951761974160989072526953936035796074304905910335414572988694563122733605917087080835833186159227169792523143753755265122770656480982347926992966033329053924848724466317129001972021651832924867285836715607439380228163978399332230032557728508323764770035235245877260336348459334457287220619225880572401510091179232682568115205772458711722562644287756462695367153909552610792308600273602035455973353267683060754178738085840540159580386238454431221701159294686816413645104787180347983751868723256600337610531133177663832583887734616051688272309271616492605784709622729447413052345745140374092421742022205247649266657410640989967563604200574074725269752688368984456047252618212044691088905585422787486759681903843818929064954943393385235404706420649856786858566774618601480339855113215703677848071029703164347652575040599762231232876311331132960533460330601273429458127708213842799228373737531110316279350467481055349670101107125052224356154080486477402661483154658561828492923883357402149477687191762830481965989041215386832880244442040005957024364281363172173882532818894968978032546514322198542781032962770706144090948611440839986426089674361289819732386672916087327188948677488704062902770257436412269481793350821206140890548525062732500237048277185654379858608548309275236701604507663089195541117437502279139914818645898338849822730864115000700433705615206900420464625081657523327746247385682788605974740434187411407887226743911146468796090704924883769249029298607571047891664290479155728243007995085302590702211443418522486881243803003739033107544729590748549705964674870686704058111794901351933054593132418984889876208506535246092260284989858161044503603045547919354286152394306130585959809638813267372069240508295081199085575853093133685161974695206056753731899679206936064709808610637535548885143245372893996522513335884167738958942738474497396952302963988087730930371383906391372075709671308073394645256620232970599470825148503113736476273677103723935884638636370080072929276048144273994968922833716015409866885649957185559085379367460478600523177520567568757568122653640800175822334135806174814969050140388914354802475850308499728261243370338093514143193918120392613068342463093750883872675588709399419999214381026470857193193615484053126367462327148868911756837055343270980806542820287849442154658947533522113008747719955569459884)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [34156786144698122583704509561268322,730409567400449566980931809001856634072362160409700465,730409567400449566980931809021199447186196227204999287,1328607263349584186511803639603911501703428,1328607263349584186511803639610508571470330,89161324145539429629458534639452043907635017050623]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 46368810459007059844920953311198478088384225264352670920441906896549890893663857397471725422155735500483419151057183083119666977841047803736697131357861239375198891802276511791325935232265071756389453127088655949008170844435106521964707913784452949635002416952707157388356644158882722976553152633071223296528099065690704251560745680567583433760249461372281430597039320811484037248129554910842412271243484858503089092062210696889852006056905306750757078265831694674989875715976188757238713763552571948331052646852276465748643964317348842984176472991846861742628405175286048727025190805317044372469994697915583917807391078369778154142303830701485736017312998657197957115983404432340308058183344086481607271252270163450650536389545453162034036499559663098570000653505943863121431406386469085144916273812258334224012569262805966763651384592105228075496173380471742283063067361338817598168010518055061152550047868365159069598198385056345302325969105488984233351430197301621113966707785123573144359981353134085937351723863071944112878079953253511335679410282224160234222395127937141478603897634526637504541896660561925686735774185436473761729026777582237605747872710415432119629467263562135616978987008333960845573374540763381195641393144720472849137128581992773280094446128458879716676759683606772213429178429451250382230650250424321884597350870562942941288042753011512252484460949200211798453238705010783434099622146440774981583360879489407569098969395662237698879214323147348357164792534459416436964646051557941520740173348614775920149344523267672514091200372992120680179649555848602888319512578405072327835003340511597905654058681185675692974353308301871812597277802807633945545067642144129438883676343189154903810767186247106265333767090337430825129755209961078624904605336809357193962189734873650787915226132516258037639187294018958997404630031627277910442119480546802718979654567870348625258260380914242549899988354980007235216316383681562110993947911249298684669065148307126133776001070972286222846367175820086194702682853237781162226250775731481470284801033050877546641891211360678715895046433413750437639939053737868773853561269328357881669945921087886675353563790026604912510531880543380243961520600687960926805120082320856356733107935940071193468479289495877349382598358977823117889603841093014905854215200374378879118532056425568369106409581854172783276215252314906541941302973042132675335696231354408526366576772630916137023302656023816679826544222226808108592732845862844802601510150243618661393084325333043537210586279608198858179185015960644517162875575379018129533485071114083475130407869765216381065164853033675148627564985886990197492028786149780070462045987009323206073357572188409174821395510629246428647217051898578032827135802338352931973987893137305880533878747668054471233)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [162183503826853538392554155223475448458,152372429642447989016390078736760784721877522082445,730409567400259007524605445424153876329319732484139662,626986253295702464876344002275843434760658201201536362390638979738,9367343155339712961293741635358391228640301218606774905526,76536407873010554794475586215556308197550286631570218519784144,49016956322962815300743723488519435746553220384840696407681747,1236262322217919169316342988381952276146964492872215252,3951620676298763822900827876053,89161324145562691281851953717439687075931997760217,5983515176144482852707793460561979644346333733812999973594,42186763143839497520450302559741939543253142420447314775996990233110276832,939939942245803940844708867093093603410861428378069730,628631757853023683706727609980938682622336330717473523870850771686,939939942245803940844708867093093603410826242126637800,89161324145562691281852027462947701236439389727466,766336931757090005166061658459212216332165041814924014,2198811229291097040759408257775,2786710343902712752200773386775216341705769106508769435457978370595806771084684021,91354736283882796886925102283293375040623192468217,74445774233431185377119003118363110138,921134988644287470510956702459,692806435588550706562542736911033070116933842149474578594842700544,46383024922688160303210634124006409129968511573029883995335325809235618569,343792443449162064603590673719658099142642186788511313484485915433585381108490,5983557083243591317768393544462996552568651264567173606233,120899813877867913964776282,1128508729500786358963021653592556970340539050004212588,51428000931463833567804437130664281717691931124449533831834478,89161324145539429629409006157990974031541601987554,89161324145539429629210878926141097101026925636581,41524357297012333224893407515263031778969897097841769912969545086795672560,730409567400259007524199628857727947551883482834562036,1099418908254213239798630018037,3209175978639349902708156220531119721500560807603408206874513532571807109799111679]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 25659101213348275697223113006644291435071210846259884046551111457667592155593931628824242620563198206299749105782617712233221563969506194149799387481577273383164872722401699271600306110538737752696465997879553811985733832638979783089310748098568913750572164090802357360751992266089240686810041638947280925693599032647188996820280402176276193260061514633058130327900993916127488034774304006815606837688182917808463573586522449611453506924663339326172545401303008207694691642381116515087427793087135759429961898468076457725100872875323611297762560987759630097777637763014002595340751389918105927049211214238339225633727144001645042088434723769422111663652987262430990256586342268664762605813262054969452264734242485036847926508796667091610229056694678665214308385069785841923675077220580303990453852975510678795340836595062093282072086245658563816546470538979455144715489914682765631252673198325004665949668775845567406001178031713295216156743753279820189749922235643292612885678237383384880382247222180117454851921894305594601561824193910885260409784165692159708568997167696766382104261911762281009472304168336145111129300760146617041540837000510545958909209119514719213508182756530534028855428944284623064210518492542818031563880695431129084855743980232583428144294052582754247678411547688039098848549552503119380906865025695813364203116865329111822923790544428224747681326824896132585980529173865500230138516665710192398408351349521374610262769278159922413556827342418111880320857306251638807977876816017978011192344432337717515872603289240952816001442159801332572596543987736503632668993655633296645578245784617180406795258181500744772399906639537694769641745921720101142503723114626239968023765715094944992553196806387134591941956555067361520395441260267064374172516833584456249345049006296961153028292398814012269991507357803056548470593963847238962519889098976524959509407676067681813941171017479684421182664294695477743332529410548697456511633399453764086543810154827656711359246021712862425528343760946647318234481945235071907072097339693934531949120714557447240634552345696353911234493223844062116157914993475542459118296640601505694249983884456929670367696609577891469436392033269829570781276671645313933373280336598874542480644839704909556596655347299726992218750845460698236931945814450539908213004605572936639533249303378392045039045457768807101779850012087619703873688617301492758223589393793112164927103653376209019355440772371862954389621297844836201254373659822998298620122171451511100750586511480508465978284449165494260607152724862483869794884116344990657680312625595086821163931748872282794028211372965435544047962901669212997773492318975969900060818261333116506402973286486472557135923003666810319499306420983777202457688624911556632888313179517679494747585881757642430689607202712965310525666407692515425191878232441822187036295311138589131712630972796814334724)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [76536407873010554794475586215313275812665443750625641289903111,10883950701359793655933716571389865428626861243,628631757853023685900541129043518955667290632480744841621904714944,89161324145539429629468438161979936254072519028114,89161324145539429629458534642699517563328076344785,34236113164679747954194579808868218673200187359088020651008207431788293586,401546906197711382943647981348159381131397057772251478561383149055]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 25376996777850394476772284689175391240289932474802163783419006440872956075125042406652501994695341682956721862072885953114660160344771382372253705211341269965385181944724721806796150219373367377679426682250604441928660986862338102081247775065538358532000280654848081479164493251544303714048445883755052980699363530470646082109859377489285686839745358729313293986476290063825086980764666701653210180123121724154286959865175900523243916843908548708677414164743164018193151542551903748378677506488762242541078303469341488464723393757994025046599434865124652572943718167017438144151216986311225596025256684710418391706859021346234014629109191736582047435043186100876346554775129707988669936644535927115825368547984560572700698993395490200930134760920702090581710547428547388658377731478606030589829604312912507559863780552032424490766987364518814507274687001789039826052549114838218771723923410336885614473859441509938682091139691730111130740621504768309864202486039910083014594966476280410402214440042673410331237898858590003372569710769649625997738542154060422701494745736494619927607508575319783699938515642807535742947153654155811514175342773842517170800545563411328189389372466896001222639814070326408118649322488402467501978801278168230475625206741362009033095631303728268981900915381056286381241050194017487840988410066942946899586614013874310214089935692768924591712670017891766130170981671158462664178947333537045753127489053695011088687986993849598165533041063949045189011914112723226284901245670510920898372919139809381943999584220484054868951815278750634977530979754143253118900099425803655906006181074438743676530021187700656168917682903621248071853794385383335554907343137881723628585310262394202046543205063418259461645937784691139028764129070242362038639934978807831036989781696106932466446918538000976318588836305035048057016164242814126833438931994684699885794994956740543485773960428718565712795967790783884967360731447712659570883753925062981915873759956209155492000278918155323584138602999277431330821522120713937785663469847917471126789693701029661783435507694728648279778903370648810176746063517496188797184367555788029718248195586546703658712285099093964849031186106684499743232108968520000759332047263839154198495125137382259772308986233143137309015753603715910410784506550854523703154576504390433630531301181958319312778677568097340510972264328362879934620063184248211522875222126584364949396360864799223728372410005167875908936725373033389420324533533742499007955243293485028820082606978332029153024752609608956036474307716752103365083398785391680410173413181545667650864573287370409566622710113760296406518516818472651736244312601086548890611097369040113341049612606209566790079362128797451713225887721189603069895946862416499984082042111620)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [51428000979362358728042649903914745656434598483177688546569738,730409567400482258016045223122667880806973010118340110,5983515176142921789641567565525709789297514176728615775820,766336931757090005166061658459212215485461921711156853,162183503826853538392986500787703017255,2297541233840001668040805313869654864171603194471763248729865162664460001404153640,93546988739879146558691760590790976454277750222637,730409567400259007522414390524533260805963179621248974,49017299625931500922597900454257095805853073315091435494469596,268409573888082134455545821,730409567400259007522414390520906335737122511970529258,84571098094305506172185390694032417771333133217740842058280939,177730690846313068341653485,730409567400259007524605237392192196035914229563158527]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 70527219643837244952721103354206113781088393090814137335334209118384016686799471122287319440916799548274191223685706250366822151852355546805905124725345405951227637755593161299213848058522443913689889571392037369806990354450457352416824908330801729510744449945428495034112640115125967483686094681396271491522014993129373442820684462381043416135140227241909379547695665626501211850876611193777211514803163127604818979116456341374583224839047308009843811703350324229370307034752421895498277667956327708327071150583959822951836558993181500860841192217243588837615919978414367666793785227021419910320988431807152610075508833781188530125248553438380636752030376893603671010349243806520176000020902626094153792546480967990308814299665977281411147721182185776607077179747909105635107517078584950578779883558616763867816720026140560735513455074298089871077861066595126925727871703631879933599393196544730597427652568451776913003676049982684982612328767447475860363203151135089130599645980426673941018022364834797012382742368662410857492029994164554995058997613333849324640785522305705975784374700281133653852332243249240958341061855708257383279509722107756479921355545914916143867300760204440809317335257210039055441776576272228831000000024357269920640835507502535957248038353969143898511435950657893938669869914255861710293598145559021532031460602447420127074597589546516378851211353501271638851793769639965471415572485045486769444845810243869988119802298108402664938022443122906018018282973897049825814919277190602079350024398351413333655420721334909648548641915902515533026590190086772790383863762008371416367747829151964026223662026644134024050653810367145844511953808185532839300018432282642406945497832527278725558441450052599022814995377567075902361743526808798955786359677780807333963538636986832227987619734921206619527184725183899257246263637535356837757050217676004768292377379642655632628155039076375581779204334036527267407497539133402092812297161935121642119786226083208232203142723832813333299639567962143508050335943402146090195057604129926616921343115165782393424374772844186191714191028106549532997380637471945511842917977799360074632983871815027553157053395894449223293173185320987050554562695865072797504223791360095162989619367379596769375303237883733135364153775920560601972201924347900753514245199743345498895128592405858792443507430672089429903650084691880565739621725525022732521916458593494398494857859452911277424929827737312079848225931450782279927293598058695959925582772243030309605412512264525856114163594574224380179178759722532068216637912311925486387170756227387364666963780035346281889198702417783567933571100444645850367325681419598326554853847935310719954761301915105169739821920192256612740821956640061475569505167212292162537318316335942066619092949075552408106860575042961190574663317162699714825435067116)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5149975154174853885011479193831951436990022414751081623582871974211595,3451274723917629849664174390691329966127516883466730123914000435408947,18778556064426134269359581866680898648361824366,51428000931463833567951440444105983994157935070530967771705459,1393951447820025694639940287568012966391924,10883950701359793655939754264386052869829063095,1328607263349584186507081110982659178131964,3451274723113817524565993631049836407657750409849680052010940564926974,20771524916411452177023504869650943]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 38619898359365016866246311923812780419311910520638242593350019477554024342857237387182262682678555091370933298873383944078030072103834119809870197817434649219436465248529559313870864243613814596078981299846224720680598783684334906871880401352856376405868190547371572052279257539994379389488787030436771470476025132510398939409782812986435097127852587528212308939513829402586340978406674672363124759980410645895028419841824278359102799939635814318830041618393751340797898019407069264885780026392788595821733413269530324901436869732789826330532302131979102732296617379286649599547061903959094977634512436796674765747219059229941059215765798549178419446838029195343912709711329402291077424382398862500229620297117959179883726637819451810669824214681838513664052634170069047924380528812712893365950484955125829499403586775419031364356906323992196780172049212597194518425457859278505022657624267873773530621092012232165883753822935837887977472253886906938683499926706546136050257625733013996535018160423083836419484713480713159890754979844807035335023267943159765123310770259685799528606479948605294305472338280040668129532141052400632737221136173956247986951282931812548226750699251259674470588566105723110868625441414935434420052320711953298222598963910002516483734074952562912492671144858660239761539339292762434984388242627483842798756731740464725715331941930909811426012974464887412923498229351762537011000490733790419363725766116282955262458721955387360703890613252830084250478142837014626893037750118264342932118453140933600499150666489694638770002406328767941144827205000957269816481991243025622412518125867770213782772631455143197616888166099850476176922963359850794182858920215406172331393053261080321917116332436457140581821043409473919202365026416483399220408836659386213693622629116234110161223054649351130327628266570873947160516649606731494172145786230819165558477666673441460012670356458334782052135515316662053467754808081705485740699528738764683667264510178475008778863687675533395513836073685388241671518961002944193117259278818928775429300338458840823727963487779976512189211746755456438912247844672311681355100724926709662854561763113218730559820933530558681821647509245101127681362144243382772902476601138196785158646970030438502235575265695798968122679631975274301339790011124240672773008044990713743203964021807530683089361202685212014837525210611755813852764061039691008136892597657692697609612215484365528765913201537313312133226150188390492494172600331163322539792240817983401006826582227026125651075546643310745284725083522541763419734577453406177109712018911203825823882127021363426060256628129459812094253886764967976688751337157257246100395985477839434545237675640573406270995061325630431814819344509109709085339255579614789731244770863077904739549691233290962010383732244402344180384684687285)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [89161324145539429629319859962887304763979934364170,5122791413664819272369676559100230839323812985777195793453101993587401,5983560077130052534187046180211687859910914629147009381070,89161324145539429629468434535202477396990855377681,76536407873010554794475568266435075635780307911191642551972635,49016956322962815300743721495731929294535792049629727472644908,401546906197711382943692588283074394291851560800905415376166089521,5149751363144307831630015581532071810463127689237058409528072388637497,730409567400259007524605415655558738592403751873442625,89161324145539429629468434528266447582080535524163,730409567400449566980931809033288705454402313892295498,5983515176142921789640902951517913811046815266394981954418,14318407024720009641052438212151226347165741949,526610475642411864992297024605770290080033005446410777808641880965,5983515176144527454198190440906462088951390982814416401354,5983515176144482852707793379600701075230073736796702667724,10884026929931845203696593584109604644066325455,26947356717642970309193244973572927899280325039637828279897007588738233307,730409567400514928444717010076736778790826821563610083,1808424590521977736841191995365962416733144826736801601513218713148051059284800499,5983557083243591317768393544522432181564329015099452716023,87498573933653606616530610852239452778823821224565526773214222370425695200543513164699915141505774591]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1777695871959994057830506586481582082832441186613393903236565309513567450093739171520755456627292813559688030747707351040366298670500410957940262281563690262939788759667675311432622016958165688170911072290907764647097446118380007827883379275041983125683577564499844536454728719950509443660904051957641143660714836142199966530490456432537818228604160894422470250242746806744038034272755400601597659400689868834223344452570873852550162837529532044790275059914215670460870987342528449310881127990989508144466801516144474791991327246460877317311690586716863448597808514355380156463372305065890568054727059848748787908005318309171013389024289805677721640156946329852968292506084928883169196977517452312913542098423789168567262397490745703886008890895460668180796753464066733879307202225884985297749843861328465922834235109669405288458530768146025103253729350849517234891159632900610913804588714707135026218078850494191241158042042381944569738574939930079816892357242862536308841153503370712085643870722931723137861279116016114644745957523191697135993805010946238190305011350259367228451061091356770147412002407456824963416047933465564014315193561973560562865096542042776389029593829822007336955198008501593532701149850118633665419890582657989247427529048776437985037401960297250999012636008590717231858895418842108341033354357668482459826746245690245648574307775267676986585692918134124391450165384351013225653501068066907398836048129327895543981887536525965912167420378092814828441876889027485262652710005892147925800318107651266395765918916372387332765542042812349639909002317097604217196297551644885883963811602055523485029061466442805060950614136169974353659330653620434803925885203013521583638627601278426007488283533495159038086551666565271157580586696024893931723722408282393599692475815561432516464217919312787754117377540214757400582801133535508916390663645596074956380947138365083680987888482463743460212750446472895759696986480182131732830155957842184814762893966179579160640869846030340228342836063829475789318736801535441789811418481943512862364024797223326260353150465966799090751629589631241903600982631878809853288841126820379276593935330380678398599429642609319492186523460636628766697869816441647481735438829338859491275456321503111600483981527952100973346057542613396846242005674144252928055405121731611294354161477746386875329525734211646772829043611881344650850172968965018867260251720519511631158716178073461825850956632429513202662022083612339978623959294791929405520937979118876343392125952418818010588813228419951881630109319628414716528427206301781414256995606405787958690958217922446688006182681649744058325797826838251937371735721809793213798660462671995309738660849306614878936462101473552706226546338266164434829198014613007672765281524675253447306847893956140735350547015339005126132544236627791849)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [730409567400449566980931809041751186119644923175007425,730409567400482257349808612629496676117092190974276850,730415048388543061769656547020500168279539099020195064,162183503826853538391977674679962727795,162183503826897060018108906978591798644,10883950701359793655866009494169597720539329917,89161324145539429629468428483637277446942577554937,5149751360331970034897232929124507285151438831064914128088224311965183]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 28762385035204543018396128555999101287123082295279420477494756160959900920342570127705120905223362558461990745680686726286424755187611354371299984104867452177241631023340388603451986573791569234123909027010979978258064631705258485129016723861499282443375808127785878104742253450062462458281473177743325189531424791203001174262149686944431855176810033933801274422009011897684548190598478268573364464416353906224176532365196996555873170487810583929710084685901731411138390066857703894920177080497475129475533393418022163617186987687469462387687751915809765407778347239377665964688812085322902594292419876456720283249998656590417457048396825037223911963682093974001860145156010351412140798566125082688034090029165319066138396071042009779248496908145526934040500716198156075300876927707439133650337818454263699767332496505154767141576512295004156455866993443800756725821221290424127556886627395694045844292438499131006018195377642946293866152653547489054587061458076608579694904295925345765133281807051578325848749055980623305770791416813406953153439257581350734985624843925729799048853634385507736106218381766793249930447953330972183951554665067001340548095882490240403063482440622494535118562811514479053004467930298999523734911241107745989553426370338546006628585109352235116303927093042000948761943743662990957623797275120254424237921657110024373758769745502289199545015049232405579884941946926137427220895217768698048734897682151512439894854399330022055323782040355100781984900923037864086847695927662505202561577023099546438300901450885659806411703440225307963246209729476439969458197316840252222332566412406300723920021100449280512026322956680111319753882672051283293992058109054324485287900739843289364462329324744431564870822796314898241301699064606484098843986872740104174770351422128988911914489084026975208099259904611465772319900435196921359229720388498664372925448289339042897757383892566419915241148953048471342888066183594655880155327059989117644907636512273234800591056306577510505220375577169272715541234716230715002003238777082176807184158582678449959479085000511443719685440006738736269797503473846777947989392492180122314315997240669902809524367600858342540385252136322952307342348532643745595519241563524613382896604480000630058448893715623763914427584453388889905242425194030986879774478071142213375531504849300565691206661600875415602092300027717155712983996793686936434654371451736977788656858688708960745414018261070207192947596794612720610530253076294445092321881223877147495292956512127732184555211223676921314584665579709244075620087335725607028310905518627686093649028120495474795589369052593264733682368748398712898693322944934407104502692106976495428537328103591779383617013194097571726749208528909140164721568027611606257039646135336635591945378930820184664504375586435179801595380)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [1328607263349584186514164822834351208036153,1143474506267054804845427445704320371618899686176225082,1328607263349584186514017879409898619303743,5983515176142921789641567890034359927409903867888550180795,1328607263349584186507081165023655683323895,1328607263349584186507081074949457938642938,6277832150069693897564833350203758451141977256950219307003,5983515176144482852707793460809632942167419049738341611519]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 821593411214007774884452991990789417174775843093750692688839916644196770158405918033028373832259299461074667740745967311835185650181633269482761641395703935258323180514097726734498940497183093177175245935796144384363691058694095109190473417689343133788322059044095674731060104382125958264761111196741443498949632697652478405100145639240009582368506225147183545943496572900207733265859409269211658924715451403568581496317577906676452141888775957481004000157984650501348973459125536585759255053400601461165136329019794510738106739492652880771783141897808434894921322640979949685915208106505694371508748308733926900981801438707765195077893381606797040641031562269328716511210130996002916841648331819808752801625257625386777536313699777687292478800555294848716047813504915105553306870836475572320183882812776623326446273849831447185215670036837059648188818697767539637982764992461864259316312902394281670793619664495359822795509104706331769854720745237697663388694504760280277435741334475420527365600794957232421546259019540680692101659090040587210935728649080375413861577543045332594249426808001906612592990729007415159949282907125155784518067499976143988596602893286070044611490521341405697281245372831638258235964760184963015448001677475876617289194578264221008919357852273227375802543210399381066791469007806791043504432500116633026861648653644233158007726167572698817759898490227314666896977570763731352064776789914072733934758015406186483201653856469867711104821932716400150741171433731479195532646332365968118820000213936332355763814951633230586355570923151478521269457279797343033778684751495068000383019027709763198551670212543918937580318115051110954385836888011326805466449708205912764046740771141023755964710363063902274762366668250847361744265644432479580413411697545089166913925521318735713888191223489039631704135050485496640966586211994693271805095760905207475241379773884496799623361746650230247475551481672046073641222958226416207219305577548902106047703873320302323614072137493633671799334448085073045297315292113547033970757738830268559399729983712145068243835512496355262818272155101239485522286483651430847200744765499347561096016187001535684287596357515229008231204531227486651425594487961001933887280755233074932243029286969221987890284980649598634986710263223291931996721514677028446252102713811497986675065459794630964596184657172056622517616265977876607366825210365544714082069142416275463795167443564325201230359889581097157701967348710643804973872513807511967905451070857351603323917978485149492072296975528987678290144779512654514214664039848746986987245610961706685717034019323544939338730997250598406548907028102610026181311831931049674370314359051342519815801306042582776676258880506129287997350061075268855025981085879619684292835256452740)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [19797790994488957323239461435111531]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 108 s52 30720 (Replay.Compact.unpack 108 30720 187360619000047560428370826972203267762258283022399778757868028446274116193203186234970679349850564052943735779357426068686728189086662910982090457566393259469974886750003008096523795301753842261838984403798804166364990672929754087466646755382012122199783025741881152235478896242676836705608430704054962226644965911083863641123489859364801260684172933035949549561056126113284591728979953847806142216464930674496929150496396245206785039246156022430312290591885369437303569968945070976273227180574715284596483500501304609805984852528659967531349014801057142322481502932321399562351267113)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553459348820504882712846605805978420047056234449565584153908455931904 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30827
  rw [show get s53 30827 = 28269553459348820504882712846605805978420047056234449565584153908455931904 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (28269553459348820504882712846605805978420047056234449565584153908455931904 : Nat).testBit i → i=28 ∨ i=53 ∨ i=65 ∨ i=147 ∨ i=149 ∨ i=210 ∨ i=218 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553459348820504882712846605805978420047056234449565584153908455931904 : Nat) < 2^k := lt_of_lt_of_le (show (28269553459348820504882712846605805978420047056234449565584153908455931904 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553459348820504882712846605805978420047056234449565584153908455931904 : Nat).testBit i.val → i.val=28 ∨ i.val=53 ∨ i.val=65 ∨ i.val=147 ∨ i.val=149 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
