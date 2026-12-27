import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
def a0 : List Nat := [234555518615963271040208897,6711447554,19596349443,41075380229,45370347526,53960282119,45370609672,53960544265,53961068554,178125447532556,107760998453261,178129742630926,354081671974927,389266044063760,354081671909393,389266043998226,459634788175891,389270339096596,459643378241557,50583172648982,59379265671191,59379802542104,54981756096537,195719781388314,72574479011867,195719781322780,195721928937501,336491096739870,354083819720735,406860377853984,477229122031649,406860377788450,406862525403171,477231269580836,477237712031781,85771840229414,94567933251623,94568470122536,367281180872745,376077273894954,499222576205867,376077810765868,393669996810285,499223113076782,499224186818607,90170423676976,125355332702257,230908448968754,107763146592307,230910596517940,230912744001589,371679764320310,389272487301175,406864673345592,406864673280057,512417789546554,406866820894779,512422084644925,160547758837822,178140481818687,178140481753152,195732667797569,195734815412290,230921334984771,442057099481156,459649822462021,512426380595270,459649822396487,477242008440904,512426380529737,477244156055626,512428528144459,512430675628108,24430153805,24430219342,28725579855,55572861008,63089053777,63089119314,282920816622902522117689427,204530908565588,239718501879893,204529832726614,486040249208919,521224621297752,459650894303321,486039175204954,521223547293787,450852653797468,521227842523229,486039173369950,521223545458783,178142092431456,208928955142241,208928418009186,244117085327459,490438295785572,525622667874405,490437758652518,525622130741351,525626425970792,525622128906345,208932176760938,204533591281771,208931637792876,200133397287021,244120844341358,239722258862191,244120305373296,525630184984689,552018464051314,525629646016627,31947657332,33021399157,31410196598,31408623735,33021464696,31947067513,31945494650,33020809339,33020285052,33019236477,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,67384742025,67384217738,67383169163,60941766796,56645750925,274910391472270,266113224183951,266113222611088,274909317206161,274909315633298,257312834621587,547622564302996,547622563254421,556418657849494,556418657325207,556418656276632,538822176313497,538822175264922,538817880297627,279308438048924,266113761120413,266113760596126,266113759547551,279307900653728,279307900129441,279307899080866,261711418069155,261707123101860,560817241297061,560817239724198,543220758712487,279309511921832,274910928015529,274910927491242,274910926442667,279308974526636,279308974002349,279308972953774,560818852565167,556420268658864,556420267086001,560818315169970,560818313597107,552017925607604,2416735828444972180940004069562,398071263989952,3723878398533908750322635641026,402469310501064,3224898423075147980,4089534573802983633,411265403523287,3723878398533872721526152499417,18580796880121712450221644263788763,114733320435039852059043641884423257161977528553705,20284826292332008485207446880063729,257528946741985078720139513,2535607095586705459667439325434,20284291498606783263838792694010115,31583672463447323906308,25476618070120846589228300695998731,1393966072005861603024280109615997102526738,35568925878272918294806,34388334222364423721242,75975725340,3070233960267881539989504987423,567357127332133,43491332393,38960820608334628917547,3603249178610241837,39551188449896945848623,39551188485081317937457,3098819629918097715,3675280382221521205,3675315566593610039,3675315569814835513,39846372423455736303931,3711313577287061821,3711348761659150655,3711348765417247041,333675922930111125498958146,26566122046600770031939,31288488529470415245636,31288920875034642813253,31583672463447323906374,340930363327552033328271687,32173968282603196322120,32174472685761461817673,32174472690159508328778,353014013965727887468335435,353021097515452191936155980,353021097659567380012011853,26566410312165589324110,33649960036470057144655,33650104160455031427408,355432160788891122726408529,355439244338615427194229074,355439244482730615270084947,26861594246142497984852,33945288098829449793877,360275537912893099765469526,360275538129065881879253335,360275538129070279925764440,34535439789602838221145,120960507810139,129756600832348,116561923903837,116561923379550,129757137703263,120959970414944,120959969890657,129756063437154,129756062912867,47815474015675051315557,3819501138447864167,4107731514599575913,4107749107859362155,3855534333513404781,48701314078768254816624,4215848693592887666,191337304002931,472847183614324,32174977212080062009717,226526510551414,235323140444535,427975384820241810414702968,508035851194745,516831944216954,503637265715579,516832481087868,508035312226685,4305826106662457727,35273327472379380404609,3070233959382329738058779529603,113023684996,101212262789,3644649027093734715112788857224,114095001993,128159419940173982030434700,3477198968454582669,2416735828444972180940004954510,106041807247,128152926073697919178445202,4125695326177268115,2416735828444972180940004069780,104429883797,102821106077,691532202960220174630412454347890863542690,84567101860,664304292800071915311991110453095818269094,110876397991,25151356629110853607109273890820520,2846466294286094761,113021522346,83493360043,3369077396250104236,2476109802223759500195001864621,19311171596153290128352630305919408,110339461553,102823268786,35569376273417611514292,291386396917643256821944757,38222950845386246853046,87048562582899218348249527,3070233959825051595829419381176,4341894499788001721,115170054586,58441194949686898069947,25151356648453666738968737533628860,20771554662043051476821303970763201,83493556675,273243506459279984385659333,110874169798,84567298503,111947911624,84566577609,107115024842,2535607095586705459660727423435,30830530399284500837764649860338124,309521907705524744099860941,3260986605536088526,309521907705489559727772111,112487010768,4169524721794883800937960509906,642530209001119204771914347996292357755347,102823137749,3733781917667456045622029193686,85080409585238431989793608843868180956,3477185780220891614,111950074335,102286004704,295012731618618159744029153,2535573241236033231813224665570,111413072355,102286266852,20284826292332008485207437481742821,1393961416786684421028181928129453676827115,101210362348,103895175661,102822875631,295005647204097173703234032,79196951025,1010230405321830141081739137525,114739163867353604158510205809103111799520512774652,1377618559227823320107143890090360482370046,24339961177120203982169250406207999]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1783319650288668876469412179945981996020136094220470313975495938961849900073672421166895442839770840356322043839837031481320746059707591716608209207472520864210436224048306487809961854192884281201177822796129929231144173291983640931034869145327369205735990765357741561333492721513638463193434386761837185363576041500744424132900439127133453617127430909781628831035559113466250613429952319831190487962942600262858416636713651929905016836087115603557029883923413436468361366750172945243373824129828955127265790846858099639916657769365426494281217371948441384000246924618540152413201767777103652517611717007194337961816915720888175726594647690774548987625682950760442143663909424230406183871769545691632725374685820069505810025771726428667627910067076933372108030332236823112051315525102341876316656463718882777861425220853670524451290819878596171147091302674632117246355644585747614325787698674306529075357132493059663259987024904614041453748631274647167968652972837836543380714406975057189282727853690528303583719671692944362517990019669952502145854510870053058168865136461677716934186048201040021661689691857354025990201311262920096379588547121980276113620713912349132270947632783233164282167200611455447839853975058397315978945800759089829041011631731542776883104546000415423424754765776134702675248821341003225007179169782370965605899615393796856605837387545673363264993970852598737234998889431582775124007434241597025024453793532724629614319418837586188266777317041059409859157208741133842230896741236647851518954074445627347179335721964747368116014411097719153181655050861745414195944610627165919249991526468184032323869665066116982637669538264078575924269298618964417686170751048814181819987591515484587405897129730987098695787869103193948299885498094338136774631737018799113128163716217568411168503918864723176597198746654441496281125900357662369757550548336195642520551358833401155062772666885955796427655973815929677275459588008207677416250544441671310860116546650373721427879044877340964801701621497272411192142073975023701798519420495790745517949545016999757791323945387240503314355466722644560177839887910687546431047884835573011424456083711027065868817448460025671810265341112327464927189892116438438058993577882949751415873972257230084247818866702830095964781569188419388861434245549198749574850951784388018285339839928587665545414831552078133636899681818746767969849504877593070501736133499470524466081949696987549591616964404926178522703382952697944609751141294174200754967581363440220532860383069692596778411641258467741137194664089238286029226139156321077907773778967090401969588202738915284710258769099661689817816401869521735375910063559235148649259208730454821062153624580215016525967026698867947388578733968729105233007752487911525980489308323106336760433141252979261246825160764929789268171669282072494248228217851833420357324454790607619315589801757629546251068069492097855242885461337930123471623559718361751527972343326600205820324288167511143854753503376133032625022060442841356807030472526815709484744444756996452598148218285318523435154231403735780375080464178779769035758909961768417380486030300468325697751553504241985211512972979758772000091556694473130639617644104666845645545684350022753614570531239990871966757734901525336461769144599793564466156461604988214223521161715441111906600844650404104902459927459600781415286051583281328364342370567212284568356012448091780042055553991463616973548307253267738529678861036373229551215686881569959752461597107554582535338891154849428319030403765470144775082684553123430019274319286627929509892064703379626206757021834965893152768965842581179372811335308518617887018659417287087745336295127699434939892597865441366491904695306331547346836817056049814866966404117997151987081999515678325808338347662829851459555814175544381999248563301240626102499194695170814107422230336172063868673177943452957813829217505807880688721061843355307332897151814709142893697491612573582386950202970358477707119532592902980645394961544765526339066779785436785465684592475526266705888719091836312087112542549932664509547411608344350946936175877278006227626885122)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3477185746129523200,3477185747471667714,3070233965875637697401241178627,85080734143412216745472401551610253833,206039913584936920983415799535447380490,3333026603089924619,25152634183231396137578366634005005,110873252366,114096837135,3080137487223749159026731192849,10750260563047781441628968149718595423750820376,691532202473600847616202951691865775641114,110874038811,113021456924,34535439789602838319645,20771574470294229302011635870470686,25475914766626949073676149126500896,10102976935376448183220028320195903705259300510370287227440,110875087409,696978715322273234860389243648972665885234,696982703249669319146011483929693956575795,3763604910925408868345193042484,3763624267462954343046103831093,3477198972749943350,2535573237251032055952574419515,3369077396250104380,2476109802223759500195001864765,2535592586410600569467410289215,170160738040834823332775934248253657666,3477185776999666243,30993968323178136404222333468774980,295005647204097169408266821,302259497341747723753034310,302259497341747719458067015,4233768524702356040,112486945353,8600692518713758092571375420576333,93181390088923672619565805196524728480099152073322,291385511383800743386157675,3837508939079094892,3109856503267827205040684044912,84567364210,2416716485631858346873209131635,30830530399284500837764638853993076,20284826292332008431080655447265909,25475914766627096899847914417197686,23204007592449161826801109162463863,3070237594866759871129879515768,3545602941995052142389607207545,25475914766626949163754738743677563,60064508428173338612349,38223563444901229499006,25151406184192814905302504451314304,3070233965875691740596769231490,36601673306234560221828,208709323048358604323386936292168143499,3119751561396466806824578519692,4558128864218321549,3477194561013027471,3477194560209851025,18554916987880809282425836801972385876824101526,3733781919733707576651456385687,696982703330828670541331331641142769619609,18555559510109817453162122857941545811464327846,89888015743992727047366197773692391187617533563600,2436553755751270367225032512210,421299991264161131369759307707336582020579121679545844203984950156,605617590686077565457104743955180897550341454559885333816496788370,93547390213192389468091889715480286640214354039705,163513867845643280026636387312245511080,3603249178606080937,855651671594044571973412882098035556651353042518864559426090330721287973332181937399193747718607388185582,42188542562857342311555012906401313978319136647596276868992220031163831280,7413474566968173039526992125348195962024349889790725722056852085357507293735956732354858677300698487942878207]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13270888419475547527138537328237084409542281771395289265285702942313992906988785920146648170115686451999641060900818673904051507595716300073809249290027352834099087091560312463939044452024062710763684278850392732893412822010639317870763709689095299774934152720509893785631296301810197390189820296831964318113849428148610281471557006165229401550348106256682948023355870773292543245992219725567615285343426533330806526373284044190724409262753334460668893811155757781692513056963310422770335759454229251888223436238882651838802293651747137217128026147554412304043415011956823294712429868958210157904945702541065979762304435301675473995253596338150643280285835396757381010337978750526518039785684964576632277093625779810899319826621552493849634714644466603357369882448664966937587892167377767308240012005530545715901215489082480503150392960428744247845873716004806200334018635760537017768889597077847295026560896314948078165113871452057647399244978411144509362342817100084004123987612406149951575639868471393009138698829678668828409694890405342680655932995938696238834165021835906945403269649154667876660641736427524357307021827917940377432214466415940351187413186169339860123781589306329237617557175568747999669352365673884701960624340353393254968995220380218707612899480104217448695432366538091585810892080566042480188232819056556682583163440343705378533475632492885431866678800808737762255260972751403351247377974850502225844053781028717527463413203026612141872403452847262015367243033667006586114530972763843887415152119479308572257485542640661220101940061745094492317123185569506045164848923480857070445778984593960662259445169825442045397477762600045784532635895312315935949497253318158934334633367827375493462914601262333782583478918084413428569594135909592125964541830737665973359865902739041121425695246463631902648679099249904300979893960539038017316549963762635045028472787008505633782876914100696475614340766142412786870111363327003427269716059766314838844547727022082877769764750871147015020889478405082314843499182432882032128518154116879249487301277863102228331844163049007552746876578195395680177793908043750456433131570515310869768563391229907898746065596463031462859309511317710418414065757238152315465680966939043281800762968293069367313496438790139459379384646950660528486561185309961572878085572976893504630721066375506485127086537008964152779718643883626867942103889366874100461902721379441412168447732906378945114042050380573070914068194956716787676546995586963818237777030483635183967029591666363784809131789780630752865451113690566362483003145040203128792375512905699671253883152299140568543241149701528031785603816444638013467900422660088049063234959799089846118802989484405289438989241938233259162939340668104654351446928233307377662530184575170050533154934195653493082104329159332185426245982601153306645765498669940415257099658081694444759399842004272923308615407020233512576769521235434849090609616310049515235810783466543424707325856254)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [51428221589863419178041761328261767340543068784373794631750809,3369077396250104986,921985396192463793620540279555224903387548405436683424,421299992171557147430590868529164363556332553126702081150738732219,51428221589863419178041761328261767340543068784382590724773149,168831915732862107413519435670656062752,421299991754613582704703946118087290758923276399161132812651107701,3451289535869248891500079585170506675189973849134507083720281316889974,229719520261562581226329467,1383071053683586575675502640647921906947456,11330118071775941227933719255681405331889821059,38483182632077954998364839162549697699428153287193107632728114786970216808695076820502532705990429366270786180548,3451289532453966162897232807755608640633757759051888369580014701024767]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5665388467031088774241430789664226421575540247014893766659752102862910509431362322860013642360626894151658029517796434393678750576789963140265723326353488557648539743829723986189987523839228257358344768827819819330856169806426713594847098258211224515547718555021003569388224680070589903950802778581689832564550880976644574718667564045899441221232378378870910562693069861429524541806668601347399107965003296985171258009982767063269939856270041465902794685500112371327310839802674395951890532962597099076585055518262973998009623046761157029249174900519070061496488680329368990747892564183620104535947332157986497566058357929254030909629700235908466402098370728135796919295684575782227838701881213381322826807492994460783122483758098136142456919485801038604579769795840682995930585818502435184329151600528601573161014530999579586172429338895931898702699144256486367966893912974677747149137567937317190547061834659601079219009785037946396086879239783575615405399612275979060525950066107250937997177064520649414224431240042197797200019389513256417353081684077568223222372588010615200664088148224272882898256162116164192785719523029616041471283106051736960911951156468429885356617243301926603809367700875221321948587724798191561004733652338642468229307402907931866209695236814287549320792394028423715418924378600780307573926050091353165268032906666399184584263035311016546295731036017429679357319538871421496275409267604840264636723149709413258311256263639138845323946549506880336528412712199808698814566746028446503543360804519568346255509076283162779370526216818378294736785844982852534290177031855311934602164776571704807172695246926212656750900200879635952495975594385998521434031175490789104592167850003637981862676027007477079859743602485422825103907306253631967216776816427921298438348603691463383984601775106697008110073978947123744349859583899008951588500989029949857505314422423523543154533683050911297737664672038964507824554672827866058698509148619079883319269806499757223747085979880231133960280050426857717481306929354987447469236616522004230302462990333790752987639187470573300104170010559284777667958643721766045758117145367352305653402837450777471214621921582647923491361759456506685143868513599268149960186746064842234170080664028206666240643430522813806001701960053855687712783615386961453845013706764183641650960000548142988117795434211944035962750131478518954062227938458903069875468228546569750966590557251872825349376124133875653402081964565712955243880457266420672729931502988185804835761464055683518952245866140114609518007191302205494489895281773920535431819403404354506469307827832930868319300809434486184722132306867198416810849689496975458435150142817416553336961834078315235641486053568642959534735231980)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840789780536587258002904658,454574852247070194982983254,2268179395920141925353316783703,2268179395919997801368342042200,49016220653279163164500328074792888127585766879642325825787513,93547390305757836335515726465425945179712637376131,268409573888082166668007044,253892933046530587658666920029402666728,41634785253376148231048228237266018352612819888034561960243983328232838925,137757814835016980372136194797914899116792204498727,6277859083352305147120342606001362620335397661005917362001,939964052963605136430976316860694142766222832213170007,30992789678531565876414271964288857,6277754320356510532260874103262519917895537388972823451531,167502200899823163720376013073421571983,421292960910217498652679378859554723117597246240430447314437838806,3369077396250105815,9244581870353167395584967853479221617528712094502251567082,11240915090981818735418357318105210205590657011,4161710929593571316,152211778552505162300532717286386341880,9318150636877451458326004807813109496064341855944027052028,153544414052531868422849261762176653310,4129922732009881355041239865343]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 240810544346991629714784120859602914134533660885635652966747412254121825840637931066718498106157522185505457586431346263058140002730954099502767487836946084650882606192124598648784115999532017758908157725006679778766613008575615415090520301769540065072788643587543715190436407436721341576818083139139910022375227361217230792642864588995345221105874273081244180272555788850976313988551013790999224179846697377608632397422681370325722885435505045928997464520966238758665709617707505841401465574176534389717571085420571671432632816653281892372850198222451312072353554866152159453501946950890478981805092129411748252374848933334081091678979900710606358877355520888762003370995355481312226142978087853335038146947503286089306311830714849691198434014196591386882479630438605862199462492365603721740633651118035164812895908626777904957205541738228871582136066221967584852488162346898778478169191093644090749366510080321630163150104921379032743222901473793101638143684412328070972799459984397422638425187135501658361276096529544073434944609845057591306655824452579398822937015293529118556151279686035316517906818970938146452235338911096984505159826504551637149075783615145766109166107224203675901200754880925590837924693161803109513574901606199241710704613298799214240527222076269557126572822405770245130844066162020828906818207271204873119330697375256776122583476130925171483911346288843830002937441363682756456004241105868340122483793335120516231008861158780639326710735601847242032454903898306423972013155102254828517514705512185709381208622305779509060356918560766080345888117356156080842872637606605783798774251136637738046263175654038802101551176342966378831429652808592381073636573668699552189361866916893701076232209306829807047061432576559508631289076661612515398919375036211570222909257783714978674231487952963789435643632806240895843268987335717163691416422621080323163013872162771675724813351551233290582776970832198852461593344758165470537554131182891513253919014376039950330769046175981765259489540389501405492275635003806564221000962459598341865171110515539373396073334069213833605981541942989259878355703645333084112294898343415254663836521023163338230731463745644484094643998396485840748624142714730888200766373896508600478756760369106198143842731126565561538639727461836880013340282412577289552241631881828644825363617846501625398808702949983155624932956352492810435570347864318122451447060316795486851843765096948707966676082780940905388654205547488282536398300881550170557300047098713329193904260466433857752267747842287249963813603174903689312505465167971216990105707694015989277343341933914049552353078089579562284912561481369707051815972508403456136125321218823626837899148458539736495979904636957993371241038287864051274982552125112467836268031044028564072723454060156689)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10973224405721326509803093583754330665767049221,2846554257364850694,760351352782753878340561071966731363163117743478741078,766327431684144352082626233308413075914982591426894020,114741705684033830130734413679283952974391093237957,7700185565362701071477117840137249236778696047355537823948,51427363392359438154210986123142042886726724989848546331498756,957901065368815115233848090866190930875162324389042538,229723505208754641722579315,1881894954670117901830983162232,17039816676437517644201890550110716361097058686,51427682172391698838527252574373328269694119438822109659699644,109264279997,305886274782535427839039945,302259497341767516307397066,104432245195,305886274782583811182500303,229723505208754641722579411,46773717442734416140222692635035884433138947463644,470415263419716796566394149286628468778393292319330362193362640071461809365514641666737386764662123036263590620830207]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9875073283600919994055786150463418627850822648193853503296177487979174868997618808190291607661143804162588594389731981217698021424835496577699309355852363649056381980233492180249559445710433392118238909443742145462116213194491089732410608277788655572003422135387576603396902070190598627913701558996366449296360618507490396366198746592048633551758294098419664968161795774858907250359485350271223973921723639146559215659444338727441514599494037208354516025094633703172507087533635144996712041720112107539853445917338790833414903933688787105860947777918847220617514304209115708436114634186033317012165589492662640786660109564423722120054673715339673517887075057647044575142821607685264609828151881125885079682137835623449959615238584765398477820195382263610625989902148496079578485699145813496601511373895637015257771035883718134326839613100146040996624553590661081596064390336082696591799392489708455588259780046098806601352450861899312141191814698183692110935737229655971185427067669213846557097508626810347530945863030107783652154801076425881109699959414415682719281268344066154201626361823537544990675410382078195015485558624049168469137273527108880591366166183886058886949352987871175373991308706625888874987542964771684133502684948415786767300329947722365705484854075529280241860334188908778768452981230746012802341644914969430308971266127395770087117389368039048498182904763350045799135816272376736688973413709782865740296576677837679352836572843853220374804155976112456108983184984397623153237400049135165768193634303490797296938116636507837763683033165605779920495331624419263924105856420606312882736057916266969857910113520254810131495377746111189117705716356529765307833136498046664685926931270036388362880510269611408825448210907812264898430033644597283156312703232755810517546288518348844826133219841641526038041130725193878425097827747096241156458897429006806783064031253330848451661620491694153994232266341995394408858756879538061990446488895055593378287389252531902642658376089841510764506119364499679298901244245372503651146655049107107027541316859749972261004371677045585176749120701874217809848043885870036718762178781005171061589056822823592019545118385331714965174842328123269332184788507555302402714300253008198002707136486625467407632333854683550202400944746641194330585770376601826005904108099284354739633720654724588286987759423939055302571846424672527938040260558481146051433326935089974624130068866061486504360644880322370535551340265331282632104840130870505341837217306026615413406300167874041705404188357008945995600098393549482150233347167219580948969325258449376646237452815878924262707249022667326631079143073011066601812806569122552448847424855523289107349022582332519235691945687660811422685536406579062126985091384748976603155620301726829209)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [110337497651,102821304884,13471011355672093955103893530781914388577622589,4071369955120152699313783069570611414886480696500673979774724700904035,36601799413621734382181,115708041830,3179184781248341435964895009384,4161728521779616361,674707089974923788363528065332253461486269962476517111448143829620,766327431684128018529014028262166833933825866552744776,284086704983006175605200390763858452074259665361449060417710519305311972334428,766327431684100770018172912818556914214273215110749095,8519902906998279781670700210605095284444240825,299849025210905841101970362,25151356629110853625134670737808329,1227283948225165889805998639039794145859872632918219729,33264320470571521794713571252214739,7847134526699538916448995514981938999629231850896705887195,421292960910211510514649652009956096504333848074465793672671042559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 16295642532115201726230316240146902843641869998199417115357522676363307410204505610710901855285382219120150393746218857951956722636946035640783719470077395347838849960707539955118447466983262574139144746533260537375953011126805792664181309691567114606778529636118365413317267596626298219547747509167667603610229064410955544833486907115157760332648375027661650644958660361240832447070967468455433559234740072778497186355513591851352107668512388020618725122160089858832860581774214517132763442667009128912582675322106775363026197650823594140184275684398460580129597732900772869424307791720255106489315570722500695451078476540673544666899935123320553193048380905910537406277963117746978309962120987715020335071253474120718998441974772070111598615273466510638367758366209700271022167243178486132707603538122501775988999297883700925535439503006135706892304996720972643431166965529387577710716907367976090031926856222380283051702434011656258158183223612379816172329561999539886691437254339993688083573525271157654252538904943709496802658053158069513727104444967573805894360712214346121720559487101037584708855816433001146237196515467132877203122266133458236924872140907659329052731434313825833257834979635613154458736968957386552744817216336105273235664087921798715784241458258659231547415153244885392586042424270082713041242501227101760551580359459651261360837744123196836981279842603832309200159463959513234276781740786489256968013389406888673242107727501402485230934247307562403340057894068204493967674642533633514383600781508870175496643718452966824217324457526259490961217885695379858751793585535471449772233786233803138696538206023212266571198561110526314119459710747106022334887875761200424280916212804551914194425535926448327235803436037157439328001434583611243223284126914933266488112204064207775734467130190435764142358858342986752824596447240063949138298454912643184032857292370560560265187556484359707383942173725636530415588333641140590282135425887721606017549187051913447035295721446223836634913302295783019532288940522075666637228051336417811751868005237242953542228298537272147391784782212176011023302679024962120490624260293273652916055203729498199143862465531749154610576081953421508737669678323397320881826558755322733730663741666184994154973223654247908651340277994955221660334332398253505550696873774337138899869032764196176548164997824151147063104568013238442677678745211958997356345395387560941494927444296568450738803755267398460912066314714730367398706985876425315211632379038769298842764794590483200818710660224009055450969495040544711700051169359303363352057755345903525898581524814261281911713656369501285626505413562975036819185532276793469486775942569903196130187017678342562659221371197539500849656952291432450513874876442229373289156)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93545829063000582277608998146796498317172022877327,2436495720376259463445486312593,297423793991242609477622930,297423793991225009503935635,305886274800611403831516310,138851264668665102506403069266277159911379885792414,2436545287220325404174139759775,848832104045734,2505888062421994992503913159854,1881896164924643589893055716530,866424290090283,4161710929593572652,297422907862856752688897327,766327431683888421193061430181451754365445012628872537,10304672454430535894237585413512539,2436545287220325404173333503324,92450951578734858045090892202119678275972127694177,341072160795657406309556243365260411661817427753114494827269405681396311006573,3038616033707237244315992748683865567731452344656534719527392629673846270114307484,19797899906621211475499256397602207,1254949448885521256798517927824137201327121052888778110973357928503123909192410360741517827522,295011697808224143180111299,295005647204026787779190213,28485087820223172222409,116242881994,28272869468656588869257510521221609806214045197253736971158660176273186271,2232337407897719323949993558984027379047910,277563687510919140389226661507021667846123465382504865999521345675633532574446999234645986644677821693387286835115033027191152127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 7309608554038771204068528033893754557066251934016896140378881994684164648980592414438731347745069661298836633655869449101840988662625629560923652687327805488252094719111643378984146086272830492345730287958095442550659271545350366363907002201234107080628940482797939558394700783539866204415717094506421375511297246933865256405466970103667944975755334999658411649626680397387689199867181402856005346570417230855238949449910542352526634633287399490448388977521922943095625224148164266498121927772153974207397574729274597063332167520799078557821184868749003656264971656118925412830181727799893130875940738872714517545814407807073269536687663626011086418722185954450908326034789949584312170062856715543284002145737333321592701154933345811671256831226141444991380641506975157664117206643267200686253609167173680145279497343262603466898994732737531062817335767895958482521665280567372432846466575124130366558658161345092870194461095749371096215467591585936214089486943455535273657464292772796424846669774251911691820095721810964323574123206691746255868834709717094130245088799064372873904982161303367455873003967391421652541658283406886220694610270566935875187638222314812634456699917407374591456787887899225893637650679144962827300051821091312262738037132168169871528708334839720212225643354844904355132053481341855983481640234635593279767265210255130058278054964943635084452004029596620965550353861547979041464462706847703030002103058503705889946308891705125663803115111932033286502262187977340500875796238116097824586107647679875380822865334080887297306220121145543545750353450671658006998820578980805314453571748377542291712949576919124315805572164153814571914704378438270780105279480168997252530142651969905353703799171436810022354596745793606508243234431425766263641176929714924270051957189863844593716493015528672659409009859790656830898912614585575270719488015893418264637186288176496112664233891377593293502867633082215174700227645482401088555551017839252375380013217794229462791704378219439260406513587785201225863902475918141936429899984134096547891914959154987977074281761680264207081785862906063057114811802495812654228970752881732801570262236556513481191824964433060151764354483435173415872480900860931855061197954546476920005745607534600076339894043353639561449738244150215568773567295896588322561864881555729475263718267947095187274580777959972515726503530774274309939546683629354340874161469321768259526852614725825300643574954794506362794485715843342941590220069965714615434640875725223144865139539950101822410406793899815400474826189962552596481420892241489599180197027147201236024757770805286896590036999357811943856439304939793775139528204946913154090711754679278997682586853285722518618060716470456113326658764673934280360399967994651083820141354224571282957100855080285007516)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4090296559280619463344416562879,20528274628697714228548009053462220,20528274693980003635643163840421587,164844231745512195350458477219698384720,82763587033658355031708603848642959666634641688928154226696062,111949291391,3733767409819642805337719971713,3179184781248305400570537844611,6277838131264832273268864077304956789400389975096945975203,3109852876785516261938224766885,51428049971321504689071863178872462969982816861836430636654537,2436545287220379449570032689100,18821502253590358462730224541915143979541791537082674252136749874277932273637248114651,421298585365065782490242174789895038202667149990127914822913138686,25962752021863695240988312292728831]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3828562925756577037499347376633768645208882176184993735269253240567584821964650564040443863678918217039176285027346476163205392379819216273768508892261126927832204446835108641065703859664018874160883770816203200963369749288586886605399749839750175389468662789681850858043836504118561954327188911850084459971981311945214808965576479338207328931587569528200729803868513370134593083451835509084679767878710421066335685475149739326932645620386801727554544238522721461177250675622693170059215792953566285865345761518980889762253730612070482376076276316394200273490895882548017696518621450073215908107503484029547119423466087335755130093272816311755781913241086038460724262612667995688506222785708739001117276378483067360107675010947182518834513036554319649007855258536482566140914177939360207044755628860256806571960009276458294396107816774718182220002233221708286090939796854888902552574604938484313036047940791625766655542280896402627308894015559138444815273013148359568589210696118212602300070644708760806648906459180757115968591784532570660722238891061656100798055310207106663767868601134081524752056856217278176576381031764187582688363609769630670430446049041742154121098864430108273408956588322133312030229557122353165803342467452802486995405014615052328315799085293027342298789708024772473308567526678835474252416736973949810407922145153605184930628638272237611523295832201878856954808843306949308083833963661550174448764782235737703943470784114418104624522815898006726458269803005876277930818383173194965291824624509488953809769332241276976827126081212415807398232962366228079489019491824095606358906378119790873188382655089810456030094655514761359734857151739601015968360804912625077848892558864053210191308170015591193612335312367171976664644603095026652170679996619386485443244577426322107935372507805384876879718992561954096161225028758741430284139400731102396956769591277538868511239599599868910353176136107213317565357859897311643510716904291415947719411663426968762210709388983188694224242770425136212207334296481865295740836616323468257896851006563312360033014638522728339999675109702737969101716089211787424559993572972562468592151598726747509889508968789456647588841224380735436998028655036730820904661224784821205877547545638092218725972481292015919974443944579449508176158506849159773838218433722665125172594045487021271147569189152841226527587724765589318325412443672479316224634525468220832174534535383788836400956727688927346336296145006267507476462182246313741484247295192989486863370255639540217205978539632636912659914030461556008721306056827719542009718425911865486292531280024139882742845763355327468922608576342105681119831394446169776587978283163231839489554739942571406877387348402920002366552990411049775115563302160424478241719564)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297423793991231611942412289,4558137662456602768,25962752079892577412450068075028831,93545829062974660790168631613946747359061232492896,376077810213249,2505888062422049035699441607054,75733233173836181567030328819250489848811206562588068079378844,218839925682793471764898207,15416493386689754138355418243080610,2823705909456346964813662258498324131697872845644743363188833312217025444313833909,51428050010235084808435477189848863375149292919533529348874734,222558905292469334536692717932305261582757552222394496438093709281811615883771,2089872509818930658656141320703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2105246119103118004816024452779044208805617564158635356050371322804663502801078094969030997368146610767550098776710116120306925216035168371879383985986736300023670204110760664840963730581109843641612611668544517843039281445876601365990988971716934072389065995185892754449550515070073203316622251573364078832051874930102446904084696633910491802280074813884912558706134680733074006065995733021588503799956074618117276223161191698364442555102120866355818734582353338565756082487468843141454407270603193391288012673245106303652178283189701690383395028366647684558481519166415433164088633385702272242338890931119437467002108558371575168373912895040777498447866680124903707557864879747980117802360217969383973051643558436131092233873964463809109667225182280879135703895628365721749838658757180436119258778945688245996876330321174143253981740666915936474949567077130151728822876612194623777456974525058918155693574923880362864539984359142678575539707200405778785966930365265681634359464416433958873420645088193793323529848245876636526764148169779568605395610272768015570423816772882218665292799459150652823267417057927424131062044503430021407433934299494990016483671935381763237869412938026074349885189186989738900048267308972356197228221636570903425468998578500703783904133257353385688039500284640320711102189742566898167064631704504092667534110576425482576870086261770363878707284986295236836921830822116101569109063283960489659311433230565528119433980906471431648786643389229482794137174295732045888236512852398584028661368514860718494233156735562048644251961671850073437372342114029382391912172473312294578109052496723905142665921350133759307392858032600097810514066844350738701168798405690286706616074042765756018022874844631366103352056374599980947022943416235695774844348250898377390324394728947535737967510782948907909201715717354826813242725897218163203928233975576651430682205799193671118970996128568565210701553156346394539682708563621509364419909186131855208682248547888452420334344969686356083272349593285345533586909873107997638384970041122609029830205185631951821710823445817190657509001376610617743971990086495991800996812363803763113649799215306263278052062717558338875896770302630060967254927932796627659007893044249706059944166458607233082798090157026585180873708405650146004049089688872508067061587330050826462156652840683580328485529121325148540805712380317652940853522789369139709947506968572803849727585122311320145225098569773693207409641132094200980629011058280684245869431092266663876687563429961093370990259013259899327475475560613504886706764133751914753378054800209216442108575443023431905624377806808788182113598138818087333511859727054974007980862042299985681708015870889057787802621084507650735128793094492389796700429977374343662153795667226269181)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766327431683888421193061459912565764367682990161437217,2535573237251068093547833959008,4053725705950601827,33208048929988852327123,1897360152061827332854364841854854229751204706837615132322191995552512561648673626,28272869511441115024375561134677476417970738393322483730111902518808585125,309517775130387494726542246,6277838131264832273268864077304960418686768149200140411866,64285221931999461837922994459837330794941600621147265504289779,37339615137756255921143,204920244921158327646877228857591497368977394502854979532873235461407309226088129906516991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1938831769115808634144405437011309778550580822799039475645988265603306870825402122139618036967148963028723949646419676243841153068710208736371928681911852168104941359387701112946925823285781681791119760837603262167909264164075404372429584925361440632375830369611902976776370782335653459968181946724121669249337676007601532929311682125032390841393752223028487182280250438810802103202468172471848015701534036622115025276535206333938333509979057381774311628717684324975295450956095968986584678623783535911771738762067614776380436795782951414135995746905990610715172760282209900733983387704294418936590314069708528936939378216352259624461695426606275100591427844975613902719579523368347158715110062826087006421617840934382193597572938154835006035412153637807251367130636340041322572991263670595642018372769487822754651611203254287481458131638580975403168109109177602953467296763932789484385755241638875924153525284119693731125837972887247504255506458129593589724874582830145767941007972904518019970385509330481331430404500765048656354652303638793785561429343800606146322963249468864981793220234097654297006304608326957619893212737122230206454966469098578016273430923184430500469596861632725613720320351566274046277099882193122284092941079796641331538978881086842776667702695583412213169560765306790846205889388117948732595237873677513624913843891566162126339103443892308479481538083460138190598485746371357013707664856993624306020460349966110224900903536864375492642623051219408439645181055005105298072303472983528199899499148170875428894454654874363314731848852098998364254177174422862115220939334397252956720537183802721603576848492864118755228282987617584597788518807026046530738888293675386207789093757468323751602403188087194221370998535207749757908088757286466636882632151668047200732646598356544438740107303567473056699225734813043725056216837340497338480603295542748005055350849957224570477743874678824716912323361505452009608584473259016777648872105218018745041031937246637656383479681618529218519990490424510071330825209948748152686762702975114345169497404608267329869314270583455620928650901838129655289832296198941981298080895800112653144713212611040933813520095305809588242266498367657512249287247025539583700978547379398392449206496089158244213868249218392340744636059147885608560791447362241001102213771538986109042140295075618883618251259985411412027170148906451354342474424937533704428731254288595154270929464679650521971794465875410397754524946671400947248669917241218305192345025187476479457019533408724230929306919392520691447309947746985025578297147516272765779662893323548356972219782798043426032905514536680477334500820712683141337421986682573883015122969609386042546211789710768492709247881288992696746079500990469288623979319898863782827942703600745238762624040)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3441152579250168846,30830530399284500837764638585562127,218839925682793471764898833,2476109802223759500192854385763,166173459246060642724182800826098066532,166173459226252392726390560514222236778,27893711090961402864818,11419168586788899022237381788811858808478803215,170161874024153026237185287772205688086,2535609513881102575485661979944,2525695102902987069333284627758,1897366487533784281003299352273608566035439698567849903036130119447967014046836053,101210694998,3179184781248341435960600044888,170161874024153026236987067785613550938,61873392569053578320622095716912617974242628539179535665898844,33207904792810544178526,231612341010565390871507085634017135007528434908476387473223636615185516897652,2436488465492509421098804028790,421299992122433471176926007025212511973798142760758788101680571862,231612341010565390871335362299145309272775151429558148787587793925188183041499,231612120060276401490028493119404016534410883997837350513288112012712367007226,2436495720376259463445486315004,9220421141901663123862263466278642569427365891559137125887]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 286932915710050239727606977322848778176607819451782682886380925259029537024040542426838469745246639071875922244949655174809961311139894339038168743329209259101968115791756367763057508624977762424440395953989515189816644478718848056735193560470417014884876424677357317370378686248120170364249491845496568528131766060587590063900243624859251651078394740992141871524374742171427166262806929066866240729035202227744852199405954340759782133131576386879456861598025564435430105234257349126515871706838572077495038149626424666981147642990259607016743747894549964810559167682574445478195072084180801026358396810469833601999284343899784224540649226303052840895231867689200397930785342075188462023847798369386823340682942352585076940580879280267321138902062988609231866908295732775678915591746756994600481796747122914167653789249986857059346432398907348033976920712780979930019633874149976974226333019469744058881978419118005618547316114183951322931461303315214049045873806672478728559122078125192550656081458398006044752456744435157493701262734973240854040441640429004801439078269486439273857294327231683716321817059182025853784324943450918063996297465206158923240450437534147607266362112476341415587827724135750044554858860066605360420616347759858090591734677859191105470235873954859067282166622327504223365560529485082766132290693148242454918924255678663247551541284312446340076659615446159555999279095325974950202339964865363718479120852641694303654497672444907181213865614290761318237838440231710166213734104666075383523237472333961177026084229322507069515637110270984977858050697968857500703859309882793332741998480022342159529283979196542195630579740355841845005306360788407934949928576529609315925483138986092346393484888948177773680498463746169205386147097750354351393903705161652011020350607557506733039583345479703642148704109952131544937255529266515637209438550480577255893035344292678827841272809615275020727281202455026273830313895662678010239330992106958662474777706646284174737606814344479199831909802018333934632017327986139238023175546468587224975128848966670084352305689810309788168757139211681310899873292643576837095448762885571455838270297971887843654178053681748210446325596550303340326381008741602845786882838169421826724638724930124148353982769160340081445768843206503451170430522349380444556036898645722611594959244387185798586859784941670585448296481694279728773385754342431476181654959244211986327194554729029358028345226238624742751303940902596454096261096799588931884452708920360619231411934339945689627220484030172157532685302396495761005034214935610912177643060705151196772151856909464268066009214669953252168269759426138728413713704187179115682687657561805757550284360986893293516504929427957088240633156571068293625996063870423811909102589881340532690376765323374800938550865433980)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [278652987691166640697133945905230270574860039163119988292597097885697186375222,25475914766627096899854511486969399,25476548727336052450512877645112948,208709485287821148207919912448893036150,170161874024153019741535122333854705273,2436495720376259463445486315131,4161728521779619452,4594091676042733188,25477232090789476877842319741462156,134469569993613910746960863231662391424443011835738,80427705902265829152585056978344519517,766340220135779434242718411861907025487825115760994142,4594162044788287327,2436545287220325404174138812257,29856974723800044570508589390014307,28272869468656590021882750888007523406943307966566892450057698992616548315,170160170024413896936658058934858950623,2436545287220379449570032691170,2535609513438380730910772799459,2525699947904433569438149093348,169496854308725712685948531468790638570,1499407691035600326401231153327466076582488459575939541190668214253192172432453444313705523199]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 486820887131794320086543869508512948537040128313661579307708894356201671102023390993234622615971898642862295172740471199450996676591979891184412380937917093114397811914155357107158643922258380577632989011678665639392860655063060065396026821796379353525009582931476904457187828469529310614300801737391891567625749840661028276327844553158693310592638088351144260057605272466329068145547377083856621818182391582573747356843704702484107201150394582496056958709099438418032487071819029864446013833758931899449613488901680901192313835609362963147605677282605845916025276696896034124062794247661474652343442970099075305908295952244675289066232443800844091069225506249230053383467445911214122968307809767036266642402210978866313988276631223109229943610115858500247647409406679737793453046836498996938289884042613881795544328989732655977561491683370958375252668206949554899213437133938092987935440997340782449222004576841691991096601611426168005997612089278141458283193527725470488735365454662023990493620436092419581818286208915182808916981220675101142589526068022418929953514801025290695253109826586169461912287291524636584442369886547259089882177173567036387778208962702717052053260096913591949738370462360985442603257286644849733152568871981926241338941533158299350335596276579062584438199099643768328257844704566148332028435527375341460458229550641766444871349020065438711023530305287394699336649528028550526651603687689776063242874050348263528765853990272267032662646615212367843573546772922637407179611932570027424598598637873733079860371427640373150815819030723520701586945556729294740434074486103226264102140314075325148474600249868906568675359282669207073589152980150209014143531740918930983471234943475410247044776948217327130788238396826001585149161019656475014320760430170900774021828872047583546414182355721689387643885204165044740136942572499218606640061611921443246142888656070792276681622469603047821913814286756847464649955228608000248379831524944705890002433155690055250260735997393120083151373972375761646041449249089264049956696256625832287175275742611385210309459148622629591044734847244182579671414480078760135502247727458725196283009979544048937373418245438099082917075423590943401076399737549559108088946987050568901730225574225817428090973085475040978073461210389732203297325983442173396006843179490108448340365721180418503906635359987030209037903078541023920374228705583689210509887862866894017515623391158753036198159466538748227251596334456745094434403803057594552378721184291476574128271328672618012707607144760491295889108623106127892299580517420753598069580355526998856124597308130333421040634488466482839122044626443179589242541384659456161498567963273031798990369560944924049086833461547327737757795889286619534592443939801513111785300509951835188645724439038280316)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [374784861645812063100151914,4594091650541496429,766327431684122570688073254266860166265378311595534603,19797949477422161223124238654187808,25477232093217513443925974993774885,6277838131264832349492113861946980532162893560867999623570,57259990729454504126867,2535573237251068084749592996244,1101574716138690960610193995583132591466699731600943516,297422907862720413247056333,309522645683396074307824078,9024070130995807882521741159862954990498593718369368058331,463028891444386587812347070148446529249091066785835587004678320967471380547570164995089189350554631692001376063105512,3451278011310618899155609239073601326214485450272704519610525216582135,40640933782729315056993061543640298785420473093582131996158330941233113599]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2059998117995452688239603235744496087604370866632231546303184743888012611751007453638333277112961229040544716475320141126215937281849853446945770202236480576959918384411356856486500014772543470684464092824507626348146726499984447065012301575527708823066374626142950383391270192185564526016890513122311341268496951906596631368908470985817676368385355131379538201513928486799464661466850038309606366501390782285202082443859027088491534638875122191015081319295347502932780110432918442994343988615944052934548050568730609486371487152692597185745439164463356893086858479336990989422843079702845215224347199701076713935864788482937249833237639256685702216521609522136589338311627226935937779372712948833320320042309777275442015443693556807302669507860024362811648073214732970057190077590816700344643978312585037296866188516580856584743460249343312796789082345898386358907665594716859883108189122300480750019532666628246605376409296069153104473125360579405362364182244333580501219993310905480535509856366238063537339392280172688735619917630431967007799191743285653570105083948775951533619116587923065408795291685965776006261071044754191012568749815293627025056926982233638667372052480615013079852542135614056220895098791070657803383185563024477205535531751274930497034763068064686349653887643657738699129472060124595195292456499657275184908698036967004239482609134211426497743811834812686185206305609780237752759079974567877195463180676962313573355883661560602203317182395244493454599227701176160146142579106744164994420772623895641279207753012021891147228692073917924317875823052929172524590623051796418616871473643771913640776822192206090223767884394574977058788638949530244050541673485536181607093980454784148557472018857959850280148874471684646342982940031322149962333316807542769000748100951343888629404513102058178309970902826860438580971609244619231409535837904433407329717375954485465952201031494770002769066255140307651358911349468895922080964851948023378900011426948512978743442865166445697642231370173965474433329976121885086123472212150520210130249311239089727207928670882910856910437904345877106317360663279634180376183919837220386024166191836955129519688654943478198648464312293128453954490975647727737372870122205913604226635449689235535026391028928876617126888460002790261309719462077577043075499989206727716724937950993938587390440365772657342308147002816139260928820102267840438660214975310547602727306907281192016740375201893939919920462175548350230821508975909404764018649560902913054053952658443746106130066787304855604670968139200253292546300024566385610008261872644855320131593048542336833722609710448512338711190382884193115745931151518103336828025233028983128048266966292882308814450176824377346907065182600794705418601191691983011049132222548544274962848)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93545829063003240733551050376970890720296618601105,101210303122,3477194576316181412,1043089252487465320161359367596371394788098407765781105647327349649610287598086585254296333311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 670129962242085943444848544954189000528169990299538944156178938709844706429680123282421791793419013617723350912572896497920517215561620687986448618214444795702179642216788413166672350805015024700097836818355064278067002883148730600908712199465859926222235439050185399514219487048248058942512920690224500770805628501621769622835444688372549887890126876502094511318863969045629214087921118711055396557475913375395722547435476484372818236510278479228705934546676689930518791120773566125364753000984534088837393135453877984333013333379894212248395615239806822758424065503154184448989008531670580812650064130707080516632014136685760127162030807771932407007223290624818224325826730449749450440209056121954557817461174899632248695015309048851742687962597817291677165410162192982545872560629388472186409738483992071504873114204439825820600475899770209846635019719662174027530853030593873458186042341144241397789583660721470568097897780818572093388693701167394443394446152851781973380598375781448307188168003683127120448306809719635415169664598541469385698300301623757295846293039544330778591263395303026955944956409345942550165482898671131127808551996460116626649193960548385802987841200160090841307349287113390023718187342388736358698596114374302513342576347924421369863650368247453364431040298230101046652958213802756838896880068865033871792421754617579782557336495740712364048599840455972388200851392500575224563365264613387440797698591271267385994447376097971076427671248693990197308140805213954712284088905323817375561235076202328950468697014750432729795317759209422711969371416363138420060203855339476861089094074311870523360238146942627900161231957219896133126270201292399859035002951478637561498647437147651719359985688125559635672304420720594523046307699101481464235419458395592932147933545311624427285844327819064023195443634291194721414710009527553051513689402150869777966747517444199725397266689496862246839932408752349223224712869827859574401057963922131660011491172485582274306954065386695550908365729262489516060939275375498219898839806535439148479722256185451318062169893526764810453218402860158062727063604844958351294742117598273231124103755048110447342959283576811167879034852076228586201047798267718628232392544740965609333303881238712026591993074883240510005972007716592772427339932949380524328591083716391114544616078542159348773273071768638289099839748131105880339615663080692898958454417947764968939605139586594349931581059375798765828477051309507242425224962816289500510509452897224707024135407439182614486442841015277102835658413656612517834634036440784017467966612585154384271755251036365690083974051136981481692500164292053926078156318456632012646563240891189440333030116113602002790786594025257032484560268)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [88860830731,11240915090981818735414728326298383760608603202,1388510917471296101654011657336384988163279,6277838131264832354965212081702693589404679830508441873738,6277838131264832349492113780738093401974794400713407901134,763346698202397008851205807668268181471171475926330846,12550423221844159954602242793563118720436035209323683009886439284700689479747586733586229832986111]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4845127214840679214478050400210502556820024230681161493756656257571116217039590040192845944380473654610079991289210124482773505257621588741638618369608207058764093601218479224826199786265146257724391999749860006655122562935870944892573283203056430024879230443376654323869592949121897592792818639598211320166828417004258624509376188969385396512521071013512421937970933310187629422915563332541684283000064053228827740623876349257517765947610112791777583349935162147241747330202876143654376767575944078580375458842131900754694710627587671248496762065237560252340595981430856056566560445979723905862225589323319567650684084181924700700169146759042111541759351894674938634694644512316321118977180964841882897083082819198433722450390598048208486594276508340252683380956540728968096079801319407740579823386470091764729104132771307465282731243962041784272473956670284857484530207279011333174290552130675397281697227174948863261989370007924054964503222163336273260404892988538321616442360846398263038604748550021517658472789919057472713453584770220329708634042898989656839634103032680191564229738604455847030920880693478942700568812587359377875394242423845130339007098833224492169429529610619845304297682572798426896217246987835217522237440513815640114526186451974287459749643065495228891028416235083527874650209498800433021282885833553937992561295108244939789836201258934264826151294276395012025823611053394863383093439667719175628778878922400729694076378824488975926614814024041590347941964571124661228128695570620578621569379803579778136948718930024288752228672366026151396555595114006187704841922424056159041785999484724020707125180380303977038103136605406894573934650851559934405782367126520219092197887144673450835471019663931594937989074584731860585924245661875104806176766111443960673559955802674284243675988622090439799917833822901682873756720815590608080080141255844279884100550806969076007176909748539571203299762037519934061384973092745650909281234928304860762635792532398434338340542571567239602911156072814715731511999710086249404472048797266408902787703984244036793383485434217987886427353231808726172012065372345187574420304957637679270348281442027528935167471911903716810349401411979447559271269179407279788138571019125575098400834686338725972743179725853154355897341331450113192051467302515261014497495000161697283963127770797545210644178409074233111017643369089226747579376059862060615114740810925542009517041726929799019652879460332484699123347707847521272333114232174400651947036604382721927482269272986923009633072555088975734014903252286956146120049872098590039381489464968322762253848885571444710524092513385931756704405207967198750118695909408977263654624763689692402488178610563424063614968590571538454540271553923792893)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [113558531623,1361274368951777881971129073968717129920043,166171187616183823482803831041543450156,86178115275,696941492394576847197334737096691457797837,24502240312974299003035039470792438,11419168586792387784856095847502579520366882551,2535607095586435228294755266299,205376111140952781382079254139010952963,85080409565421719069190764119618367238,275159607235239617200023450577058017034,309522350535444721643171595,20771693327046291377819240342892304,11419359149571946347687962239443373379659673366,605597105315898456505115691703491465193539103452236415726379249442,25962752021863400147132925538184995,102284242760,4110115682525797128192438841167,102284111707,508035311677276,295012141268764616517890003,6277838131264832354959230555721661467976612698737180323804,40640933756395618298105463561786142925161733142674391381970762322062782444,379079801898025673091429424411847293339839208235700426851431197034376013983743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 61838261599458220631731576289154831749634007745208926760490801161225245830035450026123314715039015657250446991146375524894919465331257218852268805079673354339202247878152624864639931404336501337588083162882753418243635599138695370807553036135201442180879370986154562419875379707820135691556430837506533208733727694366627819798628334936371353391354966933677656138340790081448063400355191983847439715785879423317304599265057015473429497920013048866964119691790629158525361383640824318927124191095315340916500840400690718180318865136663513092961954666090411449596251651982697945184391454825414975295402930602145562830389489504161802360565846712178004975238941344894349583511212799314299721583543500799616804066754933610158023112454467084904670920273736867197728193053924677057774172472330713948554629705479370762394934447718336986248748263873855263638910600236749261061227880216770832870586282960727550182047899548843476613797691793371342194426107977610399730968242724637509627807706630749632778004435987261292418121180143103097196938002546147242545304220249759666121108655934799737574747615261695977546964407314779382254818559311290281938406808711609067424261138414992062600750203325197305104982420638680306225623893068050883513542710694285608078808520299237639479461363287149659460642972768900293282092361691115585642503513489410999149795378501543694369161736555251963340748338315279874930667102399215288671031682945735178527552016980837629145001849685640000152179961508822947485648089574825809749440195246774026547329123036311256193183053526836240122001783858156697323025322843007044776240205080240187711708344732872729987598744697216694442460589563023463049778198309149841020396130841219569285914351256482969034319950982442506553702395455599266548677653124258919226405545717377475206950046183144814898284694432293593101881695887779944092905069568691923628645608023941806470567314463016612883844034770806829081669476389785806711596656605262946671058987532248028232259837493893511723834247174573456081371505251534778122094126485451639436606973650519724894138273209201651931125880439163409476419557820847485987588260381647124290118765176924373492406802880299067673942859425671294555552669637932874749798600513347500144211954711100899782030735696983815537944796516448169968001693155075441173505706709116393796501823644256356866974419530473161050665885655841577501821190445984386237971232446569719021642857418707862983064275156210552761507518011486156691818523531501758193564070365697462397566242523441553039979506057042712849749049295109309960611201669222169112049833688204849150037140458140607604788479929196548803720099006539505531063717164662311806117849067124361903937158934657347298653795342549476271023151405262500116542230855526820043146504027272336001799027893388890245117855484347829631453778941844)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [4594091650541367346,25151356629111296455078831629250611,25152713539559085437913798896758874,4540037459091042407,170161873994442465294372205366151098532,1372103583429111348152337637518645495410861,1393966072005901219523683992824435402879150,3110013682957681929533867339963,37634799062920428171455,393664356036912,37634798794635295502643,116243083572,921985396192463793620540279555225493737408558083256635,11419168586788898962806585987637358364252877135,25476934987603656580894705579700593,5841918321912274603036713589158258,20771693327045553219814912639545766,1245245807094852705923793406634198820172851673034142143,2416686261896018120989584470465,6277838131264832354936632219459826435216977454511395615209,421299992220423381266252408477080277291962014346593140095597916663,108189168120,903970187739979736387185056896537246283775578498511359]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 311345592885120348368881231706861854294138246965950990788221975428175407538426738847178255488385553617117977819290913055002642027972522367310760562247174564054884218824666369931472205925433209406580469851115569829201729348856772271663388626094494470064841400900614352355476585691034330886606256657781233733799101901584201850162076996052761393100628380945465801732044022033104080114786978440005903861924710347200316292094791171924823415264246196000358760663953391391721788798211493565224850834645581341375197042309860763193936667895230205864331784108486764915707589686907569331367001849199405702567965365596184671534503583757840756030961112026342691767236320636283673258166061429378822609613153977141042324086260450800141581075621560400015749941106879557790908761458785287958171729982279531887672069431322734834897117457703335489888915491864006139909654207164122999587973245049999880802417453401330165612842545518543703422801726921108204654606321057641540381408740261810112358895814527095668603840407050991343044298795278437183181349645297917866847289628038964063590108545324799032871850844333644187259701675919341605827504049769917523954366212211197050914451003189305361290977596958810596565938748610373711069828475319717603849922400759977528223836899743919670652869891185521037540102609379702750993066706507762854158862601610542574225901464881647380792244767469075547098336855580500415212036137675528743661553331919623244774797551689283289619990103147459549034962137828851242766660202179359011161696906066983769757570689929749669919709898864525281753633048210978343242209179772009407972776852975694352134911859041011481346853681311322982539608872394194170596779234119246315856190746579200139706186343066103853010123478061625052731654018041957477929768656519144358216600231629180969117758433444773039377406948983068827031517720608344164022731415031036505281026815686420636852842060037085152293134574472651930424907781761281015241495855835670781526349348577133846038217734942259948732891894619346389435058154044574117367250348770812423389792646939575369697878202123752908610715991194371426333033554768700879126074141831511070287994722249598564149845854410491347116132409530469810117317098606610341622241570234463399454575890536657833059767038127275305973739855302576480644328004115012058567356966396123651054109269162606853962478103888891641638050894399828698995593791229719117494130421329431515521220395101472911277180349852707110634981018776133187798678327917129785496434572282978916789775423718903843511892240380116774466784820908976658043163790605553782596083332178309566149526342442748412885246212978814608431471852985421014790254639874428206415708142965984991716248412717074309662145866613851541682104121738710240925453883529786268240567770768592373216793833614048950853417684780441371665299307279336436922392588062333)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [25477232093217512236695176133128726,114097173211,1393941477879504267920725828569013471851268,149812393067934484545755346517851862398563823563547,3783299521305122776650426037021,19959772941322316947979109538444065,18287661981695822283105577121369513093571719978,3477198972749034283,25476618072538994457226647624921905,3644709474417733119098649588531,295012731510465797989479220,3477198975971046197,2535573237251068093545417585463,2505820363165869924273438307131,114096780092,2416686261896018050609565053758,84413118002228051727808036518541374276,114094945093,8600633083084024581014113005089608,297422907862856753225904976,105503961937,393664356102994,4288366958481865786329352319828,642530212165224627797439172829179458302807,376077273346904,7552904366339548134841564418568396122140840022121326752602,170161874024157863711621393336489620320,265991427100934532141822817,3070196483124643542324197962594,102284047203,11151559630452964428920575369611756411151790951,108808341820198209905570665,308310620360366529175761770,3070196483567473486485089399659,170161874024153026237221331964535845741,459410703171527897864090479,459410703171552091414868849,459410703171527889273860979,3050406367162404153156858983285,4594197249559835510,71786506460144258936858119873542566776,113023103866,102285620094,2535573237251068091348810642304,115168162689,3109854085711353904159242662787,23204007622672750453357972837708676,2535607095586705448665343505285,4558058452253815686,4594091680337703815,664302963572076130396118206641637491356552,2436495720376259463444412576649,111947723658,47857481859109981452440282353535562635,297431321235707770099151756,278652987691173227938255237404371652841647962027738803741315994505008247124909,14005918903577455218296457596034950816995390383,1043088257840977679200652680360497750026039359404734692050217002347850917461434468422208369589,1388480343035991466508737271181790590448586,231612340916159498788143256789611605689739058889451613281258492697788659184590,4575940928966800335,1897365582908087114474139319675540056805862983795953060165285270605660800555070418,28272492017881102008627018746596721240990342484524122126383659879373091799,1393965407148454926619593056946710033085405,1897368297227267831042553311996031444874171070057928468222403836032707356968006655]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1291054422650939064684950137592326186579184050252182901561093213723995347350866357564028061960243493903052116069161805239811262078193614124399914676987799590439354765008226914502690761548837661096296477473934674342932922635079604387918162633697964668507070647501804671172875233976986474716690942090445197122644406832422207067947820304057025616548369747430362476352520279334175346380489832113551246833047440859060015631540869665002983322530747240532065090247531652170247130915489127927098366700070568459921727351730595245470109099106949784651477115818881508416945120057222375998269290050257550531231409443095898163950506013872093045092321960232133691559260366397813832003728545851840782962165568839719309968519495964301526372297276237413400085953505117896731764314449001653125966074865280392038292717137193949255097452657446597525188106302331957698143196299679844180682518113701991555484227934126753359038259942208811411275804735861727681198926030259040724575608768575085307697122064561188787398567041122234639565597739132439713677843828546030359266589236966713894000626731133539279298153696074934797717956907947416060331319378950787142738684263082009274961519943875766823527178574539190830595236380945904911700834831248550471304520685756984102627922048140867296314433845054012899290249355120368403553403874863450961360205262611352543110495244224612035078275333662575442202359858337300137749865218881146266643328040821141163081004082590949838972247922395155950770024175845605964831873212672263435134377212584725753977425479381028334870319911680985897757930482605465801962694711412308725653895619676345586882421250821879561891686852065658970975836265987312235868235565763340919918268705855530747855548872421288286703816787819218143166701236390765639349424197751365514653826383923833179871109801254797050333256230482738875807288470220344165866788732087041808870113870467157991082717120134592127227886534601768225530182798436428759623613468922572523701122810030003151733119213404790675951843821235770922508022569060767427562901778790817933382390344595331886949490694924251013804231133838693527365807459168483574341268219420278047051388740506871556319885821099148413439881655213941222362072902536239434066276952668869335139422040997272516263404401924299796703318131006332316186475666501298736688032731077732307880631291372824494384603486478344341837560767163823046355865650973606960089110050770422621737229101221673609849646109059425585947581791004644394193237941623481699886046956144041537946728200680692387675373951043625818639843613000176062274832782310328587221581974440092591524460061388012330599091944751333065904043419436326117953154133314919237471466487605395285582229784259768961239172790752665137346048420657714135690436706561155594851866614810828542907242932261432931766882512619076143846989381631673700463688398004054552371849528417857454172539636375161860189790543134491199796450331561121845508130213685796995830261518381512644994184207298722168785918451104826126115030539612237310621991186859188)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3279003203606328323,29518267666326742807595,231611125831351688160413010992477666349269612806044243834319577311504026219586,20771574448530612043040613488145479,421292960910211510878731525560373534902231657084281962639975167162,231612341010565387657287634289357011468154230322511164212807706931840129873097,156175039473760269819996507588534317569712855002664657813329483306373622725022787683923160,25476618036262660111165412687459545,24892342522797075908020899654995494861002272081010221954737703101065033565594410988772,20771713137713992172277761085977831,11419293827322010605523841900147991065182090473,2535592580064181927612213376234,20771574454571847336582508207617261,231612120033316454822951416102390898984240028902583353691093106964692665808231,170161873954822339850827792395515409772,3119751561396466806824579052909,8544987154386990966154904798302434768289622197643012391081272949714240694299171431082994794149259,10036386238300828305874384509819460427024414099,20771713123201273769947311000171927,1233273551681777023901272782107659046585003934486377886,1227286875599762311500907668148751079717304770826778025,4053716906638194090,2525695111463248951900774839725,23205285176793292965801668733908398,1393966071437904609267349888834054372472247,20771713129250330969517005964522939,20771713129250773691374776335939007,1393966071437904593549247964258858303403462,1377625861543297490820921255582927139583438,231612230461258003471971916271569140492922293667022119619317570610263907284431,1897368296785529104901290078957423267207828729026968957267177999353917700352423423]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3931239035398566433299027321221815139723351824427131518962908778499804797014487549439236996497023473152983993522873761519790299548416940841599872244048225430839874659168566829338311103152875591612803481102870843623528002994964033043152817343848947731938872754151785391005847926618434360995058188500055247609131519491537113339991205575725172951442695664581808253963898635832984012513761552525775933559479471399304124518240682435958414585475664373834839344682729633498320420038132881635688941298210492467377676123993064155312961914131696735279756966112874288353632683395680646849985417682417697338167466605986001234506606941725495364286533514157923424033327849727455250443905515060977348368026144854422260725289132163842417162015875372644111022850501004963388996663963722377609936590826270296566172664685904660789071162913279403567341292006161655389596758351365050899262482442779159055608482213980219141325190542003978443810774049293548420384874432255323114745404112465388659860679751241416005293592425018858771189119553700528754694207945119677172860166143039853790270198372620626109853208771014589225036623931398597808074706160450799998080010606733528390713130719059546543275659547897439736153261757651382413827241329969467730709621903832384805804657599765697755614355529192447234399332637741903683796348998874687881116965512365328020870115893096929728484809951298795632011611566030139623025982612395531696925980498546489173381269816279843451642242174325585945743617489562684321746257621450984148896264857767805978935449140248662286601645266789682677820259759722748523826913495191522168357587000928988632591869038680497508691522900454099603757367568300958535438823768636718031642868798946555255270675902860897135338968737406616596287597081764405935069023500212230361280802035321933237250880630103028540578923364129263947588943194220619549457077142795463949865532375467391213300820806617044733104158042024737853748495401390340423156523085087418411499011407144215050708745419224320995905205740017712722659312292672215067695566946497149745253901168564884102105371025323209000293785401519728502554560725800862413030885645722892433434839948767838351442267444223282273745791448005109942899220688895229747705881654666047149788855146897160552946010865144970450696971433387065709155578405646063086399837910036301274868522351946606346638986897226422824374093996780061525356624527915323902243794420476544463260099685453557091705539694999681222918337652388186108905792958231276924616441645232363083268773069068635565098771914321532357758595707894996994617094532291763572721951277388282369542299137963545461223292431236592765361818158303763705994928720706955179991565818474606859027012724571698109833331106245436209231723770964261052739330471894612254348667912968827523353900638156748150154847961441377686501795067839438364501555586254773366337378504362039588635150637480988533)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20771713137713992640713696326039309,1252323525821113308850080198654436314691342,78432646458880715076033638846721898257,33207742636835680073511,305892768721132872779904847,9817726239907819556344849301518161,421292960910217497554813442271452226746227670863417283281629394770,748378000351235261969053591357011586389755043538089815,170156843372481726690793128942149187424,421298183630554718840762309585306334747538288178577731511098193780,6277754320354413957302593598223495241718620871785637656456,20284846099372637051291845802932106,4522025277860919183,766327431684144353414856213891227954567873380373411808,1393964742534427373173167217498737822545890,34831632655246777530340,51428270740486842351680002423391612552267563007062326234593277,299847991904976554378934270,25962752021863695313050305718925311]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34015257093196376845292319480132195762594861272218876680229289693130642956531007126759494940355971427528296719933116502740644884011324959402001750041919873280709261647118439742161373328789117616977459814887318089834792920999589779378051256950165491257147731945350477611544784478887202330801387349082432927941537733007275028598298304327435499873168575735291672796943655158362602114665727131845193547410342621635948124038573999920650351409944597613972665777979021996492657073894878937268271039431372272474692713703555391239946121856195203964043053732559986662474332060896651895644999606051723851101095597170049961818101962816015513463349277993531246705671511003023612708653372887197982417772809690160776527689525178903982167394509172878005078371336693568621821726454788696581325667317235164172843144306381763369993032552948525940255713029976102374775174544560012927759777566674260569932262561862893014828087637179930702576032251693659093536025158215464155425717719518350664267322568481725799244863503819611528116100516737261482856797490434213072916973501044608844553814411959533338835014480024334169517037199320424055394477016868729799400155816590158370863810272952329156729297336945164793783652808923938985222025184295083935516601831317875818833038548073931963175787989080415503057997630225252610403664060516863342706494659943009646075330054379345652247248044160924386516789354188424063844618436851811143147708007382632227818711237403712146140059305334153181333310654140727023330444225518446473214388796067082424818718572993328305512647188809746891758823729694768032870438894178088937736077345348316732271530276632747427087963879001730676496106108501375160262925590863080332517369706775931563802105972802734662812920767752536600651001782500906686936173813715047744855674571527091609101509444298704057867793442365467226557624941571657552660234525331634849309931883513399607111812931509751726391601294651858567646361249042107224284385829463807719729957563335333943772887621420177816863925401480999728282786151169742756339616731485223192713668289993539412014865314773861600250962921772828468881720867936628074151819050141648820269952856077239308338016131887299616185919375958080382954165184819761579144584367426021574416374912359795050300307191419277094583585911242701756049527200542689656465550086239899685431873181355057471634249430455247888807783093997240472107474189822656702131860661532683127368505983673024777599874238823732435140928992085292452224951125521115180901758106282192106978454359261181568740143856371752538535423916181815573473457022237239632245614184146956617045767872789648189659278557332841157385662974684920163405599784520102501919778917282875053324687231771144170824326651251756740461081613986597037002938286478192077579446314100131570159901538281260891565701804263351926808988389514798226358816)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [25962752021863695222973909487761408,3440877671008909317,116934136551436289893226915064429211813448064088071,302259202013680962824386568,102820984841,696978715322273208258412699375977609836563,46773628239753619989043458146156486531266333030433,57850286539813209782306,3477194576313595939,6277754320356332104521214537596582246639591608847374727206,309520579395704286870812712,4558164037853526057,15416364615533355892062609932007469,2476113429001218344082526877743,2080011867345974157466462842796447872038963,302259201437125628630382646,1393956099956009161378090131221449120823352,16950243347468194115653557255138048141103118395,114741705656808581752764157055650083207239662286909,152007945772857442984475133914417482723233639610439,2535592586705766489045004105801,4053725705953753162,56965455423790133950539,9087004830548429895833728833828943,3783299521305176830842949810256,25962752021863695313052503131994193,25475964287855740921818967542937684,30019224103154753232419264168441946,302259201436973890924394588,3109852876785534289526578067550,113023039584,3152887019799787617,16815458861065705349108223685051515636670183534,170160738040838450110667178679881971824,170160737931881590995245956592680843380,2535592580064073812629827598454,93546141311562271877036200222739716070040859719803,33207742581858219571325,1137515968105344382965258112406519603320772107127142526,374779844185467209630333055,3763492480381246578309720881281,25151356648454109460826506562877570,1099418915043443793822948604035,305886716765732463999432839,25962128096456822802563098969946249,25475964356764069755843485191026826,2535607094258377719380438399116,35569520432581857261710,302267467199971058545211535,103894136976,120899075936034176599931026,120899075990083970003450003,4594091676043065492,2525628602831737796346843478167,2535592586705838553247386482845,101554786866472840134736032,2416686261896018120991195084961,295012731618618168333973666,3369077396246771972,6277853097041598607057602455333184372470951930460651829573,302259497341694940752460103,3369068598006266184,2972734208815282506,287758586387072642670770508,2416686261895964053599159990607,463037332984372599205935442,2535573237251068093545686415699,2476109800747281267381585754457,2535573237251068093547833899354,276871759909884336914479463,559785095598262838849893139228559049096801204408138099,2089864041286760525179498969502,309522645683343303389428127,309522645683378487761516960,309522645467170521275644321,309522645683378490714995106,287758586387105640099297700,280504883805360293988743589,287758586387105640100346278,287758438723048069036980647,255110504176344731574188456,255110504176208392132344233,168831428895608079888427720915545176490,2357317127804789675433737370027,255110504176344732111190444,308304569161698425573030319,1911606726310250776808783690178,30506576413991361297124473781664195,620406646037526212659353514304974962202257014345834817562826750419,1252324191165416587861396011108451980130772,1355845140690974540594698501302446861040089,573443560706655073627550031105851126876457006068359025131744937209716299912745624833416346632381231774190,5885414503230345231788057005219504204820706004548921833978,2535534551182082512452666276347,255111095210840011599067645,287755486163026786856942079]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 534216820320847700070630449503659787436047839895834862728856094127547760928821512109115438244256296684820630406324313675912392928361381737714334979999248332136629702352306113568761314379400542692358604281816374878295637969750802566595328661970080221525081868074626595809805023695617391752856168799785932956208158127866379027911709443632998613506469990554266026512226284666251578975158203635014225434835256413191477413265154100161990287810622724451186950631112152542934541301010437970110297894233649357824442983251595141748207904245772679329942812449312792429362572235723544274544384826192248118540113737514379648567409160970208559516503014227961996141122187421720014985745184015969250109618375975506810894068911588781332017123320212054429784645114372269803892777810861553957796806964448881661469303935288704229291161449263113750371686104390051818999279056286618000902269923546411159342412911842019512309200283290996120519120425816249742962054738745964427812475226619086217252663603214335861608540218280862373224289267525514840608300338899120764166769869051853371321980894360128201515922444625723911432572285786167557850749242339590318854898594293153444450194232838980865057701328789570854718066813429439264032284422072014055364777920237525174395724880939321734062953961916939718549459493363510451075364304829612929269639532013139009977038466000989933640706142647313392664679478377796162674850090223869466490091171658842536423240928104483070254431938462555457552596161250733591779925360740449784007149315285181501088904745900518244618287993597676727946760494072735013520260330998037666462895334181218135133890785989384449503763878402174788249227618216926315341333004923948300420684392328209598493068970582212509646031984378933910660291522673642402024150303514432677842868006432615801464835781561421888247656950179060538740719678841933184745855395690538281595236061760078739132663968774944414234065620651653867891914675445377800610997690274798463028799128828464543501045642001016989851309163899832454492918310647595482657781437317506077924329294031521458019610125456942512986462603884921189320077570010473907596624806597831914654310664820078105384865547104033183819124202168008061750649945321029283035573243964141415731233377461543373979852514301331635269653247550178020046785476744974971495036004494873810984626960197105326035793160642936647220519399407958512209547698277448025959839972456631080863160139136852827244882408380315921004878534441140931073263096807785395493947289654901166996812465511373054651075365163481035512022563778317882609031278255454497324946947944538386472812024337116382423504004037575496156202425626986720350772873568633521746713451783361722636274079460432651272998900946757213017355048581518086609730993682354126303427344164451000812338022892353782386712556581757592595565240544459156755810888446237030636136173267376254235253804948747313901351706882505059967233880358353642703059758451388139598645395073233325280204680862169652837061363243892595193806450380467491238786999191149542506144538761868244562106812983408812577304869800511497351256720025357503973715437896420124735200634147622462158739145921466220488551627862382529052688747073896)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [17038738568856073429723649620943569412069210767,1911606726310196729210108197520,1763032157536780691038927043220,168831428895606870224468045977959512867,2476113429001218337484919356210,309517775202462680950520663,309517479982376745077554008,5149771111006187876937733787949942863865502681141497419572638039128933,3675253993133488998,85080896392779479539679114294409542585,11374692338910596229381475954159636119389977534,273244834624853291473386432,2386975699329657326732950682605,309520579305700488205843442,86969785433220002427147821953558288531361381989363,4341982467162586100,766327431684111684977592511624837827606336463595027445,930964861716930720564104907504117656496488217524845565,2535592586410672633658515602431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1772789812349586553140834645469064247763461829519256121189226794110741567780259668483766770125400221325226213334415882459908421353364207260745286433242413132628791822593609135880143286607784721454061805206900376210901681282837643335799003743557396352358190123698641718455150441627503002992173947065402944684284898695852942364305185659452718776420648015995057521409349272241074547364990264228126841308335303329140624905270645648109369250920791886816299843149182787506610428781268433607148215169528097981011367386779898477225661662407357909484682597575307459538642908719501636089993712422228971061249585812133766993320302436557035782801593726304904000621656962149855375516046621479546001462637988144836548974950780592304195308499208452248229193443879562499951238500450648605141383774511631974290569760077359718530065563960642964946269216623174266095482037767281940171174785297862201345294166286565309108049725426932240828156118065713081271868487664801607259882489704777156349475348942104337867773729849347122387110923158946526148625145562060979025741075474504209188575368107644598257140281835752208861207877357506423412861403883164119647417290223718294183513717296399999681239514598585484048511421740417822104400408894592524964605310940877716668979318483663268700905062413255887219735246476746118368280082764753268439526053364688892963327306122002783197270563901064071175482748949825614418645579710201544939689519612610876204865292123652034865720370466584023520856715333625092342473785952684084816222073287087747836894243565932850678056076368705652654412092731399975611713020951802544851752168635066146463626100184301096688174196006128867094249469057658518432424819890034043595519346114516991442311572843009411122345941320787297883260446457583683002368827843442608757845917824340030496147426148559710405593042029115927097402125469418380805539554449159606062674664233241166626046110810887304267765291597182143247584212639611814875099702995789647393152412703375743040699424786495560845832174676091148013007500482081015415154377718181730825871664640783854939164997940350222625312080722957865595075892656131564689758222068557705924039616224074289435451032465282013190638452029018372825667572799037866054438440019487315998369374330365279188308152665753831855813713068866415542611846854702249895221447884488174886559384802403006521215203778298716545929708288062707909903437002128272470325472716371837426328704666357489621128632212748814103105130810209295503230614762508325658399460653452719306124018730915438287368904814691695402729503036618230385733224279646965852369513138468129673397026454733181686197316804821863329829527695049522210917720503913347671816509562824910957889627785129756429126564978534718251118049681097300314007614608501656612466940427954300235480408502599362213276974066346177836422268493)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [20771574467876229206003297687878657,160191365525838453668683377124073618436,11419293828651806142326854143336187789579140105,2386996253282308170458212514969,169496124072522344049376725302693575841,309520579431865049446628515,11419370053896082270756466032342572712672017575,85080409565427763549958279939491347665,3801471333081693394,1125503515420822102858031511846707343954196577222671580,766327431684133463049075451686499483581212096760560981,766335104880048773426239445321679579758520517317803508,421291554398061074973340202937212872045628865412880742793290300927]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 50687955196173631222082317597380056470495608312634931654014166154056353041911306376903077027685628895469802268029505449120768236379697237640341996778654288432938588290594336007052408416153851154942257320386039394004491406433139553604068371615607344060178175961035864820694211919469426325631159193517930312292670386850316557821390890297928829260155332951403754772778972910504913560979463604490886092924449926870265894440386021248869660928204250293662266278462462471809747813320812002364024550721557245585944506402444002283584225538750263086041445960260628373289938163264023716513892325959043706176551113202123340303565992273613468629487453005327123321069797306779200661230439179403985558977857856403654901660839927198949637883725938439354692522398402315371208233843246884335341925014348495406836893415154369114135595866233892597626822184141512265660537856184883039910106115965161820690843079762437404928203227840183134443455056071919913535284550582372221208479736622527521287729368539806391246662305804920977976198815591134916405611210245649166306392808625161954755380145938452760633713853804604869959416880771828304616882130374082795742514493295665108063540469320584541991191371082987827255626765410923720101171737450063158255788853458779009767870208983582624515403752101530013955211011177584898608468663764258496629594539000194856960308740138985644822396053722873026373192826068280402977975752515121753097526961092454505532081729983246241542453717029636383738727142244589910200934339476428631620003618901519454088781040622305630829503110547430251121807903674096639743229484118806213491778291694606448182361406572589711209284247977365250479119939612848034115756109035769270229650506282910237824136271630500831580580087145150597963167666074695171010206732228017208206798335027870093891570474872191175723335557624059332974122987800636591912326112323534346111263425634359502973250511854778582600124472639343530227937815102758237828858273700604520887155818535598764991399100284905471382157018148640080529469108303980536606858414529845752625888403576668579696925284077039549844045712546106121731700823716493884766095971418739407024431664807914140527146685232350511471128760551942020440173942597600661220913153196061797301689969917973688480256148620090972834633100995464670547516213976079467651796050081918401741126492100435405354828692818347336408584524967085915483733884957690056491045820251281264669812603103110710066901585960813788655695550585059933129057685769477560742085399212507223414414369172279556655763009402969488479308951120641720042390355988033976156132283481536437795215293424218396714207414468111730256063557673993809073102711648347379106325482272111129068861764483560387800206387364053821183380202801055940665151651774919899178831847078154376494233135195484626362260)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [287758438723048069842288136,766340952314009142561337162370511397337004487390772847,113277127121055538793767369857340445254305074101884,276871759909884333155499660,287758586297000650121363087,2297889961289993362286306639505,287758586026685715627327125,309518217924302857793486486,257528946796050264481152664,139584156473190530322943382098342048556203567431409,3783299521305122776637540646653,150546087851787397230952756506437988884651192106762,20771713103856247263142337915567890,1125539690530365676012400427145822247933263171578150778,1393941477879504272757609698648247582506889,255111390304719586532736907,255111390304719590827704205,255110504752891269138300815,538783247908753,538787543924627,14929616471421500385881686692741016,2535603467922793871792566583195,3981454775251779485,3909566506004529054,3909460952888262560,538793985327010,538787542876068,3404862071351426983,3404848875600494506,3332804476239757227,3333035376365944749,3333035373681590191,3333000191993855921,3333000189309501363,2756530648966119349,295005647095979992025808822,295005056800169633320157111,2535567196016494986795332616122,2972595670350184379,2972696825419939772,2972696838305103806,2684330109825859521,4522139652303306690,4522139643713372099,3441027209422127045,309521907309153001846816710,4305718348078333897,4305718350764523468,4017487970315485135,309513052259448694551625680,309513052259448690256658385,309513052187373504032686034,309521907597383377998528467,302266581504034150681624533,393664356237270,3441027207812300761,3441027207811514332,3441027209423044573,551988661927903,3440890868369670114,3440890868370194404,3440877673156919271,3441027207812038634,4233759698275745771,3080783218087509997,302259497161586142177214446,229723652836803212342018031,228505427822304283287535604,285334240503047353600983029,2337477442784965238618590199802,39192739835,499217473880061,2972696838304841727]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2419767957958515336237382575201640666232667713221048448653488547034192187916626495452008470925679170081742664941751843221806889880358006744528079388981832562699680462956577988857279077502050082535614600309301540103048088622895966387020630658437580103949933977488487682134524283499108162351834711578503614683673437166490881188549919673821907216667055084121406436659945894468731376913917480643713763322336603142423024569706833596901511504575622604025899086147619452365553416780008179329206873810695282412565079617289514798096533191636556483174311864937988727058962936843979977222649991482109584970447487581659502598464052696825518944222200711630846537908581814298265903722833880865932915059914253128775685429473392326488988691903837632563223998506895544537340256561508106687354253032869147305674375890948243417315704193647668026011791619521199074585868753251743251067730520532118121764200638660066585698874427511036465388190632583048616134790803465775478806427447040630341910654533263936538996809438148054496563335643534369182997617468524436735109698970672996177178391335235989889958668918615538301839018208775240311845071419207426069921505912743228832603646390537403754922285286945635309065046133322214640069368015155911221211837976139870566102878214322542858544173349399753417425464201948052075714277837695730457466915169776585864213541091545865266433783981148800460396318184907772148469825747223926779212803978454593497180196771550346210369175453669844150204232653229384575032809501080207242497112708699355696557502931380603461446478010112462982548040632390447244944935329069280438769854213460810905388224217478192668093221735149891614842004451820187251766394417994865849315230483434830575610828558975074315536450254371310259309716894604717334406861438703191077258977539660633684472863890895273756739999818482670309826330162812035412732374562799976508120861563482034331260606235289333823086574063235890390067343342427560058614799685171858190976450238965719736813058661174978110941601039534851074508122196822674335435914889979291996300979532378877813974784080788229460755912124970951602637392766921445947934942731062932447700690334694244940617004831496571610768357702510033068583632654534091040929228474486342503969321950311045307699023914912249106527527296761783267750837320692995690963880893744811211330826067386521760266016325975843134175483634289799308795574134778080117993350108326635912436098950776392417646935688697572651604965546744471696375166918763880828857550679178414642347638695201039739821234056365860710306699364990882462149536469046321756861039597912423765126432978400174336687738128077329741441980569079798492451795080224602337207775364912591813113441716236077191147208526627570071554824813476860926134483962625769450955309772236553784663869199611404855817595776301122762669375672789924021503714042684672829357725892010871695955986833357988505562133924880185926419347771044836851792249745969536295612258999815172121394320285231728041226926276203754429623558792192616180518101228806761051998404636669557138170608049224891761755383178226354904580477854319903043411250941)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3080783218087444481,3080783214866219012,3008725622975840262,367281180327943,3008725635861004298,3008725635860742156,22433961288886496772110,309520136421721925729861647,309521907597407572891484176,268409573888082164520534033,268414002115584923433713682,309517775202462693835423763,2900529283440001046,3441027206738296856,3441027204590288923,3440890865148444702,3080589700819730464,3188689286016155683,3188794839132422182,1274164079133235078681942219461672387428396,3441027209422651439,3188794843964325938,4305718350762688563,35272498801250775023668,287750321146750349220462645,287752387290181798282608694,229721881805248148834566199,4305931677227499576,4305958048055640121,4305958048057475131,4305958048057802813,4305687561752756288,4305958044297543746,4305896475404484676,288967806904047753592553543,4305896471648223305,4305958044299378763,20771554662042018423106774143877196,4305896475406647374,4305896471646388304,4305953672291434577,4305953663701499986,22433961288886496772180,309517775202445088764477525,309520136601859309996359766,309520136673969689182355543,309517479982482315373723736,170160331798357776193913308014047150171,30845982844473566052445,223676071791196132978901088,281709233787411594732617827,3405128180814594148,3405110588628549733,2900637035579523175,3441165773926580328,3333052994590621801,2900529283439935596,2900659048629026925,2900637044170571887,2900654636356616305,3981536154948092018,3441156977833558131,4017696894975230068,4017564950893379701,3441156982128525430,3405128185109561463,3441165778221547640,3188794843964260474,3188920188289826940,3188867411731693694,3188920201175384192,3188867424617250946,3441139385647513731,4305962459794522244,3188924613985255557,29517979400753062625415,3981597727599247496,3405097392878207113,32173914217391661760651,32173914217391661695117,2792359320372527248,4017564951967121553,4017551756753846418,32173914217384145502356,32173914217384145502358,230923574609438721526710427,230923574609438719379226784,3765451322224033954,3621327334833537187,4197796886451732645,3909588523349065894,3693384928871465128,228496573277049315358851245,228505427822304281140052146,34535385730980857168052,214004665090040764055339191,2594383459725000889,285334240503034159461449914,285334240394947768404558011,285334240503047360043434172,309521907561374371651928253,309521022117658833593450686,309521907705524752689807551,2535586532924921348221964861635,309520136673969680592421060,309520136673916904034287813,309519841453954130643534022,287759176700890805498822855,34831632582670418067656,3675247370293919946,3675253993134014667,286549955228785299640729806,3675377153470546127,255111390196606807196778705,227304030166014491901706450,285332469507516692287602899,228505427822304283288060120,3441165780369031385,3404862069740028124,3404862071350640863,3404862067592544482,3404994014356586725,3404994012745973992,3404994008987877611,3404994014357373164,3404848875601019119,3404835679313477874,3404862069740552436,3404994012746760439,3404994011135361272,228505427714204695943627005,3404862071351165184,3404848873453011203,3404994014357569798,3404994012746498313,223676071791196135663321356,223676071791196135663255823,27303361114261061026067,538793986900245,538793986375959,4269685155697148185,393669996265754,11419272037286014587444943573666412837986779422,265991427100947728428843295,295010370147080373776564512,3440890867295928610,230923574609438721527234855,3440890867296452906,3441027209422913835,3440868874915889454,230923574501343532229312819,3440890868370456885,3440877673156395320,3441027206737772858,551988664090940,552017923555645,551988125057343,4522135245129924928,552017921392961,552017923621186,3332804477581902147,3981454775249944901,3693261768534933831,265991427100947726281359688,3981393199377563978,3981454772028719437,3981522959197946190,4269828108046451023,4233759698275680593,3008628865952596308,3333000191993921878,3333035376366010711,3044800599483171161,499217473945946,499205662720348,4197601170697634143,4197796886451798368,4414048862662967649,4522135253719859554,4269898481625088355,3981632903652065637,4017696907860132198,3981632896133644648,3981641709677199721,3981632896135479659,4017666091199185261,4017666099254411631,3711282790689915248,2756535038958846322,3765464516363567476,3765460118317056374,4269872090124403063,4305962468384457080,4197726517707620730,4197726517707555196,3044800612368335230,3044800624179495296,309512757039468324679860609,309513052259431098070614402,229723652944902799149252995,4269658764196856198,3404994014357111177,3404994011135885708,4269828109657063821,4269929247278514575,516831403262352,516831403196817,4269929250499740051,4269929250501968277,4269929247280349591,2612397857966014873,2612402256549462427,3693270590666719644,4269863279802073502,4269863273359622560,4269863276580848034,4269863279804301732,4269863276582683046,499223112532391,3333031001673384360,2089865254935324938251895030186,2089872509375686286570629317038,2535556311845718568704637092275,4017487970315485621,229717453757770602529046969,2535530924109403529844924301756,4017487970315485630,25476301080086993326602535302840767,3109936302112919674937719308736,166170619688904249106811667102612242882,25476598186909184560250471853769156,2089872509376262844092841148871,7552904358665103296103050998165969076850208068770685436362,208704130068006052082776665404684091852,25476598186909184488190675033965005,170160169955080789598167083479466656210,155538499821398044755369279889471947222,170160169955077165182503909000483586519,309521906696472112266887642,3404987431515079131,25152079633250167951996918132883933,2357292942646758850787544351198,273242325795557675288379873,2535603467923370332534668411364,1393941478285796272237005704458967974822377,20771604156672964626491078476644846,70000534785042973271925926659825887915955297041809916224698573931311103805804041575266644646079939071]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 106408684623733246398297151153747667516516492420479526627964358104428934068378458175941786167627429932471416161324974798886129375741323978229071130023942038421393265426652300653638738562181259545776781791644756217329673491493446355175837998461246535662965582749225941877528353290263416298946672080485451437220349331088087367881837588627735129354382696746687590862976172632700957084562724488348838575379130401584466344486988432332948636030461300360085595819199482957719836013869669522394959845897782287532531842743714506228323707903872225834915041105033686649774629319365219805827374115437341458473887996519736685272874794601534064872481888614472795229323264765257731122155869432154178648702719910142195598550872153442513243397065655579200744630646491414989247864566449022287901588504015963476505275165476168874516448671685067742640495515990626405473488699620602870591137042891821645063106607031183750794156149939179344971232281074529815379482352452471816219164693645670355969375939723847165263993739344363331336829722947885108273289446409317502247476491262589466913963824767490486143601295673589301051879919580183576968872161145724090979959289681980566183187722109324954101101529697595626445635568154749844019878665719880684730133004294894762871960691459756188971814708239991102521798061229141115152401692088180123377040525894629750251683261079552501397293530516503146068803042785728033924778127522000339208141731739449895866113175780131912099249201535630393659296718276484210727927646210083044092576941001273692416128352638204338124054942115133533398900104076025077308793204455723451260673898893814349304718285958435252550728487051660864698203573065519147623626766809374869554744911759487904764952517211850884525251668713784654818935893385580872226164891220189920938580711215956845036305594233850902526463954902819664878468253274928945158599446834818513555169235478374440526588113272331550943892316611223916608168725326461705988654282179072927691034943418933042332293280204792373401176052454677060765257780189487119670182428933742598486723940935638392366690013934464990728133309326848071597886926106764145032656585959022540872998192225433283154521765786899708142493535597175315942054930285878325743903616310346361861566099958991754975136462742229178559646026475788158039439763596801456902107059239879985702899725556413640366890573200277384843568206881250507580403121718245935439481400277339278775295045169480998578769956161980430726784451605437011641072908214202122120596574257490335804172842178933623968254154098594643129999823120000802372928790293767399028686350217955807031554648544474354067034305378609210956283853530412685701741007542388352890767836559974285164071921425837495354093131755635648579317313795209238428244723536431505130076641904883915993401385356564271636132472042164261321651617191650903741613807783537271648691775731356210286279946511433597369135660890510439874745971334381412261385082947459551523931717254484298884427140909748064773566475166777940208440811579798473005882265223760421414392458422766461379499908737312078657608174552111443911753243986690905983939891531406977972058954861418519669502521735339055682447921341080060874344473832792558787942504739799607325713034539059994479661652471477584592476983763555827335309462156192924615803063191074953103258644800807958303950631485694274610729964126357139603713004524175158897904831624985406827097096354934583216704508331660987047977863821961185523327348705032322891287118334396491991331047854381646698527296216717856514322720793124961782214768086969053878540148605217671502482025138644022883755255418532004811542458159442806479277094507086993498076138723611539229458204459579784407549621272993508571595268359545776529808578794186015571534342103469504121013758)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421292960910202531047296355160118361911698240062338441676179554987,20771346656682018535112231422542511,255110504176184198312182452,229717453757770608435217080,282921554708838234358563514,4521897732362551995,20771544735551080333506119237386942,170160413343996033418212144458203415235,766327431683888422522289257595641508998846289183949510,282921259560937452515377864,2089795127497077598159337931468,1393954771863897686063511962193208269750992,11151559630451422817206444821951277052963242709,25476598182064921902456563477430999,14005907968678642374657981965327813658442384088,18287651050789317766623762421277597601055032025,32173914217384145502939,3008767404686164701,166171187616172941526735298587947614945,748378000351235261968809825959279941502200441306268391,20771346656679214593984233771516651,170160169984799816120806516865010516720,2535530923517522382047029379828,20284499476161637090688082078548727,17120235596805622510076317786653433,2089872509376262899080233698043,29517817290944800506621,20771247579154222137088989876896511,227305210901609636278190850,2416686261895964007394438431492,8544836396316061045306615719471829275992050588053645952916074043271572416964072134401956217537327,2535530924109259414656848380722,2535528505667324375039793316661,2535523666421118062492677784377,287758586026685711063925562,170160332352993601781318695924269073213,2535588959040701918089651307329,176512763069633664702694214,285337635226361268057817931,2535585328722621186348775064398,2535603467923658741049421611857,170158790473896528240644258372297704277,11419168586794010377648567678120408601375195991,29517817290953390506841,6277754320356331913951789974622164716744140783951210496858,34387469458657462338396,2535588959633159713592530453341,176521913789640917988918111,2535603463051484207896172675943,227300783106628371508708202,1862048015208382713494249030510,2476107378171798227236154655602,930964861493596565605001497168629137781083881967731571,20771524949057024117163172409033588,158859540529910643021247144022458844021,11419277493765071600002292843221486669621248888,2030448968458081464560428925819,158852969029199059879975741917513630589,11419282936956148545323266902971534709932049281,2535530924109259414656848380804,287757700583047144188101509,309520136673901510871499654,766339123697226627867739125675267390525291000254415752,113276769737390194680819037449463203127264531694474,227305210649509225100362636,29517817290953391621006,137392573159365415312520490496597586887562333537171,227305210325113699602154390,139582818183462019182924580260398727068437694071704,150546087824524928441186374416051691823435850728345,1125539689638177906597024994908893337644234161650123676,9318339215896288147240607925109669314330744824779533599646,24989562852800868305889691612627874,2416744296533897946716294497187,2416732204175910064960669369252,285330698169505725337715623,14006153007880095072935403632080742335810257838,25962752079892577376419072032883631,25237776137969133470641,4089589551531869107,2416744297419719925040632447924,2052664329748755115206653801986368585319357,9318339215896288147240607925109669314773376590764000592832,3451259913572801636724865192503585109717252824310906361541825400652742,20771386270760470663303517678945223,766328893498090111769734427924437320722955049063138256,170160169994703336436494827289920947154,11419348271171733279496980118618595822767457237,4129919095638980551557562418135,1897353819681947168770432148126868421447178235662632227204518415228949304414553061,1446060260668045837043655656425,51427804813941701619787643635422563208255811392768783526118385,127329259585740307346661173808342933407540703533245442894293016789493613023634476739052543]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 789205192054807161666821868194435714874895578329804796145150352509650451981394387397751707791328496054952127747838075909364343566557494442008924662813168523802475470216222176523233132911416302201887085613287472549284852007371981054287902362293850535765972173301937228172192622100406228338928734381783096049514881705219572157849232216101161583999486920388571623061937429073575138352549224299231891716145291935509022027552549819987154517154589383495375626475967544491687738783064308161379881884443245543761501571032068571647223275878262154420799254015436116218177112431465519775697308384870429151581365009318884523363171453726461893878508525049998501495892457907752492339190507596893439585492232367346444253133589193746412036783342343905231094561233119623589688515725990945999315521247236665655476427614890684939685220844021295541413376283601000005295200903504785194649846945768574473358556403150288417930522425124127767955772217011850295379309846410176087120782776662828583528812749322657352705947317417099101303633915645173016854934571516856449420673627211937630021023210281831515242376418533366357598821351878353404585365177648113388214767052576830559928455508686245317361679329453324361777533495811312608507255343273627484378478389634472190032992586286871653107104236580917891770493919680039570899071546235148382788474901351544424884386671350940851681494707850299979484329359573163691136882401193178130986899387032715386157935038706572389509800160611570474435018250696543762823936026496213930545193178668766830020901476347213870529760118376786048894126311030254861495595934299186015322058007502920707425147272355125347565714813888297120830045234084340465027065398845370542955021847855034904747813369161630611160464186725514112929492352420732323224835074871636614113571652928269004932909638285939209129999523333266972760054268758503686894901892789369535933377353389677204235016531321437206084309010926553314157840269924651677340795713131904024744746214388237401030623109125511076242606571187137929276876534575884593245770617323658269593082977575659734078413247754781325515865595246079002530140212298400203412990354064747881891867209426977555360639764454206725662835094187341092641487407408389519378350064425622773219390624699644499745237926361891451514005873951273485450261471302011578875652071923186867533201084139366324889456078493818612847709161986840956025973739657373807866652539825932095136563555830138419733057001718382104449806702512406874282432284349758466051246148037588763351798843016041026745196151694320607657782579771616859024687734680802868126230497843570816048499261255798387255053584684362911963005605155764661889387567403153845424305781555764012958878876540607763033738230661505726104919003782355781982119048758074562388481961592635686848489785386602776933237251363461442954134146566328615029622478201470878054985569163641783246226425509848689695163708188691739928648777676544602400833470843112595088656157943923073097489435701456270845473222254289800544260382921301726562139688898713751276176838145596957043081282138196186421581663039094272837065)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [5575828793952338749215623386406777285230937181,115168232551,3119722547176363657377157432425,1393952112677739308835643333017677983270014,170160169955019124936381508497529521283,421298183630554715550420827860492816500303654220339892877924484464,1393941477879504277593903723296877739394422,34978954355660457264504,37783183744840985625978,2347403937116246814981006706044,170159277529030419351172668227700802942,766327431684128012547488067037086034432778493677815173,2535556302105585362056511210892,6277754320356376727809622881002812153127232079327374722545,93547256348822196704213352174421784903363961964019,3451274720301504247763326200598860682402676002976834393245208332912127]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 36475132411019417456062768776193154616154991710926076119355787549545520992702298024123442675372552858073017748203570074429547634981930603375185136186168010881854652347423681742750998293680224566378380595357325050122870133028820875570831810169659254058004701723942154537327897036826419844517912006814734462857732219399244723788451091324895125364594682540689198871218342038684240471109486399486275066633647961953131197144713401709178163510640921603183535373834568302241839809535752184300841754862469246041389817733426613468205366970238388594930256396216967061266177503815910304021185957858032650057660156323534796096292962757792936607550541119492079307047462617232265844476954337329553253126308985574858702978482020091889448969140635086857691467524098170210537008466877611987088458659112702368842652399025142666173926770738685029367385301226705464087587129310676102732022091374702650456369096902312155266352255416628839305629342699310250715356097478181924460850825336577621911900717517615076868243018315349502164048241670914263891775633639247815380044655141254209909206311203009739984030599896030559200164317742756182328632202312723926610379981563970507298804064180479360197333201687722034820459410980716488607998106707227056408360626308905299962013129499391214173502508437541690753870316238839550874876777960619811418175030886653858389446740230641588747155287048883704266061416518404078187063181192180079956167378104321830142840823165414546502938267553876374352099198594324011502547392262192757206745023401628127783828816305037116350072897485645034342590824393184278818950701836180887030168982478552239350982808770602083809274652655011269878069360599549719482470780184847951195844033340868587025984897271930438881752866914269989172903840861879064992484127691810567861592989324950816568827595994544495743171846155751954100699093712305339046672970468295190656678496277442189045512869474688674948354066802144303747542852258962795166222009863706466626263072667368548450354102515695057738706190678615745963208535572397886639715789698042859294392005509039009366948583623634555015496449757591678245123322623412362426100973869610818747096040955672620911933991561930269905165606854840039865389605159318818132562083726247584043779720541282295382978096443222206052270157614311283957723403293706054286746130471520642288328580561605055662827318276663760107450849436716603450560758363571548449655186363212147298054687358624568669124808893182905773558078478039503695056933114711600507064697965205795916586506333596590282303346113440975583407853956910469469137930317287463192281119748605935238179676462146773680557336695619276185665123261403302099854283013651158832948451701767549321706199854349641209829703487432177843132239337340999019343789763491214332322691021230174203176801764243000991011936205748113007966503253900402807312809777)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771544752477517619692218925729365,11419272048585021102841047979650068300522211130,25475320552990240451914939197474687,206049730578229280672846980363557881825,113277796235963652950721712050043951699117758564322,2367208559893173670125339953124,2535588959632727137108580517861,170158871811462924510902463025728079847,51427363392343359138222846756646873020158942163653547204724712,9244779436511348947555292360749444049354013621153892321268,3723878398533872699535383087094,2535603463052889469532605990903,27747218057275863910394,347239630885525340169253612943222613344232133338695666822496274431]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1231359822639385736024129391929928542957899229931177778101716524091559090724573497636897405776567589056451075025892182012722925087304357682677922040400193846401216379057122226106910935556979998959872036206444101987946103591614183884315135043594061665670913419132063563401375394466731501984391807911914220468548810856217097412120344359307229644392385328450547346182989031063052347388912054522917405297424049807172490810680024577289228214940598437930404977423806635595027422311398106215502347997863467669703100932368497421918262390788910040172864481981441212625142379926331294508220997454929749685347485853533777725903853119372643480554440646720366784268544978322388531214922214249597337631789995294273157744210556172631338752455859931401672301979450609493256248861094610181500395999338428300228033712287785883244651379564493800112365043450919966874308657443255631209462843707284676987837218267058596872453328551680613222993876345736606851872841545959379140965120109059658429174714787776955853838771451423563526674142180797098770953799103369686863977429428304586119010591398438045438236008795342075740872369429353976683574838556356586776591659328300122622596467827879082262312154666719385002138925101797871682026260941999508135043593029150073398162513082579189687863998745857817604872520148568674358858782012619736077227850436612864738933640088401867468829972903270331838404171704865407977643734079104416574606557560948974701110494096211328932528066870179985526386038317833271982489133134277655144682125565492021431599499333512669634473314644345816989606453135324878039207942829305957468494329366556053942388177982589305115917115196630398167913570016814521673966139229068908063238305751026671752851530657315058694843233556659562653184651560711103266117870672083560834747964939777128740536589584014326950156287040818594725036443457122390663753131683706753192693109965531989346767947854458944742361206884428498752709510080161526777413173989652113863379644931259441919234726431182564868144550480950034435392519273863116524816292739421976357615488079753793425494458824179875784415238208034891114016448843304150211474542314551781752383310701549238251411181067176115339221671649986448261899176054242219329057960130294833798486101999285016644960292948324061315035123243358005379604928879698028005037458439775367966759376972988719013901652181289890866508090794903211907731685249175455628519120484133733360553142267665059534398379989735249600986910607787692197230055044011412643919690180100688190375115696759222025235140126708703832424729043434063261770900114218849844340203985756696977531984157985272974726335326417677945592701396139527837738360471876730302720326384448418551266655552762285014550470886480301563617352326128080242294928205814274683412769862995894592906720057145003629677190510200020363475234908006452725122043960679012724966424)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51428000931464198854163244868870612543083879284150777622972440,62074259737771657159849867504808856114776639574120537744132138,4139814153767620153341456893995,11419168586791414229195118058402899838782359597,1393952112272071371386643143967734192097332,75532365834492899326987658533228715170244973157669536156043323,287752387290181766070126652,34830839625847099541568,1709659701864208183670405047196437051000902,102820923463,2535562358689038393856701909065,208709727993247201168622592194142783565,2535530922338083682830466828366,20771277306640126298655609104320592,170158303695995914638586787173624432722,2535523659337280107811521316948,17120235596806508296008237619071063,309520136223376589713000537,2476109802223597300208262072410,34536232504485276043356,285334240502994577042851934,37044989691937402341471,2535523668782013073550811744353,302259497341677324943640674,3451231935775349117737533792951690783259119656221253713036808360249444,2535530923517522382043271284840,6277754320356376722345164886529357905891391279138166163609,6277754320356376722345164886529357905891391279138166425757,2535588959632709263450243614878,3109852876785516261938761746591,3050406367014830200567182575776,4278475537019274897607071058081,46773449806562797548835063150554871227122862672034,712455751250428917811063412607836472606701178112624804,2476165419748140088784600647845,85080409565421719069226891874026014887,309503310721033180645509289,2535556302105297177861189945515,170161468227393639018188268871512770732,766336931757095439046538495296284692870010929647601842,34125685200088812410623826847500197781764924220808233307943569506025523395,208698693768209177803554084115024890052,3119763660248158960297195817236,766327431684095334806439611406877070346314539486103835,6277754320354413946415553727235704668228540204940116019617,51427363392343358781383705644237146733572740414353011943852490,3451240164705800370714951146428721361929863448818980247155493762943487]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 117580801812536721931039949610527642795845668078366460180124095726819127398373417686119957240798181566121110533089182322142852496599329112405887136618168020300076763997730975709751744996684702520062377227674756736720732051858894653073902834762351257155806710697551687313602935259326600169829891178591240295605153382875919711761980481037002131059767240415698091143294832930143002371638218048365663810890883056772384610238666314339977376153276713267258090296918577093948601879632867562672794495168492278421217791195786632317891464219458702902035777877308063453551274056035487549986315272557143372449177641312734583386313583409167718468177320144683459775228551901556040005750341497808955889945345069204233480111063258778761540443752083011232924582696665408255294283467934345273131402197710978134025840883886040102272519444037354484262862909441325773599352037951271408636593173958104034151306530113753595963852375747012316686118515103672380399560813616968164578966524211312729588467522321780499246875009930070585804216699043944856295068494905615770676059363648316304700132769271355882006145840890559702715462415777995074003053746732792087260151119697757080020092919482339258009740986420129708148352262417014004334328080235044268704870698758884469944756616769129263729236562044417987229585511906254052319157509380954112850145892589530224110711343395390174895655905576365970118812404334302536756435406473342770308572677495809271237543274409206378288367618706127123186245025565595634980563358205086887210217842012716276711644121120064734668605173440113216895345792348028583198511844044716113624380801683107971954400362827383854926488321992020688088408243709552365342280497890240690118780027251448922584119824383043800457756670266131801386456224790214106148356197081391073923150196538717985955575350647555236023585617324515796214314090219399854896849359767959468291377560368433893471373837600330755249507519100197249076690914513162764215688927652120401173130803694643736183645347338031573885310292242076891911746456206734461650475571391539542903558015649365273238495842768938345565960469158213681716370620437197961038241652042338025761234090240587141834089159763622326936878356389360823328007375529062183761828650790677338815505021183885681729606265473264883351632145941106103360745639802912006664069993612214366194750591177504405855906914153876118070860575565460959155310533878572457038621906452026531881209574367180272583960818208004756991436306351042208292710907154309211154858643599666930036878111950725278301320526521985626146615790876636034648261434487208848724307327386095081906855899019961069273948200797464633795397010648230568501344659755519445425236761189931975904455800677502747376933457195289547185568735158327210047611250059113113392761915031268242356926060554963437257186722271167583938788406856843223921461516398072546889742240931698851122378971104735932258185363681393336801888118948122421084125286521273780191604695319597732637652512496710909689)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3765457927076236023,11419168586788898992526820698388779621224041212,6277754320354413913737811299546541076990645144602669402882,6277754320354413913737811299566354163576528960431791950596,3451264851091177706871340080636530673671498968825989933541315158297427,24339961183164980852353369560468309,421292960910076795137184590399110990082871807424296341013349288791,295005647204066382545832795,2416686261895387447684209232733,3188858610537909086,766334740129098435162235714555805070605319730141514597,51427853811892273855292550786829726213712624073201844633914264,9574297667064659878285155727264665,295005647204026774894037914,309521020099808671120640925,14006555869632711227569907245027196160460475294,3451231935776403537528104463014784990816544167525606543737267562761137,628634168260093058770602868036064907960127494763880316031058529202,93546632004177224145041513880043073560875596598196,696965418741909699177306970215297899219895,3138931043004267146539885868558419523968323892216165485508,51427878385700284595151786937630993659172669414611465505852411,125622431453288615953561247110061870077,4268572016704991855407878065150,151279246590081154707856277873557158698637975866367]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 146537040391168531283246390750379506769471414475145199929685915312991583354045237408813439330016360858052142360553569344271889566075135231045632616794085681004253449736047425400731542181213934385552779319223481425981899103095473590233697074978153753224856481870741780340093649703520478997408138812124590219838752311742018012225414858803446406987112068749539764636181893209666809688132047898099158804508411039443717126567267188760571181139398344118610058612111096872869124834129342649466640364206011456156372222282341430317545184995928879374920669455343618414043306110843987883355969320219084847000667331515741870525165072521046183973029646207092888810272162469348398544973124318371559556761048952877539326069628208593337723692144600007769975640677260652991513717344886263813314622103902648699618998611888278753953450813084464749988000035028613453631216526503740804404831997857502044804939800962776521625513538085947473892798790030176787588704841284908323080965091134481337298077509328836710002925494836280189203986013625757636899486703141949423873637770264025022668503610950764578423051353515192668063215609345986747145292033985957335771571348827809467362499731097038537784706472962017910256496592774544831956661147325527410594213164344087701472980067523013797291067192306386822430222356551225019676242116294713083824220273911038200387796074123894573946978875565416299684645561036272924422183010184679917034460644919713395909413649589433293609889996007994231139616458678938618060100076907132094817222720946824298199432053627742511701804188211841712345916151780123099701804382785114662115265018137848009502397264738864699022417679731238142944140130018509486820163139690744407430084294839263380718255811143336683564618408841590767880544863349962998644889453742242215623164056610192516271180463524131672521460973247268529556363222740590388899403538629642094701841960522765622489512695296757211119251833185554872336027790155834676189256432287413096353759568410367854052206172262135296277709188847559751735203123137854585346728590867364482010773487385773841154461789900863297678072616117508120407193327176849997993352877196914451840291211244273311735035641237078993794376815181854351622189853727957873370148675441899580979969891799554589632797626652114250912844691452992963944841002779302843479833181924851048990733815568778698342874414487803298548307186438763104912018435412049878396433960808862328930116758967159102786517293314871508968998300431641629566370964228973819015350896777207154240447519941662076812234490973972545531668950681248752669967693087400938112127486836320160107676366138760120478556845549862953109314709753861704987701586479485623424831240127873383491211297138043321707706155144354775711131347276148055622864155994672267324381779890497532884887961791757765249061362682612793825639877906686326567345529222410941623680370758844621)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1747775317402302949560148850773945526766600,766339125169239206329038380663223656727728777765473289,7871663425318889064947669550712121318892601467974635146259,25962752021863400093087530717989908,6277754320354413913729834552199581207854116396838036098074,766327431683888420528447422390310535128620484246588447,30507051718885703715301507660008483,340174602527143827519759491870159369538129374746744376591371761555330358004779,2416686261010267953937804839980,28272492017871660021557707858089218910865838263610051513000722729393900636,658857118745262441616988129095823808547937,295012731618442220702157922,4327492733038587763841385670750696240275436359372845262880041220885638,285341175325743610146016393,51427804813942432682854872765211393762970931146936145733930126,25151386377154547522457341328346255,620406645473487043906219765635734803646208579947714702914947271836,3451231936781279439202932346438956754491950849300084514101518937312422,3451231935775888636992247910462301966853774947224775910916509106392244,285340734657668019961613493,2476056591186202187673719688374,1328619228268290530752143922775737203051704,131787672507960654454934713,3070322220855733392577748815034,51427363392343359004434725735155483009109762227122692875537596,25962752021863695313032711385402557,110354792961301847114314335123972864186936515185858,281703477394408096768478404,30992789678531565930400293692886214,28272492017871660046065654754762481017273953186615071721015834918060477704,222463898407750463298358538,23193396611294506767430254855551250688471141002593055751635316546493030224712689175828,1676988607523698393455331857067281700605209,238183181626622272690867482,14006065903569206590508691727107916129110773023,2476107382894056614918649957665,14442521701690533917550152856259877,287758586026641718786084134,2971186667866800910915966487847,2535603463051736517226102476073,9367379073203996590707410091422388783603514168596551945547,421296777559765988933929717751966522358075840668052085353730788726,421299388834087909793127489775916059276124237761741357046253407666,2535603463051736517223954468314,28272492017879293443143589695284243514388652841108529311994695353564548582,51427363392343358915226300423567992754937804140536882519264767]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 18001640296850226289711847682580200996515077719275236361357878876823784950090789679057624290466241440496556687144734143310036952707792186575436912578840665806805038914898903539463408906425859620261289373213115340335624039376325438338440322958570357112354171141212006644548050636134193464745337474814498932228142051495966598369874051719292005083299930134839128391364280815860635540663276914474155553447936840367630724918890165780744976284036492767736533219037372316925626929778482554970030521803145817359867780787651371454923259603141565230212971355121261742046548611667097546507599659153520671130990673915922663507342321026914597615626813322016578374365222067928631369613949141104460651030943039371748796427965629672766748994946061864388340575061891848211333531308739883112962185136299392734678324085064465974604895881921378691293198550381023562680678853268324740126179176974886380781849418064679852467856820304908539380418454528709837837953759755182712375608402581138348172071083747578394873072457720283368293092255594605092085919732913337796894092707150644033369177033392690174549701738662120108836446854425493399327831428516865340971209894763793770158510160877672100166083976664358204545734493830280204554349777496182781403453344398790916056659450037546688381359028576887443131094049440836668211162969751616920954686587454807527074361349746890375340474274839812892254652358998082424555152554734023761181219584961425719477141122317308145718042834990295135555603845129252906457736508380818214515519924233190137472169722615911076785682353466715745382813091103114171231249461357855716707940144901495540203153306672306459290557543512900346181235356932459274045896674506456028624999938680450103858474817475858235333520481027710200282339666374593617422223301916531074399509763068808389221926379832259238755028831970900121615614204023780946720785025889563536533289362974608906928564642437882568660352625213089367768452762530145921974552803035757861737885685120783804516096163280711599185662029332395661465298286235792632174375105846339351930724235728266294168363965679914437070028007488762983025809123660991349889901768462718711765161370346864487947461884362838177726120657994810544737906243464778449323425175330524800164790168415666716344023542934268197518278537456955188435753550959295916213843498483311659005112608873146616244645799438686861075165852960192866141448385043291229519000294961336051240353051077486997138279715104594590165088700014991235942574950823594802334292213588659633991731461048278718767353922987258194244532023178573353847482578691109244062784106908351475195575780988660797494390061790076461722821833722765390738001752455601381102952951800698498096612946893290218977832514360071590582594818661069704655712948155654113439404225234053909201102935105278559898477542987838540172920284962554160308954192070366240969479108085357295259743670307694620497821326210946091411040170286217956700)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [51427363392343358915215397430526829655104424621460935167889013,5709682303023148663088691133232748903168724657,19797721645673997000513346973880008,231610242407819301981722930973026317918028746795686614583740378966024607518416,766327431683888417204322658498157063279292410768805615,28272923388549924224950904115304449980667360241201691301526054250348990271,421292960910076795137184590393793429062624827079227546460187283265,28272734668923254636440787472293251698978118505332838103864319932469563207,6277832144954125607986200340349669325024420843458611072896,26043228021892487259820856322215811,93545829062999917663581395125408277956829438726038,2347403937116210759795708219287,766336931757095436388082483915782441696213971804540841,51427559572748427604604518076312262369316674165660209896673212,51428148030074168924482133481467247913373440874022969323507658,28272842508709922650431877210363489584504484450207367182500074216311705599]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1254805285332290735073389862555029887925500182044394976722488935442053172834614649973456287613571525163148955502564580454656624006515853322786565695579922821552594312276128330782779157280862290590567126362083924734503526799341852826037571770566413425847918353280797506999171533349124288865851288872623752870852956676497052701913958407498791427350092051832261935232832120390399501389709989994500594380793134637827999869421164253749203839059001310209418505342504557923001492328850190992928216853390388811418707847924263352370042340089713942006021146674796163464331103940619138282682834954442674518873194979031361792397249586345420738958510027884011799714165575954620068442383063038430810111138785160747098915764643855336925473027663927575788139637074909591565915512275977245317516145203333318842852718416054872075244367707582263840491269386436871581423246056787601859394923930898842945508320798110769129620405320625572615778767471064032872690019652944740277183170284786827221621265183438141232912692368880488841525978127776613535665879672828437013010264076576985999638785741539930908071937588482507053719822280345949428469622453162922256678337817037785428151393223902864509927372622482293986786819411667710809959253432118710733483083699709453209495921764834982697446931627628560957290294041034527706836145424970592375613879257922381250911840830794566450117155352912646963134296224002598348146059441293968412496682838268536283962581299304062164312180726401645190968105337465360935613668277814610203396092834431644647519187819934052583751444686919249106431469136024518740621669375836776732573339391709833057386514369069475711373470588114884940620567513740427615505304864884710343556843866143137006271071669441014057793151216193241067725180460549903226821175606757473450792131565287369864783720112353338394934477154051093479436674437372348565539385056897982977715605986783649099748439542502637872812204848909471802466975294396020588509835539903845034278830857614017300807314836981999117403536898934628603536754799940957855324030213931311081377593442712147953214642049523867904334756100570473105120883329809398237436151274151358251472576765403214754086308638758138329178228412709110843936287263362631986979603275019106343333221428145910390785501825786011447729767613396002827141962642356266105974811496510455569418974592446820571694986108713577202054198905741125996318385132207791122050286177730351002788761779220261262245234854223519701875468880448507582500389695414959988381604629845820350436391658286674470468446106679166781081492238731562534632816417800129222456777292630480295543381401805258200105027016240148425817773428580816608671800348243712515679575488694579677446872606140217856871634418476269292163366940265774083151197492149036544093354118965980780586640577711788228361851291973294738064456050461321255757917857257330642191638)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535603463051736517227176218637,295005646555508441437851738,421299388834087895907969872638677936537800643065522584963255324797,93547256490384315507290683716694770167612298645652,25475964284228668315065507451949295,229718043531108428878303474,2297889961289020529775912374516,166168510199423331008508871530253340923,2089824146733506130371838693630,17119799765744449509766695501648178,1393941477879504271548683879033618407281055,156864157707006070136572188632978706849,1285041814003238052812431192205003391422883,2337458098200531381621383123365,2416686258943908358509164384678,1862038340113431802014010855850,2476107378171798227235617329581,139949308749822101061003533833106374730795984703930,1020149643147435606572920230332,287758586026641718785823165,2416744297418278671991918973375,200703233690689545283457475,21547634661102282232260,31073919300012798323253779356963269,1709659700647402259153704159668426920415690,2416686261895964007394438435275,2476107378171690132048467415501,2476107378171690132049004745166,766327431684117112877922551468538726321190170503631312,1393941477879504271548683879033618407903699,10884048713318455284752687084135457779613061594,51428148051036121979537193442156239024629725512921454191825374,28272492017880097868508788301028433452191590361584217247326791218408378876,766339125169228312639132943701651320114135885196972542,2476175091301586310104949084671]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2492169138656756594369714337770643009983765475066798445338974843812850889593729602457426883476647492369730002104077116187445767119011417441040666328582366205149664270865910046418205919626627931971671444749297196382992144714960305094961199074753545902826189717146743364249150569709978708699512205730454673211584509461311341591586434844869775297003605477274523835065875342021527379426824208262454255355540269729963170909472263927546141165236931107001247820311097104198154019861873149982327328808062850245561016645125084211572572330237576947615655897473228328853840973222858242473594300068204223602156137316565784970373484398061664351624408333702716061989475913570446973547892270231728859499161314769832561977017564488423044010528472147479392233259166384346561879270319600799113223489750283559604398401734966234480603856495194729221048757777787790848613536592870988918320458613537889525885415067834409356006196660767141078572054238593290149827721628879330890122991510411076961179823102226916653131039104819987762290049767576320803988616850642595443529144795999468198743567227151644079413480805220440775418474804631744035899519145217830157225748792993230878491709917820633969839828544713137951595242623322923420455909443663676508340961837759486928673319027809562796772679669081360119021621690295838139930542301081549100380117020659657649052835705729505158492288736600929559468082542094329452508595891570394294369677522829403095784108108228353225011399096127803655040142583907518626205707026377056637724016697908439239574385906098206134680797680673036225924666276902625133283863074850038792911330057337036374983384172733769888001767403426837733800332211706553049057126528440440943528648599777002262346301119598776765086037560796145624435387181125622993209247936838979026628281631525419661716519637599086531430065797685314208288943690570436135712196184889636281134887719848188508331226077165573999421498036407457024524740667724275354481942597528443899214980367712706155866195434510854865000434920865528441666984993027719236061451291459333282169312690722887351393500280011638080559460484214665397814982437273820103243019557795532303883453386512185578807371570234911634171172443424703325131953707214291194405469193434406092104410513888862484567520872971920732627831093931053367944533509513896011906460000920284134932604450424564603407622188226141321255735136750533349828681243942415086841027271924291037200999188946355626971488382577709231108694832200934890049913957641998105322760959003290461447819431216804197532000320755888316409477028275069624982004172965461543177541938575839563447510817090895580485912655220804019774067095071365731630138328131874587528969157410302455456804900057247228746295854069904562531081542524509308494426762459328127487689790460603605940742868751012015660890851035126972987989026285033503479108293741452531742429243907326883183954742943180280985156663443679916511433857557722043768758453835506680151640)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [766339125169239206329038380663223656943901559879258693,85080896363007256885965077524765397610,93545829062974660790198351849542942495856261845668,281707019889892360548242085,11419168586788898992526820698388779621222863537,3783299521305050661869971296961,766327431684095325500058788867344613022357759410000580,3109852876785516261933929288390,176518223179791887572030154,162184964318824298441115677722242339531,85080896363065286210822361660052198093,93545829062974660790198351849542942495856260993886,93547300950312590357826654946406645434337261671368,766339124098792543109663032907936842810841750796129226,14018914331916715197240854788128775293264261577023917703105355339918062057339968687869953786139647]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 4231642432451790432227481344690077282242450995235933541516291847157246898529868517176983203080289255390725938784958841425210568462385160178614900722287695685136689028078143679130273499759492723619899042845787173077167028159411755980338039887003125822123026240638041807605351993835230709943560400892404967620511082374091981802189287398385044980409677076263944160069529065027114089343648418713392025773587692895748174532381928466635495448659959377369847011976550918222461957014898464734895307291105704214123560024524142159469200797544901080509563020258889094611643296607445215355972530112274380760181497343718023675791817517537998424547676315684590732394740434421973858508711507170439600114294984587489762018607943192739233456002696890298049859416546621607200159221881636891874171731951696395049126869392452003856521782183778786454120362809701245675710183034228494802707708173349205262490607677764774242955941129188532863046931814427802970000613846760272608807254939746343470878744069051078755387987541302838777468409593596516415598479818014637207598087346722919238639023604761411345110040038082985981396263424784767833149903206403667897865895894416821279085427186086379407674707406825281047579432880800170417137971155963697028278485347483932687616613635212837559498317427769489521633591735589853692834829328302723878277126043737590050992431362372896511835971867673128939382881335384484578298988528530152421862802566673527703423725474215503209778547177496099677209442603679266335904826507792929663891131778866455948109648223902259151377982085063047280500818527195368968844211511112622126138673560050049217298249074710972847251832909296023544948893326147293751968442976272759940016900582718436354974368552921035252380798143505654297131100919698064538409959602569780128450174089837987365120016196175641901078915657145077952503078725296721148883748360470491484363186411623237531280051296791740249767901435660407384412774597270390292424869405147155775244161108631527140238649416699257051089022923234441820092577793014334700459684839748984048045622268809207333258369901587557484872235585654201101888763756577281446217440542565013832286905962220052920582931802294589067330832221474062368539532866644115302680450747664043075286518655716741989689588329937574477103446287857322608044193323962775674450816281256290632616909120303756025173214368906253158478003587144330242812459555541666681764933715845921553489967633731736448343658275994885383075422452625223271531772163345789005850321931585202433405813949436919357092873474978249847453994594319007666637633384990814464425175939147589617933792794221137221074546795834078705109797445912420337690173223213686369925541257958945415179150327908473795604752353978812370710428316972722171971211203055780813730225693747446399311007443786908322890804605573680747359623583829194227726915706691538401018643412)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [85080896363033853696772495933120107564,309516889542451198296052781,309520136673969663410492521,230923427035475130828379297,35274102256442298291410,170158871811462923773032700077346018552,25152396545896978382392518183146745,170158871811462923329860462553564370170,170158871811462924510902463025728083195,302253001853784446200665340,766327431684057213874720007245304262486494655207036157,18824314562887478049896836332246270,421294768887210651310704638492193369771828805419325763096340321543,286549955481165002611774734,295012731618481815470363919,222463898407737269159351569,231608254610404637691225555106293671467323784140709946230927465310551144420634,170158871811462923330238784714278851869,1393941477879504275175756936162440037160222,1125519958652450105017214459154074408559970611859445023,138854074715022566128322778888707221565469264336164,1393941477879504267921316214471156740805925,11419168586788898962801751022390798987107423526,11419168586788898962806587906350970005780845863,1393941477879504270339758257597164852761897,1393941477879504270339758059427786132182314,1393941477879504270339758059418989233034539,11419168586788898962786033806054116097877005613,9024100072050037486431152024237043809105296077480001033518,9024100072050037486431152024237043809105296077480002082095,7356744923587950408537270052910640669500181100305610593584,7356744923587950408537270052910640669500181100305609807153,9024100072050037486431152024237038972221263862061162059058,957903258870243511134270035150627846749064718361580853,957903258870243511134270035150627846749064716214097207,957903258870243511134270035150627846749051522074563897,6964426065126282860797532240364886461956183101196955440442,6964426065126282860797532240315365225933409461856083793211,957903258870243511134270035150627846749064718362105149,1393941477879504267921316124379372177773886,11419168586788898962801751907834514525165901119,11419168586788898962801751907924606309729195328,11419168586788898962806587906459056396837737793,16949960292361153091835065875171571805557773637,138854074715022566128322778888707005383891057530184,939944326750721376075383155926210160895430828342826314,16949960292361153091835067498701231870205121869,16949960292361153091835065875171560809635108176,7552904352818784182407137904478411342756751970204485342545,421292960910076795137184481498119021219804909724858529950073279828,1143478890771972240076588145925586634508448295689344342,138854074715022566128312865694034524225683481089369,64283799524679965435592213528198703682095826311752763530859866,625353605174516587498910574103316829732024066395932052728388703581,620406645473487021251204765525111943606171140649511910531469858145,138854074715022566128322778888264373606910668723555,766327431684122548089168827430289230321036368016233828,766327431684122548089168827430289230429135953212659045,766327431684128017864399970918360029154312713672480102,63078595991485722728935741958942831726576953687549032214222183,7847143496665034843211941507246931681291892373914134238569,34677824907832057513708415497085305527817074928077128079068526305669436778,3451284593328848174984232471148612144031661066983859490725932104668523,939944326750721386046621612872333007341202678463845741,138854074715022566128322778888707005372895135716719,9318339222838733488900801027288587278676950469646463948148,766327431684128017864399970918360029154312713672217973,766327431684122548089168827430289230429135955360666998,4233132919703560524558224062357387374765530708333545361374910884795767,766327431684122548089168827430289230429135955360142712,51427363392343358781394603320203978281600562429723673365599609,421292960910076795136426256160704122458014479912703033965463131515,511803344690287422469021428189313225198670722024155481022332851589,7847143496665034843211940127953943320568230084231839536519,620417091502552969372445688333716261157137521783333902661371483550,5068996586310026459690324840984171564650337237092095404441687494710688,75733233090025273914333467484830869030510490947363723998287265,421292961032871025293326702443503013794518847093167776807278040482,7847143496665034843211940127953943320568338153030173087140,421292960910076795136203199706062514965581505588839326236474791334,156175039332933569039293675872749169861894391247970462133836215159903553450748300990764461,421292960910076797329570861750374650417660175265620090657858049454,51427363392343359049019880586141823556922756721723300568880560,7847143496665034843215929840439764471882309754990718604721,51427363392343358781394601326118595688982933028925715929650610,309516149943092677814506931,459633710781876,255111390304658012807845301,255111390304693197179934134,255110504536683301578692023,255111389980398839637169592,295005646843743227984106937,295005056547932869278455226,137392573077691663210109186907128093038276197897660,137392573077691663210109186905947357300170881258941,1143478890771972240076588145925584568437083243200599486,921985394631199241016496276701792475095851140780283327,921985394631199241016496276701792475041801344423450049,921985394631199241016496276701792475095851137021662659,302259497341730125124556228,229723652692652837746595269,137392573077691663210109180862351421010340818474439,137392573077691663210109186907128093036076368418248,921985394631199241016496276701792475095851140779759050,1143478890771972240076588145925586634508463689658160587,939944326750721376075383155926210160949482822916986317,939944326750721376075383155926210160949482825064469967,939944326750721376075383155926210160895419836179240401,939944326750721376075383155926210160949482825064994258,939944326750721376075383155926210160949482819427096019,25090562651481804789204,227305210325148883974772181,1143478890771972240076588145919539939212902702905808343,255111390304704192296211928,302253001853784446737995225,227305210325148892564968922,186196123170780045966202331,137392573077691663210109168772798076958869718586845,21547598636703309780446,309516150195402008818046431,222464194384397138925082080,309516149943097076934759905,34681896691124915361250,8729860928203786825626348664768294941122865620929857344995,8729860928203786825626348989316562787565210415938284967396,8729860928203786825626348989316562787565210415938283918821,20284499473737586210349436907476454,7700023924741909757829460780606339165012880199960204072424,7700023924741909512809538813347513638498163309530129454569,9367379073203996590707410091422409336670667282173650261483,7700023924741909512809538813347513638498163309530666423788,374782205314667648484759021,766336931757095431737001661122242310527307930417124847,372364058473490014717531632,1693689378791750898708942575092,7700023924741909757829460780596405420224887120548345075190,273247490847768357578888695,2535523661403315444070749197821,7700023924741909512809538813347513638498163309526370932222,63078595991485722728968425682247385613407062937444817648932351]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 4411363900089814684912833049882654881611108962715078194068876133972986392406008019499203685309357964848509186128222216307486777019077453377826739849607992696986396950034985574847624649849727979666860227494727777554220544564168989135109159970308627106527823499428573995939178413208588470984399644872395860930647218364429488716045400933514124250618992234394004012911316163235910357230552856714885133562202591497651027719866331503273402453467834789654660200911923832070985690427628568717544420806762836728830229768731365003255535214054686935129904078600805017601198299296421708286341286989228000326122082637850092250772594418016709211403742243535792769294481161200586795912847514898187117922760463950843200454187585089591047698646602916617236749082183235209866489060925831824803560949199667701979059426006936033981049707387722403485160439426223447416863721758916726346563353944441362463851896269040199137888944669067066255390953814862960975199956401582541884127748331905749127432263783986080595430314847437570363952722065560271846227274516868083616864291491672265092097789187205710069811916867939705322901384775698223577803851661072383571568688579764543669475262973330968857154836211406019323632211999132886392156842949032714943816686488007842266401211669193744796715762133070907428563456808312726428923318180817106743385148995393616155695904899596402886613912605963024638124069440363467249333289302613837975207329117478821087089280921268333912928575655614196439671089449493283401731085378453917124288114240704272492301329045144007608396826637869903633207687966240239993727793987182335772384227913761090012281960288569684555904920345467457221583517230668702987615540767366261361482008813545784176926947355065205479306939263518769020419263490241436873309151789417659767588536369734263508992580828031797166841011189963442917671576930166147232131246701370763606863202342085291631294069639679641155592198907715819715935369084999979766158583360683990610917399085449007059236051750256969454385451486361589335579991570948943035363583938007078135108955839293545670727602133553624508053767956481704424052916382682705724194427224605388744813993177538255536976501308086070695331452842473811631181698812619769510746060841050636036254416661988772299023453378337581178919984629330075292632199392841516805456780199527006527249641590654164300838013141812069272117187637793948425560737278300851431505193114019165611925639918763938743159798635277289042464511542595294299280397553003254830107560310601168796671444723336476771654437587620016457297067141110716921201959144496650724069101035389625751634288528837396518819289416087936893006239195162790961058716558443391947886261156703734817862886016116035815495764178182651316812090631530157908407549364004708792764319344907982174632773480479184533477314540363004813053151431202720613686834079179767976025247725419107478189520416572363967230219916761989162916709709147680275206886089922153891704965716260530325501173484551839323157242810015583346523566144501429067114170798651604065103151674366503519793081623863884269762359610118674641540158880753293112494755577936246696471573861676126344037788116867306247542217430564914669156541646044258655479227736216257497695439017519081649944661947235179458234544446796055453452138950945879705607562635458880358832350600414421355586301292804897126853613338219609284455164544704204345644688293598745951234944632736858428128395528316)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [7700023924741909512813528525664964064136550306089778206208,7700023924741909512809538813347513638498163309525833963009,295005647204026774894040578,9220259506761814964634963412519929731523396870847969646083,3109936301521596900923434522116,3109858921857336197246878569989,63078595991485722728968425682247385613406620053439865552819718,7577424284395954243145735779385678573910327187701193430535,2535552683002224381966991676936,51427363392343358781394590026544697703295693206223977263617546,6277754320354413913744457439475937174008308299308559521291,3070237592653150582284733634062,166170619570022110782232962044387087887,190097696554569056433659781031631083024,20284568800800737334238428569458193,421292960910076797329570861759679976584633849255001567671280915991,506866831018323804342511804816368827002104837636191136480276239897,76737569367687140963208357914558704576513429702464436399199771,1393952112677739366869100441109506499958300,421292960910136673956641167121959714648499172330911561397931759138,4165733056651466358718728863220228352477688341374682233380843143222819,11419168586791414457006312121914187080523601445,766327431683888417204484917774986276642683988779161131,20771386279226051804830932150015534,7700023924741909512809538813347513638498163302929301165615,1248239328135851361252941249278713766247783859409999409,884016476149298,892812569171507,58145434444992562615860,58735730255351268267573,59326026065709973919286,59916321876068679570999,58736342854866250913336,59326638665224956565049,107115238970,3951620676003615913322891597372,108191340093,3991254102435333423181805803071,4209126711137056274081923880513,103893358146,3832797777406804747994717902404,105505805893,864225266849351,57998473091917868848713,106041497162,58293620997097221674571,109265081932,4090301396164705704361229637198,111946946127,4169529558678970041954773587537,34831632472702073853522,295005056223462562494043731,255110504176289755992643157,302259496584879069740291670,37044124912837280224856,31141166809250223707738,766327431683888421193061430189915563322410100567332444,766327431683888421193061261810725636004956235065382495,7871663425318889064949663392705798692701849094373558965859,2089819307341725637199416219236,285340733216375388828489317,51427363392343358781394590026544697706922470665116245178406504,76738893557576912149754568503606510950234553434182015820224107,75733233090025271148828708058367637338402675419563700788385390,1125519958652450105017620137036154579632548041158776432,63078595991485722728935741958942831745922275810796299122366068,10201056647435040129654350873974268651802386603288162817655,63078595991485722728935741959429639294224413667785405780448890,510157840500786122072624635917421022713054368458167518311648581245,75532365879393519253672649389802788999526500930200216678323839,5163251083336040031136755036060260005217235083739589938185248597268098,3451231935775349105763815450882108753043507076074508858435604006852228,511803345131667114077680418462918826187613129348449007600622392967,28272734668923254636440787472293246252466243477734631300165933507393902216,421298183630554715550420827857833062345383879161618922453020432010,227305210325113699602683532,6277754320354413913741133720360232255062629833872208058001,626988663702771861497457750061512635252672310306299284943446955681,2816347696735697392912818496571124313282241690550024663863704340803632373361563309,51427363392343358781394590026625857082495716519141170283468462,17120235558119995561702483995645615,138854074715022566128322778886493396084049988474545,222463898119506893007115954,222463898119520087146649267,1197918894003954265049026947736579106297529,618761141700824507972336940466310586513500854836228873935498729154,10526861068559426469802504784263791355255215812,51427363392343358781274804651618969253532586053155908362884808,51427363392343358781274804651618969253532586053151510316373707,3070196483124697587720091850444,343792443449181810658303039132217323420489215348909869262205821165139339433679,294999447296371447202469586,2786710343902712755491782525805857147040845673954171857284989434719272145148860118,2089865250212598112417687754455,255113603553575312533640920,9342859144550142368973676538770095508975892701462683965146,3451231935775349123723843518177277744572822633238744003964307757815535,1393941477879940069964579997030148931016435,2535530924108971219465069287169,766327431683888421193142639068582680496488912806237969,3451231935775349120730689146227164012992823800331402237211639754970959,1393954771863937306192054685680561054308180,42076496961971053717735184265177450556263203474955517115212682593610520416,28272492017884115213637401285594162145996521126967542005156342078113601386,23071090453525330947535334573230040142510451244971421980532478689589511313567713220511,28272492017871660021545733409576182713629282272720291654549619378862053308,1393941477879940028859035806539731721738179,766327431684127992607039562445704644404833868609902580,12683466096629562963514394986371706181905424286517393316892037734446827938086794562165778160801791]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1318585963197843156694818529420869156316208201424763887093350773543429118432491486385794286634903703227338738339627238388925267049722047814515614496870735343246373512400262403265120867097392113227154277715462334561347250811611783744049757454236783962278283577174431460558970740203221811829506908943538703166724580730669040864849437162281329126125763753899675176291570015901796160948323677761717369424198508266490373128189929785287496390606834207828142411712034985559144838927480747334904895473751644414825534977651618900149356664843693202358685475121480292189076194645081015622965946474906884279615065739759740398170920934787889348436169929355010456241152148274246332992028964357458991917825185826861584970000613824611576947392319951260786741611026605838334455492883936387795171703846788894056740086430417696808322567066202953865822053080347652501100753489015964259074137275592336806803433189732863704029739894017884436827131127012220209373186835756481446303196271177028010451485185552337055169255137180211092933448279539518270918577890323838575604254003304438230337978503966312143219455829581057200138094386726593526565898392667878501612940092861916335225092971773838146858574710639755892385665692760835981996624100344327990188507169309498833537565301232323230347636351095971187983076056956882909806324538470281752512021337779145361876778429765111000476962812466639544525005763123710689298938004597359188868257307508676272589852419580533929288650794433684953702362508449393705685155573211527925875428655959687233306735845808397895003216617271463807198849649657454570029763515665037060759814387287528590461843578830153674771706255580399532848171083032361388071965345546721855915747344899911111360749156400771525076103163885321019679823010703878942418754648198468740277702966518819200243699677273183322011756004227717931514321996819548419462294901127733272881945572753955742619943264713339557691142359491920588930272810908400137397212865822704366922134673590741946521467031916100472486744744875078748382620660905800443260700209193740133346010019439253365636402422868112656861848255769954740871404304432653104436551269622245581067329630687898301002240334113298812680486571903054209362527604255244793708194366096233728698063197025034771969720676215789369816081615474315996885683486766854810880122727028939311722610511844926561468913997493527357502682523780388185772406810955068510205945357240568148424549983713987493536493751208682594082351510863536520057889066325772533167384245554519762606906324197050736544212596601154655254029192426482684960768151538103563703045902281036666444737938268884273058246574785586076440988773269387209454662563430612240015549161180382752597765119233434102756241931541409291884116500507844966700206542714411640130004067228925724502273774995331559717592263743184558671972812682977656139403880405693426588863200833582826043346772486103543056985136953828660762869274570613218388890776126309810538246129092951879212504986220744926631455087567074414241718069865735631328081219729073786403079130425115354370430132337229832902864108492831844514819278489526693521587902389012455695129515309504882197304419229589474739783134053932031523640400160043426450938612911604801711638519554545960125738575774266009238979589937489511448)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1897334822321450775325004794171834559655808230181883317835428219413413719348041784,1143478890771972240076588155832731660052861937374976057,421292960910076796964195332632273995128378429667293461174985611416,618761140916165830555932052814174980072420678988577557202599303435,34157469497271952342087266733906189,2535556302400733339804705216788,93545829062974660790168631614684779258200786229531,1393954772188138908510074445884860192020775,255111390304649192018499960,51427363392357244162030066289844813707280863913151625298368916,1393941477879504267918216909238799949257137,34239787342707692296626,421292960910208503107514426671864662015546281227027039943897569727,626988663702771845420092278434935304928990926396785549181763705288,64484666780212339220067642513045902890613990502965963629451725,626988663702771845419824653144377087096132914940033667800104884704,421292960910076797329570861750374731577032121291275395130658314724,1043079801403082314845382196256858062667332693607843970369639146945693979515664026061931207151,421292960910262387942979459398274841006754928404655410384802339324,7079788370289318397,864231978818046,1176424793126398909025068541244759565033640268934240767]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 66943000780778641930584592988705047434055982077892538428748721362481804774855230947734121541441445588093084598896027756445753423220675092208379807963671322469967158002881700594786450090737349753689362419847445513820933745540288531978453737090494990305452603616256219874157774451659408809258208676241934755809132651045115781703878312365795089107596212277195369536999061616555544604895790220320749383897499860136383842796666079291985742770180137438301673054627482767666084520150766206533261917413225963324573883433411976479897374469680374258628195266024700846829422276614219713999007938293474963545025849578362156768250580913041289423737212630959520036193563078319613805670364851931340345439015184278218645060205260266089775088623454912544118789046916493068212258741113962725550387493460138644749799663590048581917964189070372884011469935175569802386318438831913353372660923582596585537480659684981290183004775509235238035970550741860286439441643082804079367166401308604482076735396980254172636562599947160466724389637469097249956064935510399816087047633297841972936114034699237860812757939972638463670794009030211398065803551612799974712677374893243593292745146125482071095254695341882440947629499381630197433737164273364772156788668577690697144007507476442960603758345726775125395624788241272794888951954776793055443711852184003241737610206790414221580611034545508850393431686275735759079456903138404889122873118088581781928076967365456163112840528948615616748172406917477482124907931979927451762636076708176760413799591445036474359713889582046387902812714376679917412208550623832249602778730556055320415871654734888784902337471230796023072144773604624478242884178227476339367836286399680914791347076725155177184430530301840914382300549216683728230284314814717582077683689894414977896600190342700320050970422674745828907513445914731017617432015680342630068631796986800901581868430553106022353048145079136559107330830396319291150384443099611366606787603642662991622619791743842315565686589056054962279467659039407006721268359468479162911663361288890298920822489106365040712101730563821906880737819601836025261302875611190450239233335365143828806920974713796837241454685537712048622348416129356856341365864722803858626558977954927463614109517874127835823091599683625366951781374381569508127735138202131538119920769877848244501492626606999112530607061728559962061835933027160341439493895220930388115075578374640683167058295456942325996111975546277834735543215156049956362383129416179026012740301672246064512291304981732814137611704989226871519582528387146887877568674018050079903698720472413899013740526081704308161085216592221933609548712140089213524159964653763136238354708298460412304648363580729992560122708576556120514391741607440094511829650112500093517612428080591126576139364062625919259615254780795778641737340830250367714222203874637740049822120791502314180)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [76536702112154766286632358205604622409530955732240073206159894,9367379073203996590707410091422397247412471135882708507159,295012730393388355805141553,626988663702771845420092278420313066778877589801232559468499098279,626988663702771845420092278420313066778877589801232559468499065616,176517928103948701914323783,1236266706722836604547503688585078010860364140977806152,3451256619751373582775737937709077576122714846665306917620151467105100,93545829063000582277608998144287578986955278834600,93545829062974660790168611060879594230089898187723,35341174500897223801867868741499127310618427811563873716088147287405943760,766327431683888421193061261810725636004954039800224759,4233132919703560638306896763566618822185234844304238469877280749280255]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 253018038559087466573222305041862206776372283030110881667993186801900016142431660078214684863451350988799353551015841022490446249605509785706908860492187937391277997308753061456818952737758211715177079334401431487966018200306410554893472079752014312787450789078171894829562197816184585906442588842931994398035669212198838400155432110498886582089540380012194141244959089855992269956023862078909742922450523977799418379929150749527294910737375244891736263390962912498748971635451673297671849458187788050590878897670160050160132718695751326451556572887061098778499912965286237729937927721152564980304119390902116713424737067672548785611347778572413211688402373407909387069531238825588642688331454041734372746957249257200999216463586491305041338669786685629951621115213685887270312086571750680779744066065451449742441426597240546227871691785806383570191994292722276344707831200404376689253202775731928918326937818823976936350182475054856319000723705605419173155735944694330979176488212990826240916730243117982086170828692926337416026294183644477933844313605563936366599490402217859677715306952759168638224849539844440012083152575786392881803373504587189480526873332290400877120502301669546700769236835815349902715411698133519298900300072206305155350773324970206529784775446797877992493879343432972501396448874900674652655287017826928615010003448046228539267246416310521561823620000166742111516498837025895101716642848762536299226741330008627887186183745056071086953700058284778342986703396228802396958922780257532767299414171932086636317067237185643213940055903650718238764311481605734034694123910582955367775290902560372733903114197187308368100158041055177490604981578856316110902582281262155882146784061416504683898672450143435937706005287862935201851227888431984221726735779457938318822178814110673350949159960388722265268121335955797233083069930405860610746529329672779695288108094401383029993269575454674650458757440447217883011338486654501294647128862987201286914729191298099656670859089306500515716204293700999372493947177353949784813215142631844541957165046701834423638916245361342097888656943170154298949707983040124380592030903243776919023570334881357481306831912633139099405584199459457129169069777972261016108380551690391728730421836937165192435576107719307309502120488246231878838747804752956286427150634443477355402559512222099284245481154622016296919564766173104154499597914942724844733171650450024125773746306352315557720904607825376057082737907616763640928302008416717700839769552727340228415723840722292047942453857059092986600267731052707809373642138659854389114485456114053158890111807599133406198532489991086512230565020983893605932772245546299262883209129151007091658428666753251346495568742119209351692499678859535101147362634882201275671046170744066528)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [17120176129741751473016672405642307,255110504176192996553219140,11419168586788899022237379279892528591734758500,42186924903519701217924951674736709425214069408587066548393167684264942698,9318339221011856442237171973885789162977300785055405857899,5136291133053107023539949216839747247574814220945335854741162867186833,766327431683888421193061301435687668685876630836960402,4233132919703560524557858017925694705189691389987507005203424502963351,51427363392357609537444843533769707332875441243722874864164024,9220259507857941192633140601133064767103183644693173525706,5149771106386682277578729452482506480185317362913283057171992932867357,93545829063000582277608998144287578986957158112662,766327431683888421193061261810725636004954040068660668,766327431683888421193061261810725636004962837772295649,766327431683888421193061301435687668685887625952681463,107187835481284416176223858739170141540622713458215575882214074159531322401793956299704698375605345791]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1043688882759302208032469863220188501483192792937687429811710633361111384936879061041010421044507453713580159577722929533250676026684961755785070649860106244587317113232897462012207719448844117799361812740291962743434269503775444527201829499678506668118559873664623661244422533815177797115882855539918301181241104311981850664901689043534386620746690036099591272622122764933703610901022526628124371087605421229970926144829741007947758722755218202399152266723929176378305873474471493577414818176361671027541482333586141394412284833356072599839175710160093947556126209782805636643905149717595779448002630249782300095714910870919868018150121212544971202091220268614269224173215145109093148896480607291940602982525092335816016370930259187663891703323706221959807537655408583277462996598092040729046714225365200360711192864915311657141841411965707235103892506527554048437594774607904251478126861773425428029615019789741225788444196784638865873007234913000270763067913407041685144372380375723187417810928445461957379214900612747280308426313163033499532242451349868273674125940002038087996279914206548330215422899741062594506912664883890586325566671541444785372464939127052130832895118835266144828889704891152875422490570841710091476661589739049247914162130325022227052382730148513230632374221665631363401110128817119699093012152152411916529749548377728412837994190697268540637007494581892925102156711939938560040590568070509167453598357147296465822408898994879757824883570495834465637737488065398469200330983709551478105159634708485230264856071926392807057463956163925488696172544777674021228203317923524591244374622860416283341491924464419946133987452654259260030715893256121809802921006025179780498202250951453621025630023766334880031830601893244979561261738097585583386734505544693582379370798939583168093878924441785995956462064170214072762856406398054150094470121703600182346702045600018794411539479672239193695548042369436421356363303550804273526425165775513990985985593669287976974619109217915516141102554748178953955606213358002643616254811603043173698838694665924249231592188532618566831989582490082549563357640840274751293381796364795450223144932769537990074995611326079183450354454897387456314151693222387651157318314672915436427489179146794884362858528101762862686592841113406275422362384388663272412067901426609634644952531090158904876410446272035653389919683612331886051910667740943567711520567202903937732058288644547583365069373029769353100814378964000767792636744891986045292361929007198593060101632385868608194472457366325758465528351411958417392348141270232754260061385509085198378712771078578441028361699284000570448677072438452283927216622906882522243084708301465224989039803859332392393130374307167644971348563180352007296651297452103705883173550235646958459192424806223994085763303360070893449074425)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [939944326750721376075383155926210160949482824259460620,939944326750721376075383155926210160949482819963969157,516739858362251040595441652578820154442100999754244274825695157894,15254204378746530808671068377505423,1393941477879504275175461337877505931632461,75532365876399632837035931097583885136560177059037418765049691,511803344690287422468976799476326810277310573517695639550461665124,1125519958652450105017214241245192913599262524556894078,9318339221011856442237171973885789162386842838504454938497,75532365834492897364385954156843019411134226170592765939179413,421292960910076795136203199706062596124938944947363096326916988823,1125519958652450105017214241245192913599264723580149659,76539644617335692743946245668597130370864797842843643428134852,2371706073180979670097114681175240398971227419404085207862859176554711221567152074,76737569367687140071047880879578622986812479460379035860426700,17120176136998110566083400622890958,1393941478285796194858669158904857115975635,289511588241744451239873375332874181297167472366773243899206420432168753455066,222466555603768534426607579,76539644617335692743962595837802849907168928261435574295912447]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3933512648918896405363476347190607632669877135561642522358060804731437535275513777932007765546945356057864608957695570386290688067009328982182452878716921847760665237208961599577804639524891050210792883874813306663855494288197530517546292998731449041527306864649798718313570553941335620718698903095207096521267309537488915886717049512702232115145108188421940786434093286388392859341761906307579979669693084677398288299778437195678566335555347002262226338103020761572178072362795736741687409662839455942660902482928522864895670983452759386821591957744969661302566527989004208229710742040876600075500915202385146259040243029985787597917153417951397426339452495161288091945452805522554540979564296453471268426497408710703180363681430032077843068957056512481996222404025197095090567083843304479811166220225438726533681143064471663499134283963411131920746368823764342880634757873160015050710638847518493799679192389377522150540466948971508125322655955397306694387671361497080944918141676821911945093837257442455391616576706880271370010125892171152605231205462190611364083325919523524902804620508086745505734484322311760313532443134485924490680017298054455896896121184364730819251772901990763869942060567244411715147123388674948243508864264712289141321116016092220828093330737914129617233872256228573927589503515512538919661712268207935734118312829460969292264281009296489439632950923229758491004243099081131009477129072313663828241490038431536852021539130702707939105954132322985360718358860897075680262991908968716028130932859338786953180277527160054029940822265741444880853656813643692162802155286268623310781389396593493541153971472704236169932077804411306668406219981813614088521360920862455387344564369919500289862510588630924739833426680504425215603576510051190971625508803738041759788041423239114494791999877870433638722529194881764288230428930782615207561944931633018532810642981360262398240073547149170119883325423043416356424767062072755309160692218934855407006531234951858128414392913809153555168731332367850540614348254590502639390195053071730791275899438553798113799884231484410027296242639921759249944359212667462788804188831528428144223728021452759236384369175037960801663936775496584294433035659713083463470624926232259474636046990829826507177655803705588196389179800960617823763939482558915202913061973219284131702171646590499922863866163214165870126894543037636392536282748724645955301534126191133556288292922236746500906401844421470838307093605087749197716915892965099387762954082089988906609279367708058087258078609014071981182042524258785736557932094900462387388741726548315185594741326186175453550680842113698006039404429309863315314309663513317098518992839081570923595360889957616986279415842426787223966911178462715095967795316354339991712703387850318181151259643527753463030889677609605772790094219897622806076360754640672876)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [20771346656681280665349283040485534,11419168586787276280886057515238800275245293746,2535586537648440805375996289203,75532365834492897364413187380426398094924608169189951975383348,1393941477879504267918216909238796727280121,26289829050992999751293598274598616563009522211448201882206145819076534692095818883583]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 207822038311051272399819851644686691780931986598914460268738248351602172401479220394102966453867156990151279151612217049694897793832211036772190014074191023651131861483040538558877430133728711428142588312183622813525697209630709432684820164596699064821640565692690577466731447405774948621030731029364191326728339350622993636113909648888851321777396035574702954836863856514704075192719215577796763174080873550761326263262730868237190324973818025174310565056682493040527218146906940313414280475637673885120933287815394107123260477339201475554867066415896429427412698831984069564110814885471621342404671282354510001903478782134284467243731981859860311928946356525740367625759549191451551277841655339021842410882171150934462197329491464750391076697848233102795246057100456349687350824844332727400804199014442581258130334321294594731084544729765158139118906904219733391502062483246163924295082262363490731968632774937237119239259687619525933517426217577195390441748068247803179871502205007758816264839635957708099117068228718434267496172984284427258115892117469919495316565753450936332829710825643044303428883449470705723642207393171408067246696524943736480813355746740933262534296207218003584526897671666768657279158483103102176200760954768427901030867193803624022567770998584063332670475408152242010955821816840239629478926736983193082702765405499188592318593326852181447144837828178874956837005791329793339960005399134110455726533786548678815485395967183608248965641677004484020151809294049566616650351921439990192072353673377953408108347622585757862571857235318385572930917795852239826530714137634908161124675199436555555137714456607211041153005109034059657707078690645452991680457584164606314197330727152452105592109772607529397664885237079795516565686747814076834992523604522264881438679481181301187358665976623137727121856065042909490330982388258214687036671781643924244896512877151289347043207371946765215091482896176784007748826593178758313912206807225343675856995387772439845181929805790274852164236973893410721346229959781903993299287431225105443190284946338008446328402293585999811542119123500777248684180747928458206935332417046439490074996220748809555261094833505371750105808153984497911408284235669348246236211229438401929934734524712125666993715613607226240182942717550983747185749991466545261445189287047362561063315295527185890882937454677085766790441827910455996666965457148075631773661897248860116840383378237972501247032490305090288697400024355990180177223593090473622006252992916117388365944964629574438536158818226806234015049761454323448028909985962721496936755426841103566371972542938034867704229940193956849424747655949428357390930359381439780832749529930282151114459799608934162441617446570719296692989080992459763754822038153227004816742145949549)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [16771554330773395528292313261430040994323915333,2535567194835038740928753787478,10421736005319728125253964107211259036737659344672814949021,2535603463053195714307266994858,170158871811462923329860462553564078854,252692799498510344126161672,51427363392357244162035510807715548722695539947033393636500247,280501930254419549094142842,6277754320354413946413559154956439319187652725859674940370,4697618288233852357452212917578429526504728231573866651508117955521712958186351517819341173287893361801225197,12683466096629563274780719296676996256716601209962467845730912215273121621460263724734810292151295]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1422595211932862091526119970064238208047704258568881648746579970175619331140583517809371803115433435784324652379839408220314323101674770826217804302105053245256023813112146001079527568002063857983823103488969013709361016729204291073900110862026912820854139615856059855311481381334322996983142512831776390825528066031430621332087126337213826938649732404532213232896505985702169397321179324654563191965008698584130333105354289994429108751270784501892450781768280667868273460087994951170000000591104278665232443129561618937642075999740807871923993685176402338808186660807187582370396187163766316562771810048169283147622426829514521205109416552978845098134884338844605869128931075219454915444900271386227144914814612202538966027580377746325261564654684035905412717168344053100910166041635286567460199288232063034721023258830994653749029682522040204874197449685790316261591596895236730320323756795628408337745643769230836840437412937020389757968802214660057823067994338802928230168785516343191388262673121955926038262838220680617466178770270682589502551145298575958381657609261120741223154664115801771295078398973888867453640235570803967024346804238304461761513876894767319099015696604095174372681263055630312767361805915717246754283277293459645310820548027936514983097754933406714123633413497742252942007020927383935729532488956364026854097949307538949443690922318323184372866146649892310181184375824254620396472924062328414889813332950068385686920089612837006107730196742078214981677278006270286559705879747606569060769133140088871305423703314224960117047586442528814746888898296082710909251287065295579537303006111202381868550786936722259989897325339278716697475109891979610422050688530068263227851326991388313663123563126939713451965713374597136838159666739947772313135159158405089728814389887614361888975737417800758644359439468523789594616464054963755561804060370105256149134259329178309355756818970621563144871807052397212168511850456308017466597952634194593524093171076940137632436643041078572160477273455712306691027445880586993241275477441846192206849939436131862668047626627165060499707359815070184471473608830370680309721651312312127800541618480941471047182132047216318190345029216925914629288456611971240865068771663917753136354388313473761014034089837672607182269680925242923756719967393854911183555357393803341738598573759812677321179817332184366972429834776083104998569022301568818309471953343020209765823526812140574036658839601442993081058835111657489625745252332741378699227521461900275211731629856927282800855032408986430241328317253465051342579327777999508099346105963368092240531489265588847770966450658519051254575793872121028195450064908453431407215623117519614776341884695841872932261553904623094301527440355564401368300996405872047071843819616029164060120106954097775166426552911239158018230140)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [618761140916165837864778496535407964783656028369375042073914008610,23193396611294506767445065804231800461947598032138019961663618551359791939836104598563,692808845995620087106023420449330293483491443747517441874431730847,46383186682368364000685283239001179011929438808770942251310958959996069032,2178967920002462595029283005692,1393953440688513247985214454595707767645438,1128513114005703794193695427407557893904458058433422711,11419168586788898962805377652275690284955592147,766327431683888417203754681687685883659625877097342422,156863183240085810753434567222894454234,618761140916165826171427168046049583379499986575450903967710995940,15542966859930330991048687823130814875265987601402347776206286572539358945362155300337,5122811162531845049310874870779427235874239058638415815892427033306623]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 9079093162226736694416212053274674166768289918270410118841904731354096273493989818211203777869612443418973467187591706028983988866925526867953090586731213575319925169463986193269269632611196738382819572844502056993548108169843515248287659008018288318384367373619052097417911105713609503234218860263488685102552841285629603398948900732330123103901031102825194547244889136902015656811349326701904270889781919251861295497901796629048406306781804106941613235567283764546090482648019414449726302374063552751166254428892696811681185551409167129596273411853743366016563851581668597106859641378027217903588103020329724980533787416126122402421554033477192717667881338696106321483946214653188252446463653234513406131961887276445059475196585964714138917927641129213012322053837548262273341187866241201561016951846878164212153648135068688937041714973894727728386345335296214446886624238725791272342330319296644514465184317247576891365429690565418957885127030315916502023695000761263500842174038226804483575691867479926608654453655989481993489256035168639546560578224688234331590872749098536339655213132819644183592172058848533702899413918353123492797611107992620560562170818518229390434672803000729713151567205420573029566057184942438986650368880512279580412717340028032430760812742676792037287066142479720918649146763637761277029833013104282448466758707969998725919065286767168006588982794478291137137945035996882856132267477713842299891216849292840635301092104917382765492346167097742214984212651144753851450459242810756349624709075432896994165344649693457033300409323188349458951179309675929509711840393530361953867503121319117332038905326086190103445460831062090808417759438100999009862884696903296210482186208160219235542125836499353796061686324966932662519595986586942087037719228130466011450497256610077416386213209582244078436831813940750462989311545904929279444283206454894086051711389175797772400452371606062491010115818884922552909720272063636292348497969548333699680905216746024359994753726168577500210358455555875339000826613965229817650372688529713827821770671534405944653330373172525101821321515113756063837543105076771095551783911983431639448269523497878739372558091155650943237284962567244031017179677620657443860771543399007893982082968506133641937787656887679620630972790002132746363804836705444500166178505073372969026363984959507409068092664736389636779710192721956778921628263502705911698026234462816958035165708366066242475595049446651238886216282981658741622252661947496960013452723240328132917560113447145491047184521918733014205823052358130549482491874488464569693898523030126495263109527542667289973384646207374764207566943338946380081119934591828121744215705630553242237619870377507574049050205647394604736610332313433289318782635409233869886997017411873581531715725371421031124502184098558764665361553)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2535523668782013073553496172083,1393941477879504267920578254616423795910411,61873392512175952476239011236902511388266898802397988836173600,6277808204826555472479777350198347690980875252155056613172,76737569367687141766035188384731127123206571149227418598467392,421296576692510454003186551812975245923862187830257032556015478595,766327431683888421193061420282768471580524014387292078,76536702112154766286632358206902835287959419514669168798197688,6277754320354413946413559154916814357155061875262260766686,23071090430002301745120542762476305635452603917774017465359970852730336167269009942511,76536702112154766286632358206902785759477072640780771578898431]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1399583407097217189413659795667057173899660417174623007891407694198930456679646187172184669883172382857729576678378039822197853517018836431779582016056505297262722322117412020909571883475948453226638593403600487590864399372201254461428830865160095002851299171205471971019059321765952456224305697274770594541654599002359344920888829519407850121293664127759301401872109650854388958980172672881384727529046015998753559664385906394288557479226103782950724889362378122387851255646678056866054138823460218482212383673488212091569139173825553981980211305277464128574029263306835591177207334169882223386347282699539891585978890644156388204455607261317454006040834906022802353846567762189987808801479772815044111020144305668118012923690997176792889914878617174315674312524757271978121030891480131178122219030563964239642617566151696146806596355546359425264232548987414434705694860772907387778845828394149062693618560553520532607250644816115793646963277510599245045201028311477677704098548891699722973380310962633301349042442455138117957383366114706810848226019355520420359867831451323528181472928629354744191498503352678015094827532051541769112313464819463398251565476519749808619706641397511481665464371811532209361205706627490379931182414627391949600580356814142135735341383053713805143747840336521924583430989286745043603534894181865609227411361416133824193397389741063666212523745250345518434332952863800036141947982672629718264511246441049791037883286870659005961454037770226280794807183596536999272089519534609646159003064352494991650697775472635406951486804625801296193159149065011757759924360408408554702050214535022290713466543223334677626173751383971721774166473358654269383078195209259965788090216380810656586214888589290319592769379533327455171672249900676472860902999280227399608148859895196050888681340822636806054328985862683569555650064920779404889842263440505276734750242796741429012164370355104443579281398200597623442268372201277890393181508917012741059211968766360485596035547774090590099558430528042254138669154684637155398313938214608626803524218119521742743164020668778912610790104686336131573360957476920208072190027774616781363462392134738771064800579162900161735260464248543153528585691280282453542063414257777111765608043303557244045407967424863512328611985598078159157241100748710264733104134626302465004394147993117908189998024345262223984508739391640125442476595444503319062251148694445044393046581012123278871483672364361293881084016394868481223934509227954564762528164441570488356377623495105945806541392843804282401851890813305889004558538031571124362151345510842315606419022568047393002174492362220985671961040653433927529296345983718864706135163458541098750212031333510807137179607306253371318034311444494804895235727372081943574476555981791710476707910547937172)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [170158871811462924067730174917431683318,1393941477879504267920578254616423796009404,766327431683888421193061420282768471580524012239579618,6277754320357224183329815950011143414414440067375310531051,766339489384960749517453361223807354698244237898508787,231608254677911476016787069815173636234308690628400729055604739737053058525687,140248970018962988013593555917694003709,6277796227089886563712758522838103953949212531408474958335]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 972557571934755307886753494309295557273868308067123573875772143674106329934695667706860655629463187801973794865050311654491965931027304033796555322037956377615190328628956774949702087111993948160741914993471484134284729539030029564082296268024363142691514581938238415691266304512596537656784548844414386266237423970663192328305327298268215243594092348224433610312019767651323371977039555605988558948399959208669872059703585901191849955879525670194309440188813474583396685283825882539975438219040639963907843808695851941558033734239826672630964692954260678932643976631843738489974637333573757812859026828436583037414387376326198858646464765341656371353919329229379547477233694882814857879163075536730369182758143068216037052869241511106269196796308780405425099937149319767281546528375503937159918055016675930627226100295613417491697910412169722468003719418882716981445453469432615719219242995159412958235899577441766303920015559408931677847395025454049568793657430046566157040607181207034597099184253531069215709847122486196183871170261974464862459748552632312962743775657700159368172039987636533395717381329198150721822171944898216543252655328621320064158746237022499713972370920780841123688009391045462293767765154133074713832699236614262139435961861829728897126314861733273369282503558542999216236967403176793199539935308639667574470321317028289432382852825578240748167838647332249368632098383722290766003056215760659601844435688471287036525531518433025238098473322265545388423915270889255530072548832140386133213825532938876464724203804789786947613597101529271784385159880841419887591339555900127903700283529622315602043302832836661199632868411957914165245560433042603433286405626322944879832651748088022795466245430821968993396632828438630306031267326318660628509884986905298444613931178237202871499163360502013480017288446413648143833121644547652283579942034413906002308189245907873832065366593919451136024852233524951628293595186731514445990610300516579679571893334433029460483283054033382674221948201390795431545699710497176814183686135993762565658290504388884954244727722250303590693407535765183151116408039722720463672981540705534722868744684521306465817724343559930159205831290771195125779285829916976020308422411182001715696529901629472578322662164601105781233131604316440299974377753999525161967392575416833101769988619454384179547283036821746384589135176231232531251362470685153532122263131851785093665824244286726582935198683602838939200110766100560825038689885418328951981227319442263140611053830704828320370174328337319796444761188539639640341965452400177343756008320639215422539122993599381933901169322268167018337020521513337502778732452867214036989462787633370486038354517534458908891081077018730273603644411389713290264216913459083137531230236584057364744537798057004)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [170158871811462923330148712721731447528,10323811948667258549142842071379077618052250442333895256816,6277754320356108906498475440394964443688510486678531959575,6277832151531552390393001843654155110118532527277159902101,11419168586788899022237379870350475142686075876,11419168586788899022237379870350475142685780988,51427363392343359049019880586141823556922756721729897638652927]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 35238084305849821779683942744149078769324447306970628726991630305251300522575341231270070392622204439110398915209394580532785958894619118529885341360080939945979236573778770933804124410661510703233666929836426342772444944411717232484535030586710964127681944271202960612627995416144760723465046763928344096656535430670250703562344566974970638934783307938762298950036126513663160514543835176308761560290542883907697923058903719625661554449084805221966140279735481904053590734206863420664554580668716874408326834718294361892271785021773824180903593046564498587891231554062814977222780701360151655912592437387243698531761389498464614095488579568705202287870203447556992543114908654168733249823060601068763176197946414200291029751034510094314520620250521543963401409307885039706824955789384588472137459610638623677616958478899483823511795693474575375376427301780028509554146834496109821398351729054436481667172780069185517447414697373312709710206859734897647499671254852861534910502416240292809054405423315251090230782316231371777453863072946165091968076849411506287280675152089332337099548258226399810905994929780051994743573126861393825246722946629260219285156433511471289186466934188647879135197964085839120562895817568358713705055636120530738415391343039190508197271523384202542707275192376712534199572886183781945826030504143408436005388057761332989951826710118228935803447821572994996351937666575702424866126972787557286799092004661374380368387464395725744357646557383684709145223197598174871397780940480510216529088042339308939170315937531114714999174808802967405250296552489147524749148963400083575601269915037350132837839228594485881502097656427179493589631052237292291158344870928935770921984685546148863727867409583364467180664466459338060080418035406916555878938483682753235470609837765849585059129473572223432887577433264014535668480720981795982497948836026259609677006008544045438946109272420334423232616529908424871995726384708489239769244545053163233888378860910419944133577076635428664641860291166081347762976788756292033013384186698044829786491270714351826713954720254583739650120501567670741812603798950361390611750932872371011817733809272857891296811630078167095523640567202407715667694951516582984213115837791183075286151019961380790757597446471479082722696554297960807765360839609209448169502133805354664035649872351381348454103273222005235939490316059631769788710274882045657105768536847637193147290493612636594616667686746984860984749251322158641949322607251747404809210372410170336135851559894265341732667231405474715032216163902042533202853514034188976131533298492642510166438773041446876674973963728035456426224930596353490207998602326356840020757958245744567060042331916239694098526133526463976677452977746784772863863474685925124814510558091774236718475615276)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [170158871811462924215754557846375263285,170158871811462923329860462553564474674,170158871811462923329932539939617664449,170158871811462923329860462553564179958,11419168586788898962806586725669257503806713343]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 3357947132801827505424355576440334851511511817056620497726657278311345933888398401040875783628796737438966357072516478370701217442886526088573042087418773224385691522527170988337929487736070616410171277014692725502036615418026100772647087279446365720358044749079567054977978947246419724186809095145413164378348140698261704620262376987299418307363355055689582546127972636272737090556120274953256070453946058523271097559648087734661553179184518370072308843184712622681096604369695526291274566933602935889321704613328071582002617017891371718278986830241000310195159867501282976319170814517254547717801231305495237565223523827253903063959770768186324565988063705372339400213355751392122095320725746674941118723855498155690607436510379519896816745372509863960268433415446269428859569369880993105112104347022240622793800181744049013583970315055845771977846893071497923016527989796747035660283915914424747584052440683674614973066727582600683778780786189089099813879800207176335139580304389126529377200781241855728543603740813869123162804528885823611592483236847051617277326084586745159598486089422157779695966570225413995290624537265581917970986180987689938165076204920338178207386492874697811246663946485140323194823391179851948787095834878709832158825761539396670664432853738447182703199455627037070872451081616542213602184257313546777470510635440655896860926135032286295276839166530411731387592754157696438403492418553738321170439618724885107602654091857328900885395492133457755416941882829486841663007043133029358475270134037920269636115018509029772300329574694983284627243268408217112148113780862701214717002860766439896975017559351436080743934759308105183470081513256891616695700779827776241980436223648949560625234539491765198215766667071814829255643896395305673399953956959405087217908311506544327229900791547662298584206242868113184415034426127342036576153055133322509729726922630496601113122757331515719645214813467168171827370498245502648166932975861292677579474714772468671516539011719173966054415120271065016493143391998764801838529787516888006839324020181300403894190729809758462052893433175856247444580111606780953652699599919196010721889754838458429089305346261491330134650983154369522042746305712532850667947301843384515760012181733515467954236492979422955014450873682129789391444770024260015014453513468926831430521110212336462292049620323811829296962514203362095536284419959802617916952033784417852793139421395169277131876714321889255714334540940072327004041356876523121510138560568585206976989945218733241033957251214894694235137873658948749266836284823091905548606071325602140379511217467327996688816114869718351825712235188170497026751719837154261054756523310681222072743382773022911738552186261587613441507139522786150202355462412739755823805288871677041975442987772694916244391417722)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [20771346656672720133039607245336156]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 93 s47 28160 (Replay.Compact.unpack 93 28160 75641263292382680507965923631228448045612981123952668352079249448465878085023660327450942559942968403281206769333392203807003331305426084186054931454089734001759710885893605770436058961633294535727726884457558609633180861526076801278974320501903369351726061366989621791606150058815039206121213322896776802776519253039830345576057161859596688291484516736906397494545803448697664033380533442976802439438281204595090561233053230105680986264959513574033907088162465841601933216180989831387793307397)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 115792089237740735599359856167563979105353233674489648115242234664418357018624 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28252
  rw [show get s48 28252 = 115792089237740735599359856167563979105353233674489648115242234664418357018624 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed112446.last (assign z) (Cert112446.linkRoots (h.model cut))
  have bit0 : assign z 105 = true := by
    have eq : assign z 105 = true ↔ Seen z 40 1 := cell (x:=40) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 109 = false := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 73 = false := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 48 = false := by
    have eq : assign z 48 = true ↔ Seen z 47 0 := cell (x:=47) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792089237740735599359856167563979105353233674489648115242234664418357018624 : Nat).testBit i → i=84 ∨ i=87 ∨ i=96 ∨ i=121 ∨ i=146 ∨ i=211 ∨ i=218 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237740735599359856167563979105353233674489648115242234664418357018624 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237740735599359856167563979105353233674489648115242234664418357018624 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237740735599359856167563979105353233674489648115242234664418357018624 : Nat).testBit i.val → i.val=84 ∨ i.val=87 ∨ i.val=96 ∨ i.val=121 ∨ i.val=146 ∨ i.val=211 ∨ i.val=218 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
