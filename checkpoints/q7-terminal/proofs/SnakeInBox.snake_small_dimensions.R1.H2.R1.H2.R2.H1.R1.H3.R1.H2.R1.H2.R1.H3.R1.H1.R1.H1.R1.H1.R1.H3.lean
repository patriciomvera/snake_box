import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53960544266,107756703354892,107760998453261,178129742630926,178134037598223,354081671974928,389266044063761,354081671909394,389266043998227,459634788175892,389270339096597,459639083274262,459643378241559,50583172648984,59379265671193,59379802542106,182525104853019,182526178594844,54981756096541,72574479077406,125351037210655,195719781388320,125353184759841,195721928937506,195728371388451,354083819720740,477229122031653,406860377788454,477229121966119,477231269580840,477237712031785,94567933251626,94568470122539,217713772433452,376077810765869,393669996810286,499223113076783,393671070552112,499224186818609,90170423676978,107763146657843,125355332702260,230908448968757,125355332636726,125357480251447,230910596517944,230912744001593,389272487301178,406864673345595,512417789612092,406866820894781,512419937161278,512422084644927,178140481753152,195732667797569,195734815412290,230919187501123,230921334984772,442057099481157,459649822462022,512426380595271,459649822396488,477242008440905,512426380529738,477244156055627,512428528144460,512430675628109,24430153806,28725579855,55572861008,63089053777,178141555494995,204530908565588,239715280654421,204529834561622,239718501879895,204529832726616,239714204815449,459650896138330,486040249208923,521224621297756,486039175204957,521223547293790,486039173369951,521223545458784,178142090596449,244117085327458,525622130741347,455251237245028,525626425970789,490437756817510,525622128906343,208932176760936,204533593116777,204533591281770,208931639627883,208931637792876,270504288948333,239722258862190,244120307208303,244120305373296,525630184984689,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31945494648,33020809337,33020285050,33019236475,26577834108,26576785533,22281818238,3664450022650534889795930886271,66311000192,66309427329,302267762492004626020765826,274910391472259,266113224183940,266113223659653,274909317206150,274909316681863,257312835670152,279308438048905,266113761120394,266113760596107,266113759547532,279307900653709,279307900129422,279307899080847,261711419117712,261711418069137,261707123101842,560817778692243,547623101763732,547623101239445,547623100190870,560817241297047,560817240772760,560817239724185,543220759761050,543220758712475,543216463745180,279309511921821,274910928015518,274910927491231,274910926442656,279308974526625,279308974002338,279308972953763,270508584964260,30507269740195823584113080196436142,398071263989940,2476177510334555939558417567932,402469310501058,393664356028611,4089534573802983624,411265403523278,2476177510334592010144664064208,3723878398533872721526152499410,2287973139692965937119448600793,2476177510334213595614235136223,149815337196477425587878661871702039817880862265582,2535602259293131206188419682543,2535592585819890375165622128881,25475914766627096899847910121705714,25476618070120846589228300695998712,11419370061872342790353736928762963752577339646,113022570751,35568925878272918294787,245927382807899233248558364260268839178,75975725324,225978171193104351222588035008044044567,2476177510334213595614235693336,103893209369,71143887130,301051014280030654671950109,567357127332129,43491332389,38960820608334628917543,3603249178610241833,39551188485081317937451,3098819629918097709,3675315566593610031,3675315569814835505,39846372388271364215091,39846372423455736303925,3711313577287061815,3711348761659150649,3711348765417247035,333671200563628255853744444,333675923362456689726525757,31288488529470415245630,336089347386791491111817535,336094069753274360757031232,336094070185619924984598849,31583672463447323906370,31584104809011551473987,340930363327552033328271684,340930363831959589640278341,32173968282603196322118,353014013965727887468335431,353021097659567380012011848,355432160788891122726408521,355439244338615427194229066,355439244482730615270084939,33945288085635041661260,33945288098829449793869,360275537912893099765469518,360275538129070279925764431,34535655966783267246416,34535655962384952004945,129757137703250,120959970414931,120959969890644,129756063437141,129756062912854,47815474015675051315544,47815762246051203027290,3819501138447864156,4107731514599575902,4107749106785620320,48110657954049469682018,3855534333513404772,4143764709665116518,4143782301851160936,48701314078768254816619,4215848693592887661,191337842970990,200133935993199,186939257491824,200134472864113,191337304002930,408630210234900743977505139,226526510551412,235323140444533,226525971583350,427975384820241810414702967,508035851194744,516831944216953,503637265715578,516832481087867,508035312226684,516831405248893,4305826106662457727,35273327472379380404609,3070233959382329738058779529603,113023684996,3644649027093734715112788857223,295012141214655439283818888,4169644408107663073605275881867,114095001997,88860627342,128159419940173982030434704,282921849946846213524394385,3477198968454582674,477541342415512129711968669,80270692843,128152926073697919178445293,165508926912602741288663629928397935092,104429883893,398962198239209832510427639,111413268984,102821106169,691532202960220174630412454347890863542782,111410647551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 507039469837113228721749142576993889743273432374827076680887022382718337346829146874191246687953941397793795177541391702948939790151906100420445789854564477337215319792290483054063189951015190209882133318713883372616489852488024003078708703456179103599831059180913077685624065249304240923170100543016442193693971283259784180531250842124777702547936404289220678059940391038862197404743133971231887147896843660001214469637913394701658163323446789934354082812796476970008586377800525424934395815535304777083972117614882048207800694907817913493728132571629032088804147963117581684402148646072123661792074935307259909458735025297639916846775624658957164692705235436539197838843916881253593406677736897203619909056568984066697571485153635242094622674201015742680407443004381502407893670587196433903630822031829167680206628853747573868727643396592423414659402811374258083950304197269929323378516793124851992907270690057945699961498017929814305496716402906562068625595242025494234495650489538237041998591915311328584682336338527750345803979067548122118710638972255954201886466485989840096908017242215693102187013583447376623505894937221181605266070963460110166214703727379946342009900991771764478550965615570569593308341623927144098744083164354918452598345457550658188440478518729231606851827882964867751485948323907998499130426796327050747940928315578776140412281005015845042215966483633065816362544549673310253846605493918951337627955102017364698547107249431630256076837388363331810922958621723748431842840671461003699602798133670289137336290304250612232591669835069862054061752227149338657424166480834589775285074164821132058144132674113378187286289992911509857749721067077032107163776051073246476155739467628001001872091151463563952770243140672908364691255314102144338032196902444514658581911311662496859027676123978189465326891214180531709333542107031890660463141125055605704447380444680701921389318188960525676618454065995700337259102575539839032427329574448349736847950729317670442987208920325864298127266906096503837379291447191812512853042718857564534362758679900498427583783784167052762938546903464365998125788107816135066060456687918370398738114384009549865901614715820182977203910028208416204186046308250126977896816656992765318348129005807447418897004664160939943229047831847349137010560926881351329704279626063520359406366789422974469915328921527842633980568456019944401058427507110900132475048471230198749144468459665431591531306869082227045188155689353574414348148052669140924312165320832064505917839394629870587620339647592704652836883985835237162471774788080222707328503815501825776692454813432340628131401809207734814098078794378059600884214877169454619922571050952425530270279686889000074674724901567429348981827068564474365743806989947225831175443631841658337592307688219708363575732946762300454325703273171919285561232415277493226350583031418725025503041984296081248526019332996313155293923643932175768399006688713939898386960122376762971143649635899128715906531660483507501616212834757112747860941308926572351818708423762029240126355443132212816576338138201598802512979986817563243679925137295824455423264832594747362478121300930865512638592464207850251771560162321756323178195032049283683611266305009796914275800232186710093846735669572246797259430725255985283720525927788582459751075450798529810272933791045000372083000322908813787215839680680744574813055279936548242978567608764782220542730073563221222789205077571970061937990573661439448555172135772271139380443001539757291299212054881552423803893489372337582307817820250349794791313890723186635116990001676936026801053682171909486052933982010997060872626163357324110855350892764978941481324542736091165763869627543318950141401193773383479293338016510156384823227473071026269632694038616100639164780524199338956473393892396109481736386580054431717320578893723582118291645015402190934050739199198363650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [664306290536714091588688754921885205434886,110876398087,206039913664162661956565979142877581857,2846466294286094886,113021522505,5263591170488516853157416240474555842886439502,2466275198945443947444312871504,36749967911727208600146,102822351443,1393964742534486806386672547391819438625408,102823269021,3793203041324257920268678075038,691536856232048342935885582100866900300449,35569376273417611514531,87048562582899218348249765,4341894499788001969,3763624253738522702411986768658,16949960307648979379853058511509920851248943891,30992779772593399954107639445525268,4486009690011603740,115170054941,3793190947490656690368984847135,1361294976610666500120397685473973060113256,27747505066844585657975383476114281,58441194949686898070418,25151356648453666738968737533629331,127329927467112097480882230934430757240214327174236629104401051257386529202969218419135487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8046078216873926481529286123839517301344360166122659467883541970077740377907357449202788453407571052843383180916183612486620725445932113015595079248591568776112032294246940787503419549737753849378068212502016579376871308945234446777661099835898273319909555341249516618512530124966345675133896667460003391271010217293269716532845294963803609700648209955204923348023121900869838073706128042241444961879787287888680793090816310634609798931252656968794658333660532564741226001616343834305478976846095378880913643245908131434517074831323746620224610742481635913135936787161596589494028511170673500240703097396323610894350109912785301251108833777166635795591489732792269084159680160787370895571298692709798028234414155487980998524381271014737264140319004032596751951642414899795642630627239222388512551581067990081591455118856732307672197547885534216176007862182346316537664962524720344128973640720530566806502923133770866251981013831452324554106022958653442624513420247004566986029131800163300917950079160691500901490919441660676812250768065450324250889914894619106187616353485449692205579222933709386199210742114235650207418195091537341573591057009497445890109177508287891750506278230200813506428790796974337237098656392157744495278579954614419023268627139757076212395169202525573673255910598987144237010293365552828153195197883179622815121991888006784670524892081643599851337438600978826721800473737242284175350335909700749686024989072681048508517945006329554949885031109652506457687759114741864435699386744706147111675996271263219967555057321267723097299632059508997990775493108348377927932852794932066834013074444841428990880119451990852818299753393629480230024673495488435814811026244610506557249368407842784065539072456588639326344464086045270191902498276528871103471590577753421890619484457694168162152205201175594296880709497709413686425109557712197544867313607932516207476148220711562615628794149310763618837036459323246205112441155132734352934139902419138221811035572690300682552126854877890747381208491078704896415775269351285545531610013670341869685382440689717113422219823512487405647130497860055699194235634000370280220336890802035227951650518510632019921101789313676946473600999585366099559927339383426842813944172340302703115305324650667084111491480682275153608341309733528952715273741915531095820523014031046296261825421673541663927637863915701756509133390986171697947739893087688416543576681947900769774469333839966475889326091336084580848862301697499980083051977456639041787245367811902611184717267034052394554481716604040812415474084781126912753926077984672560660690071615824084123397216423809662798643566957870166431408008365182857727143012986402676490585216036763071583577661654598278397988540486742479916617975914649643188007271554038094961474047595347106806759645)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1361294976610666500120397685471767325971588,273243506459279984385660037,110874170502,1146423081359709051173494930149916368470526892401300627,287752387290192794472387923,111947912532,29045579300823467150449069700650325,29045668442177702254745893687465302,19797890047835876091973598767093094,30830530399284500837764649860339047,2069045076716193450910334195394413316707693,674708296036672460136892583396951092806783653452080185113230349697,91354959449248398213489942851267224493571622704563,124233304204928747009070997891654028650909222737361,3763492480381408760672864867795,1852898706874644628211833079934693158286265518987461875811481978101384494936823295]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2054883273050349600513812731984750244113700647699908015348080829663947674550425519232785198185467336142816677374211653894179615187493413753591505164717610894011099960372203600590763048772091765015641962353429608981740619876222966411735074365241328348414448730939419370622279810395099266965080325051760286320568349413563161885380825937376412935715035454579782815607361041251575009389904040315250443587023846645459414330251741280745553591357073341702826350396525381286714727940206007998583324709726569991240232663739700582150395505144288071761812761093785696500940288887377061629834213180249620086087625628792588701417593899632734646477833882264085482205744807149381107224055927624490819085126256586771107880663738922762754320433477756903686328616972423444179224544383181115142078403560156070002956033875157580403014002933526661959302982628683496059482186926091362731791225594716809714160385697107398838106314033137285175300388617219374388037719334385331998014237550073870387541299387329653745819089420521263611063222650462944191802365912435833871976509215042107941208769238589069884079386110743162486907194709909049949242523841345793559437711373877999840667272109379809846053602201795123373675764731996731004699200697129901723029611544428165256068462907417684974042047732410867170556881406923764664398334299592205834509755037293900874247878366341797602887962857759361559903065833661784801705833347616464747610203453460025069732923555269427302753331613496892835284013253275084416325061871977795452328413306921399232858100097031475329648601747442596714148497251011795084314078857817082249200723222322459932712722836833440713269618204210650264745522298632320418902554339514134714306294540658802611946069593624460406225688283596521852064918696898082409588269840144530908589113744744658432420551649728030827110812465136031636945873645427568398426908735077608665810287621039982156071399416324296527052614661218829149691386568271470769017035321243558179438459525347795585416357846405720814680215712738892371677796322459539432180470991083537633722628290281212986174229925583103723421103615635428327345418668909609556157007926639571362505795582849148097383167815230465662718080525026059807361287367594562712190063524805303438337465700145369897615322577052172682440902711152852040372775837010684531092145934270655585551284146371036798225705540859999302008338372264151934801844878372636273114462800978229361857814560813793802518126576838481602996893552097229711469380657581161732913012082854289997307431893909007391740428205993487307008056387964145451267326662001797633142705309696545549057406087373621776867531873622814170630843021917326139107726792448909169783755361831081689998008619121371919736131358705977844634893474268162059368892538459260671320988716646033570019547038534935568755203876)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [112487011856,102822549009,1361294976610666486821033078090128992900627,4630248025539221012,102823138838,696978715322273219143025261026268733773339,111950075422,102286005791,295012731618618159744030240,30506011840789780536677430304970276,2535573241236033231813224666661,111413073446,5709682307680071622100935627690770145496962603,4449958882895697455,2535609513438236602528556881456,696982703330828670541331043375582245819956,543220755535413,3724022260706406862396331923003,3783443383625320935505759409728,81092076481532481588218929402447566401,103895176770,3783443383625320942102829176397,123317222723173012348671568,1010230405321830141081739138642,3855347386736612947,3477185746129524308,28485105643288134260309,4449694986146387545,3070233965875637697401241179738,85080734143412216745472401551610254967,206039913584936920983415799535447381624,139587233524107021005598578586993220588793818060409,10053910126881663160460827010351974620823389091240582125188,3367337155829698741366789117573,36452946262794277951110,30993968198658628869399034602165900,110873253517,114096838286,96378525327,3080137487223749159026731194000,10750260563047781441628968149718595423750821527,691532202473600847616202951691865775642265,110874039962,25475914766626949073676149126502044,2416724952245188803117626332829,2416724952245134696143978632862,85080896392781895029846871741784102567,543207871157928,30830530399284500837703066202314409,3369077396250105520,2535592586410600569467410290354,170160738040834823332775934248253658805,3783443398825456104031044736694,4233768524702357175,112486946488,93181390088923672619565805196524728480099152074457,50222871035880515503953141802524271830299541104007437377509086,20040258774735867804634979870611167,4594201648680081120,2535609513438290639127011858145,3109856503267827205040684046053,84567365351,30830530399284500837764638853994216,30830530399284500837729454481381097,696982703330828670541331331641151360603885,25475914766627096899847914417198830,3477198975970776815,30993433484724132335349618262873845,3545602941995052142389607208694,25475914766626949163754738743678712,60064508428173338613498,38223563444901229500155,4100212171067032228439365916412,25151406184192814905302504451315454,2614665982214546984629847987967,298640689669089370341250816,3070233965875691740596769232642,15659892198191920896627702937065236,30505942512520507714423794463151899,6130721561997133240228655005190971708653857486673683060511,3119751561396466806824578520864,6253330185829750020280794720261199817692388883785843709753,419653884987943421265021094693926903210848252408597856191803463508,20528215235384368305688152761931608,309522350535486475164620634,3477194561013028700,28485177837239062370141,18554916987880809282425836801972385876824102754,3733781919733707576651456386915,696982703330828670541331331641142769620837,2436553755751270367225032513383,2971342618559463272348664600424,696982703330828670541331277584759812527979,4035504567581644652,30506011840789780536587258002904942,2238414431691880475979376301939,268409573888082166668007284,4035695889584265077,253892933046530587658666920029402666870,2505885649293406934004113479543,472702687369727457498830713,3819318589717714811,939964052963605136430976316860694142766222832213170049,30992789678531565876414271964288899,2476177510334501896364499736476,304684728561435145441515421,15659892203028509762938934929037216,114741705684033830130734413679283952974391093237665,7700185565362701071477117840137249236778696047355537823656,1034584022495970979787321437543640518268895,691488316360064454827177388469639718325973248434935786,411425156605383560836413282963043521951236374371151007648117594109,3169355006441117672391950473214,2476177510334591968354629720063]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 119042642571771587270155944821873911283365254402429915393402471989260295494690471368259506079654706049668104353798511330218055743359512141447955744358208605595325104148544633732420915793319935301751763985762181235562940497927239050447961313538552268875176752517643555629871895489787400091460042473688903419119617986719850923321283462053443332487091065430053950552410351793602614407352517154072230501040854374707018739021371986327614771552305613703812994664287711633999349480735950447425400239844376007484267423536883300083822119625829769447044367039079780779713030472036744803365285946037971472673499750423841237255806267970487519382485254706682020041060601758539631543841066605061886022387050760143636055926176446204737361367649025673807107130539652821208998131627712796167930899700320994717535842550407665833422939197915130114097768814261729548418312569929429009769397233454437399639329523067775312142416967528057428276169758632991031108362298254685935388327338973877717151444290426734707057960142715967884629774845349963608979321266462718547860127988328093896331145187804052451458367816975780037979603502728544568004377133614162912326586022483053787587686200593159571753377337739238300737180886496003569404822844677672876969844007194802340596982473581533856144049086044233095140752725777175841967295440588377360374706986671546103776532300127062767121802761052340411057988102328012077989189417204328294306815352075289245836730362599763517248240796823687215161360683744656356338411782249338399823521652275968262846188419137481026189743148965259814784037869077403058898228128541204931039595237355981870882085122756212422736354828948023245997398287383590239039339042018148983116869414309082512620934833738485534533484815461079094473119859033897980607354640363521379677025152070804708316000381323585745036939475323496953034003091224399368282745856879639376844202798948034692071419892620362835225543414011364138107815702801455425454405016185323037607572196809248964501097315012682374100559772197611988823397004992919003853788307075263215169210892983682766090348513195151695210963241578619076877337387919595113507904923038241612381500009699643917257038403831280026672766044904015806699404556810123607457449367968798029933602405077637103083345525578450077167538219476849489571965460640446181861110048365244403154479796151158939995680835707919854753616992017949493471523564872359179468799474201820073375106937820928165964094622234930622620931341520838107051824077518952567975170571218865187982120430267650978610323645240031937284993833820591039630375962543734671333979389489764732895724066979299327708633653675895771695424601361485617248396516615784942016184667047188099047750657448315826829904276846600978866127472325758569231861350045500711625888154613125458175141976542323982889094195783076355103737349568411906346266396429363252488173552023274660738602140757058254310637604593882385796463973938648145595888663673888902411766963061595435571583276023577470714485810218417907033718187656969595172086457855426143625225545853209126242499625415909507084911048739491979295381560146822893172840224500061433113168117636036818982651451813675559459970105940)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [166173459780902726899965380015955810305,3405128177592965128,4558058488493381641,109264279632,104432244817,27894845998083337754708,110337497193,102821304426,85080896363065286210804340662056949872,2991065041759606170366187477117,115708041344,3179184781248341435964895008898,4161728521779615875,3070233959825105641224507431060,336095398981710374043719830,63079919986804681733871673931985397869485385559955565582325921,4233221783979519543471745549435975883314947142173435961862286287411363,25151356629110853625134670737807619,30993799838813286508164770856638735,91354736240312695242385743817905100213953634933153,3297019801138436514,2436495720376259463445486311843,297423793991242609477622180,297423793991225009503934885,3477194577924463016,2436545287220325404174139759017,848832104044970,20528235013406940764697864905398706,866424290089452,4161710929593571821,3477194577924463086,748377999280641585467269535949058287404388437655460350,2436488461212522518027387214335]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 568785278933286240330626456573206530951274853601248636318725883625261391611607059156739589474062865533153371523124202758778074056504504289029768978410719175903236075125903996103455886927759602612387219433816865513795651348090735483490673006146863435720640127333964280619050253284932761861578083887733533238910646834194760978847398358660992149604066029023358759147519481441696398247606012236998706854054023207037868136634279369731376665973201837102740935404830291465933383225834546363602507947131395530457547146505939135207583274363103596439726595620836371270669968203020374220386504786141357544270513292872446698733020046683892118022823442674004080222718650247967098936332125003330196507989882737409628085251532338608914124408564090161262981678650122788309160446535071276140496132472327268776970068661192832032263100378355270993834466398094295244798817435915755686482872299500416359129217109974581730566035139018190580445672349798694898272472532288407158819087538732372291571256441799650209532767575776105774157546990718866160412212393060812024780274787358561807281787926649870953552476959921566340697903726897465997529355966073926435698186955419026933634810115865882134913182326091351197000056772167859786543141989077324121062216802818167566911617141639575533308025747896865403132005918277974613537062372100963372795114896035554852811313909393218006450695975518919772400281596583076878077557935400519135363891287220713470245694546191582462278293248111811401780880059410994741895450838996718759795114412548486462947110764256525310742794656921024767572784964666567257038319174248598428482382030045672743160785597230626706454692853285672535787817693820405920182847300880134587819790597951634440633807801574853228109045361592691913093076066206613488751633646452805973277126264456460697490998346100988901603193687302139059477731747377040708193583411135112361130791135173151877958896273343027393846848380285883145776799052334085791918436865668690419314972954284269599108696663197148614996125146057313215295827824211259626773714614678610977018093247300205688721860739116275935147568355682162008935286175563459443227646077952943760208424030933528659627161725111882358280956553261654829746459045957507946624386842733190178562160907217590630853099091743314734233294316250797100470937843860033044171836769461554230684527621922044243145313882262305134124126014903311916169402843256613707474150105685689358399594602501762619263381764212970577443478476834893056711928787842320918609259034344821150015987698568575500136211286894791545009962859021293523766761969301473740919398429885035522964009574351210140028022280383942818550205847272576251924297774056237925375576396908071954629061181589383456414963668300226695652943017696554746301378360499861839703572641343368928445600315227675373948601130174008062797719830437041829867225153245949671887301693585180790374928)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297422907862856752688896512,10304672454430535894237585413511682,2436545287220325404173333502467,63079919992796474721823203810170675734704615344048158765652505,2232337407897719323949993558984027379046945,718444254030882932948745075926472785101810319791692325,4558058488493382278,3733767409819642805337719970471,3179184781248305400570537843369,4558137662456601293,28883300220580402643788181124815566,25962752079892577412450068075027254,1227240468551460741290388404027428446436516398133156670,91354736240312693538485050775031529208774273702804,252568653958692590162164246796788210601,376077810211754,6130718568841423060262149453551036181415486448860338232294,2505862680588332021390114823144,79197150185,757359659109587033809713938438440986697905865237699573,3405132584231771126,1871918890836169329368698067963,8609116784803592908046381328552245711217269759]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 151000184441294390143635520685258454131550103096937065656030372329528461430896343634752482289171202454815307141208503148351521260920516114253255199766707177899328588874317256374483098634659478454931211014649131941787553465317107716577729240439781260343101731052135893435033850454503789674566594477195447445508180728240809405592795512547093586870344307391548087500888045587284638733319378673620403801159885318539969355663337691110266703336195643103435665581967126070583204816363869065409035286635078672224248685435186794465560944789337336018405427743397996256208954398069194932094192661856648501391199443450288693187871302999850837380509345550598616550966281157263836523603404930438752508710752547898228254860888930966114490982676809809115539969549092874143177713990134937125068210044807568602003352172765867162645345850588642674571509787602551085344328626462247706708950886024310678591290281871816837069920553590558793743221367918685110992014530657320313689523410719550902277474904063410303799485262588173365458593413775757899162950106243192856018879269653173530012787742948904377834734477274605086351543328235572773926352472124236502288874517457042111636258946099155692852526921063731319489169085502968046474574103211002242234117536535920494491282165888491314662113795455464546637000006650819760070207261604815549332502524013892063223668184518775179188622964618516751817219373320621254400321624729588792992886778497259382865940478903828732013628529366472286161037820618081597719005129265514668814751200887270612880103388971381195028250065561328390941998578806558711759663947838770179566348997621776182130798693219878980361111700597253837808707786703943916632685230870674459321027215985934116259286562235651827039432690459505254951295456247384423500245671945304918584571726693573750033824783800829394512466784536284170191002559591153908148213178377767528319200500932733801888230380572253515196371963213185823700849104206883822013090574829389617640507655156760977915262176705211236740129920205942833327450400163968123177347162241163690717871216113162989557390036482721490073067186473690187821520455148069915939393096420774460688542353552574996561323725251407483389259451677637093478217948494226963073532980852451845737813030223810830876632435367063514572056235180717665206564180298925314891791199850455475936037924769115578991975746080673503284286695363832166090247675396959488856033503060204943682283025136215192807981140760386105610232091258846005808513028470898754528091560035076331393050050743796818037635705032929999609263369580019835388968543801119554821704942253129566870242223249521606039557038478151335030522135716337583378360764296257157316230464326644779902608722256606776005135561295096843688656656582045970866480124061909973861679379959446860513443489523535416070588592982295469002198751847293731225979705343524964402200)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [107114896568,313124479180596406437616826,4090308651047897095818109197499,4053725705950600380,33208048929988852325569,3405119375596690691,309517775130387494726540600,526624538066939591376265170614987413872161592288438410006721109328,4558058488493382993,3441152579250167144,13827670832345931437733634192648360555548188017,3404994012746751347,748377999637567860135855410514405513044970493921631705,3410844678953214587723095897027831202070199709198241924981747948625407]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 956400398411061656357151640648115335879761387642760580522356843874637695325938039768774003376080964483784352646705458536713284006119896432818393802939128012765363603069588053022395857357690788894748496139514553303941924915042442346961990929871497820382655822496765987043657884926131520626888118593103744461569408417753699502503310716657944977292272904888199723966842910102735824591786136301923307019374606724636381766618735188268903962803005330782708206108800994025101192604811010133912909336579533705418841634105841334733775943686859311707872049885806670849705930221088561075270612241314683508122641003146145564627573365989856044697753190577078786795106240092501663214121291547855129778414305745471623191282354108962735560643182557859806267341141224399215958999316336781318147496821187240189801311791323871926487739986900617761283916955403139962416153359768525198091396845925547105671898568307599579460102467659335880664859071355488501300529670708977952159322593050523640390681929141669017996565431468237700008999777218967883516349034245399713002683384344276361757089034855989648681233350264627597376116903992667605322269745933175086660400504354237857726594320685010087122467363087226731520672126908422530160530591641351349359335137597744033818193060783896294133588521234861274514216870671230554623208680487725379317781065959114728597726589273185102553723761007452135398383562665408610583802199393576901525030967036326616682235589709318269411594479568940930362881404894583340076538242397386062910303651984427424374075015151781760276840771887377604160483183161270968238959831238755922762266436739389269549645967427835450067183823396541495418321824056685181888231018672830938741732897549497224944712261499202013556682400444290863195113135647837953837083608972263546400035720232579579123987592800860775255389728718696768933221791115051145046100803188566555277134023857295466302252869695071875386339381924747146929152540955907215264405921725945869489193529200040638589490461050084039860251528856065779262425882640771511180879245095160404746976585827303089473403767535138048546785033271736534311791143502663348138923924682859091661653028693169293167795354635513755057948308070591506640877191083049128389819246414583926352118120802151986412216238509226977344509793416643020792014268661668854893303471151104397010480248963766930766144867449776471369517308071882113560290473436423491369743274676863618289135484552802135000487999858610314828822035426161306702201905397191536663561463850316474773236928405533299974237204756985946845300008078804521928625582175807975524853831395094552134601782792361679965897570102513847943946403817874155096265862603230740404046601530814010289624971741556720501898678236008457375661059501633258907093585319311033199464640375503213506050263768237565)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [91354736283882795426740162416309266722508930194986,2525703575272458446259090333228,295010370147111160102133299,137392305621217718678003742506512669858378324647477,101210693174,3179184781248341435960600043064,111412485691,75532341398379903987441628529558633796921059410672290769935936,51227354451083469290194976410366631629032529497442297679093336,2436495720376259463445486313050,4161728521779617371,25477232090797299414222280179228258,4594091676042731107,25477232090789476877842319741460075,4594091682484395628,319173093982479522598756033,80427705902265829152585056978344517316,757359659109467244445156814125361320333563072095887103,37635375470912281026305,29856974723800044570508589390012165,11419370049242648361624268570009117486297685772,1125519594793703848458850729883499245504003105424678681,30507269711186178832010646824689436,4594091650541494048,2436545287663155348335030247202,2436545287663155348335030247214,25477232093217513443925974993772349,6130718568841779986536818039425595483568352196143210733465,57259990729454504124314,57112416776864827711387,2535573237251068084749592993692,2436495720376259470042556080031,1101574350763281627884464444661924412395944817617805221,4197860683362312102,1018640344497865875091127828753922379775762732445837709317008050941486290656001278864102694876,297422907862720413247053790,4161728521779617759,3297002203311972321,2416730996874286876257057120226,9024070130995807882521741159862954990498593718369368055791,1499414653560658051878351352231029639559676226647268588293278275350589576547212460963471826943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2023026671163901636212810804170294814856396027141961087176265569229759565472533779167535960569006134187446826462145027360438845733494120781889857864813645962651236916831660068991307044539621045743601583789375205426144887153474660230440271275291050441675916658463945354228047305575835539333528848510033624024691206828741323081252416254042086037854727865491826530845735918103452295201007324873371961051264168725267350938249333861801604771473503824383560996875656897675182255444209945567147697674307620928032845171072280041706976110780523296408428837826516753748328483544142047141294012776002057245542533173156821879168478226182883993709225531003438924673613967180166060416204975273494290382579865568429245115020171941473539819662603341499257375611941623831040019223518313863171767006293907963253430829804496129434323499663626871235282166925590182719382046138569683918782971207432633257399687611547988144398755073704422045462481200289268318205313036022950281116907913780743346038378550781140794510892414859218677945946529583792812008400501412536446201384336753156998136405914147414586926055655244245017563864789500575201731284180245255311157203141283017530093737549840343517797208398999994032978827064040001043255254195394201889499944377905844731564576053223519308373644486844469613309567200148337952243841947454028475800680407354665196707796714747198992182174559600565962222315619643540118368804091369749209959947065463939427124256886973477877513941485419455497061540074007502507958685060360292467908838644188461034422947019383761570733383630111972167590316660321137592620114544474702186837760388118357179188612791664376063444457467630668851210612703826286624761151076314504452088143823271051984219930001769649852196428811783779401202212750158760870197489918730924310542155334575229842020742846909296550351705268339056950404225784508015534371805572031053166377240575570185410890216612966008093399252748290085610417055517322154664464528996643787413265040441626848399339440846527300393001514708074898034303538582874445485816212485772445536547345710668652738711260473644046097168619922606427735814492772296102515300667361758038966698684815279476809883169801707948379970242727326596438762648152898868312184567080316749091654187747881426973036008060872292079672455033681145426598000626072814306716272809569817128260658893532859557504462364317561022180541743655675479176386747518241675852007236761644462521460819550149176061506098452749881390610563666479466269122894201159735364461793511815006719602313417361496444371058869581486555949194617565464057399292794326466631205482396818999636464776369036810040297990758701142006430730350938194254025159237763196488683225556639023296063165924930058452696395742147547038943644483192600937548329996914395235513632052820739794324635910994325542225309072778116343733574339642204982567833853116302066818457065518588399375948639303104145661949)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [91354736283882795426740162415571396959560548131028,3350816675993723100,3477194576316178656,3855347388884230371,1119225955967157794397414498534,3842712175101642864535919927547,19797810808792142836257160755454307,748378731548068846012795170828319613459584244541464985,1361274368951777881971129073968717129916827,166171187616183823482803831041543446940,96378266014,3555496783818219613773263741343,748378731548068846012876548076506431463453612827910622,86178111967,696941492394576847197334737096691457794529,308313276078803665660191208,416362875848781080526856923706042583609498433946627490814765736447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11160796293918909870422048429856507869847997105429583728800209636957051878804695916669820846688863246777388913915347412793206041883904975744711323124801816041281996576588453555488075598463528004676712714123057703239266276705580530331231018522806448905092185753465159064103671444458828543429535375917633379138537385310042120120266563566548467530421091963564497406763254553934752474421306432896507187592315678427769330283518237848304274995707944673098583196658337189414922088979816206488873801978561380583899338495219257718625659611851076722521187522340725992797512903989524570141066247169996404012502563595094237289934896089038707005078051810131583765465812510014508685161984871981483497930648819811701553889084277108431677399827815927229033180711027384926631007016481599910046650139746320898401089251337459572524479120541480818147980972109969685597153309767249589579228745472845365759970664909028743371200790284060589916097081145172605425310867643850568618665228648898588608339053471721559719246796068484658969660919255377265732439206800264270652388823028147135728526639707159816648765257783569351140295584909402148311101003982278954444308240599253798768904453893008435519471891948663683046062377927203310695367545041553297861646565208471130209162727951019560126756775950166360117858777899485820022169415169267762609022713305232806639400797221632233247908562867920457532785706426800571659252049339795251093620146779363930461570938809626329955679682640459893446445952165822764362127227998665780168841348732955170229561704411366096867535928492179016117435933255462027778942940814071081776359123386029240284923903531545989584184761133834912455614341456448966580287653005034006872461065029224818568320060097389869144996205265770521242652988753766596650769315681573158283464656785250467987140204881498298150990790210904954761048739588270068735631005425303563665152392315095683821629409325517778961915197656217578237685877154524817841908322375750023382667701060186870397078744687251421581894800353277980836425485278444989096687055871023902447330800973534387293357520178988273644874898351986602041560541416279235098128172669187362578638477549961421971545968427296177493922940523776568884160309019963757846591864631319126273182255830262067923505240479310439038109370872650614467099399166683153434873339860034436171292540657214788735052619251861511594291754859876903257991302763670259334280194809528040010853980399982988183375822106374292438799559302462019141778902121730309985515818852740198570938952415363664592113758481520426683093468200875042946127266777432827542041608155223060551446329320076301387766642789225935916438758540818009432391931335182849683805919129402428277496442440376116178412395979224877015011192290752988347096206370526610617327198090497645460)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24502240312974299003035039470789129,27747505077725803496247984981844490,11151701206528661551115742482351523285844796006,25962752021863400147132925538181735,102284239464,11374681407339315505318090421474040430521131626,508035311673963,163514354623470143546391621480298914415,102284436080,29938104376723827339110959797412467,4594091650541363829,25152713539559085437913798896755323,170161873994442465294372205366151094910,3110013682957681929533867336327,393664356033160,116243079817,25476934987603656580894705579696781,5841918321912274603036713589154446,25477232093217512236695176133124756,114097169045,29856974740725743986936154312680097,20284846164660977747105090399445666,3783299521305122776650426032805,2535602259293131190792034722471,19959772941322316947979109538439851,3783299521305122741461758976706,139584825702491341021781845503197473859386382164678,25476618072538994457226647624917715,2535602259293131100600671019734,4486009690011673319,2436525944407211570102243238640,309513495017335260598805233,295012731510465797989475058,20771653708129330714904572409160440,301051014280030657087873786,36749823792141086237436,27586543309564863304951944952029953,301056916103073189237760778,30993433484731068329155527873438481,3477198975971042066,51428148134856530597329326433441039698771739212482782378238880,1881891328335380997083059921828,229723062540940069832467367,1881891329073827317545064670121,6228810256810520389214335438275848272477920093001601164274,284086704888557495984143977238628393743599021288242256775787630140236332737535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 203120191532713285940526476569628845301536264287290765058097972290579539242374814904900081420712295948465030910853145668142803138898449778974143381986477199048704225317214075418021313940716805712784871373686171047683743206040781787714278630030281464629522296625978667697187144558749499589636781403515620867909327802470950218735476426421832626654033151173356215971499457547694101829024190896053491377340849489133058946404092221373764017761830120905799651994563764646459091667496453304445258501023914331653785741566176314407130185503230529248322988966887060071582390026519952112987617653511191516717720488859149440905635012610873569689955837824345697194949273448059461331657171096058860617704216231273570030908776822087900646442032714474615423943297176467659638352405669637404113826865391157600049034448609902675837298079071480040129183631411446778855476107118143504398186039420657877404991794687744977582594536398980234549427714006367246302671664665799006644680129380301664729564882913656855906256805208541211380997830383369103232032184162902504541116559182668494766832613622682813209624328324105622325329694641192982372301828595617388215014784608944182022313363413877892641135485080040037266834452280322358256116553518562820464947947383145372413826694864288352683609199675060741410071643743887893937537355922753197914746943336381334171514106742896782937257640481551008508856147993442299895423436303750081690313861689202548573536223143533794944679029834846764579391420778216225206214968328992665947868646678926063331111388406068010386891135911038483885641258905735235839641921390445865211931030000507647379429573625020710849871455031314559068562072632961385974530751470022844557621898439403857458368314307717645311160704150007054442617616093349494208820970422192874891891065326564513268108905598611311229702156891882603031556702127224988221690559140256710230895748974569523657192314729469299352329676162138077991955655390555149095770410236791833751614696310601947898914828850210801141854646528481267776479855542699122129967402799977698015201563927202241726214275149188262048506848221451025650895487746434655325279085355091382803874589181123893889527320224706212346231639586905478540173046846904202298533203427835797188133824517061618429998521470557982222120872421152270661681576415463226976414189022377058516769082808281795947811944919978365990611670015905268521769710757133749544731728964208330370501651271536505151893483344824444674417446335065834504883289369409238578604286275049597378819720192835830010657991642490860414810649185646136072512115497067262532532291062941196447217053272615799942727144549341504607040782924743949379020010210748611252067731767812572810745317965005149096618419026984058759054765323571895412775152578371539301985492008227285720504555907910615902940003121284562306120898485431165155228960490144863991297657481474375271194858909405577399408725088979020538710634102174911505653500293357479520711750371051813472765)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [760352814552065477199015556430157259823964854028772386,142242811982918921434752784390647948327,167502525477800362327216208234809533481,2535602259293131100622416815151,17039108809365186159481515733266382246112175159,34388316188174704976952,84413118002228051727808036518541370464,1119225955967157794395803690082,104967152739,114094941284,84415876667405124492317482042158130304,297430878405763610013017244,1306842482686674560739834924410255950455999,3179184782133857195900167726274,4558058488492598467,3070293205454462146271476524283,253892933046530586921427729203942368510,696982703006201152764478089066827624719661,760352814552065477199015516811240299413337540557972782,297422907862856753225901366,229719520423795522978686264,105503958448,10304583255039891482117840882279877,418008983105954594116606173457555356958510321224801559243981759952,3179184782133857213492353770961,696982703330798934585419080196373282268628,418008983105954594116606173458221999375660360646497820026149971414,393664356099543,28042365962455753663961,50021979260426796354915021662965329788984474164400538967320036,20446897404693249665914106296051174,2416716485041508486718147175911,2416681425749963730719315994088,2416681425749963730699718370793,139944491445850604175865709458556928783376467895793,2069125490060475894263193245118615711458803,2270637118835467033053346847360646089352695,63581030906201957013452676970327085801409141450236,189992655217665508709329012108770492574718085346898471953579801346756163566418997850580479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 11302493779774584613440600296993444063380211350484659727624674925892193909905550172924512258730738693818307001285219281468497739139339041875663876204768324955991512508220421161322836664747113860838050583551461142876032628951760330324079817089904023656805167852460460813811653113008692299350105669960120381435510020795008954705446743915922111170901229211181206676509311015152635276796990462951206033130477742776644934143627322341513381560231602844093747162073404082091678416586160263408053447062952706843709309486065834063601171254606357686286687316755939309575062290066288601286238162578109614588615267223342625530644459721232752574745823473057397685729372904929078397030313227503158102659783741497599153278536567530330124442705860761945573771610013641959619735272757474965395361305755156349677636780287470734898642148088440469572820884295769974720749665253577755679270651658761629406094385436731122735422198796769768591924699400302581667794290136639283972388853768277376979409869392307480152116312609484160908209847892691690715948283712771222935778924440236542152500174513017931948046514528888114664682418016238176947339088522633606850932008049123946083330458890239108030017929210334148452372678116932169181017625857019420971253936359077164072716788654059787465812650509303371619628279035923286169580996659580457468980793575131208291251092830503483591613275067602612623801342052808822669598923371418093302745988653871178858023465755651945074424449561426288983548215040781957941892664966252626027316186657513871482977850446795590605378746778729754656050046141079618596060821016711718543103679391856929396981871157743705465869768427739857241168502250326733358771862376265728347183651388794659219974517463041450635522003493898737413192439792354311647273020552926963146864440699930320489876975566040380068992879048493025452446856054414949115675871927526386510998451838153702902173933307531868527906468715250071348128046663902895998620622514577368161094759022913097749276133770210628329269262530771692533049723178663140401991240814047800706386730959118968538944422240063369981837026458489252744884166160100807818045121657445157822396918450036462315554414772176138090921805815820178398370302625233385530046921833736883737828199910458529413438987223317757235736274580051711275224544700414928599136913898506631764137435743564256002968404466546994515409194008492126887987483051997592231566492982397215146730046533207869008214930810728526006306249435503048999709663036809060012178408460640602494672498955392425826277426354640775359664312434253279567303533376926771930588599491208876019930206494479205519732977176061798541985753879264918856810679082122274529801010874647981345170033402072820966548472569078009416881935539994736386081592817078878971059953036300208085396622047739641511416686994989658225126919461397168183657592812762795255405353047013594285)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6228810256810520389214335194886959627682832274585743173294,25151356629110853607109273890432817,3138925056693471419845859107974511107034830766371102959414,51026413623791783028443833251656477523554467438944278621366239,28884409418483708022974880880404448,6032453256303929565152892436365114887661917864712903927787,9736121175700384762275386838558703,76935297784975655834541238233061850690843292996768323794708479]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 467842711679239556112732193976409291610177956320230728507323531887483916353372361342656243569093610483370504268962001270883881514031532675611591831228487546022177139371245910311206488548435393067368093927340952538575495601464669195921665160960087188528709416304783407012572920378730050619682590242535822464870440697516324792225695028215726782502843936527457638964772445197480721013153824161781471603543001653933658933821708104377479679232745636173714553116059954444580745128421640190768328549404225015047405750881463759243919262790894562115755534016877517363316317825974140800890700839480579958360959257823827841048948716453036287085764837098420936313891065972758860857817775567933614727849871215388824610926772652445520225911814938898573672472130047610553536385265811998576282820868142591336088646539736763735433011122546871300786254403838382540395425514226798678629068140217430758753327552890124200516040774908937729138277182890301748560455823224945634081134314010732963619077820358542063165061126953720257639196561232417420202746420037420382581859171809139289597890742942415928003185951162730925045881227981145679623996563683406706697838576646949110584195485356573529287897027905400784435284922769300671793512278173485586882915809679113301212124364237274994888422222693920752278354585668736537749155008212626263268576435701875133597607644723358893189577332825682039690342249469841846299081064601802751106973594606538333284718908619663170735234938282754093320584553392431380756838906735879252824209563122146774033850383930703381814114684911767548122768729583755145206697852780137665392426700229776914046821809484256774163993654109424498793827663878548117787833833257972150420602251691564560817279023146273203881151729642209486783869013352077230705358668104589650817242692670973883439062846476976387002815357893148607879474229645199107807873239335855030732895000995548107547641780211930840012302254548185876095749879206970219904545566268073736361420947450283452323189059435621558815951454208001654257298334699375076685646447048404684746519631560757858913287305927423682594522768307718244186343474525088931862424494125959062166664406038259057627717950335664459001050065602684694343766541111416482776928856455141265871728974502884846028828673246869591590197808910881690974727724550143278485161464935952618303692112560583440424220892298117422574524634060186692108504172456361029039360807647385794480175360723238649143179136256860961585582227609583865470228035291375067613426776312304035135587513893885743963030639664844925759460251008966887652187427144333040854733275302581384558502314042984103709447070385329275229385733227520858081549005577602386891040864721569918423617887473605450916657673247383075991926131181262788)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [760352814552065477199015516812449225232952169732679865,116242753722,3405132577786964306,51026413623791783028443833250763942540504211242925566224411004,51026413623791783028443833249871467000341966329060891202857428,696982703330719706422904815858779738319319,1747775317402372349163719614409106594900447,1034938621723096900300589402508016937067689119823318436706823060892061409703895752901993146879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 424668539378081272987555826573000823606834468735742790693545271324688466035304755834512396062313814608622257339615710780984671218006817392964725174168415876193504044872302017400837261037012244598814889453516069350731892512410251893381805674895648666340091571734567055233627799732886416197504119964935293998984419290461293466737142531646062111812476338005505417972513051769546357233267157774347534827280010668334883269599371281700590829417316349784184606196049631802411508108782200657219707125470449766404095838101207385269487190943480061652718236137336798087342069792084152916349997800553390211445686038448349378896340044115713436668548616479535706958195768685521175766053321551030422151243328386564088717711435660737447993872396975528423136314173037393114345111745361005721579619955960643407124507305830982095921195297513744883758794263385957406751798628567317819427234630372395408715121842259501040518875898250597619350227966426954435608033733470011031863378544927746516391844018472587993118511926842200293974938168895946880836864638450261768459908882203768547763716820843323612288972857186606402163060314046596485823576882303311785210387412002045786330589706871199818253218227866893252109795347565058063426960165460814240950789686200853216580636030144336447815007441523265168717023447069966208131439043684838062135222348812527945978166594838213247999192750261066961468679886661828470656703808741971431915253728873336033761595327871833759440584419515438057075258551597979559798201187748644579537103658978150703383834084427304398517197979458484326072174100488288899652773376167220910422128821026134522782034637595381990989008261658360879099187564999224430167602311411599153887081854495478457853938436836631624699816725571244419739338910332894047779527775352986742641790251583142262102165317552558493640896072278519185644866930829530992159168016062490159052328071390981784297498163589603520384104354197089385365712198443245927764000873694323321898843366813912592681089277461036482457974672337037216991927134728568130643530071703719897172021464655511875253595986578863796771162620993555521617351985868411642975168242143175451472754647120244446095796552848977285042564514057974815514084111776562728350477135001462686867457020079603136656608008565112994222031935861581391345868627392203604492336734527620951385580202898052716322846222308395173510502844911248784294279129174958206528192231203156437405308540980822816097491821649928947451583599543427378023637663200214303315343461790239132151103408170076454210432680517383452446115028362328388248219498656035484960275366342596357857570592277649792385583864299027662516055498775653293131259381266240122180400507656661688628195901445265647404626087436587235976887134698294189151503556874472643484401144431789)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [166173459780877336506274504589286386194,92816505682625180322145448826397729525839162681879,233964330687434276836663131419840522779,71514873682103579785456756854918264997239728033100261477198369,9898935108905744071087423971830306,3855202235630463524,3070196483124643542324197960229,115170388518,8600761843356843481542505494293032,91354736283882795751506351236160721136963353487915,108808341820198209905568302,2991152077334816495582800194095,308310620360366529175759408,51428221706615108889237477048302788214211099905220004847495792,459410703171527897864088322,1388518230740618571661052367214966217616139,459410703171552091414866701,459410703171527889273858831,748378731548068846012957677740311137138563191414369106,11419370061872342790353737666794856283248700332,4594197249559833522,6204290328156666167480601561283275585856161323889964002283,85080734004733911041514707424098823151,1101573255484547290104166284119416643460873092767165428,134463860240516198619794787381895790242772317449215]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 285742696343252931692036993274860382838693348490536070094164865490803083276314449376212109174292240220099598837985865121050294693493422634385162925442235614887676777196043898177809162479515255172374496020698457136433265496352007477808054441535605659002296783750840180698247968997593351900775023692423294355354057641286949795567942373805365761123446829883334607271803812163358103353763226985036099674138241955989987917029319799565798121942696350028515964522897279199722365729797947435415453955742983288442401767454098097389476128577734975197564206302224202528978298598506463753244150180789570853826361166508806079902514314615305821158153793343675650753030507231678547851171410292457385424276075965112707415784321770543833963356474702975985299457774693005620648971636794306131962377463356800202805930833480909768766476061986482217760490954956983070469364145298559336250991134795113593924050707456506628324605693381562907665037774987093916972407914998764172053686118716814101445152566660848537465249988906441764443168625157680411590686641483933431114103032720899858871497032292214775389147622230092613634409515937450121961804005920764336075136707769160801926761752073839199092802302106201500007549610769941469615778421708055602785603385912518979254798407261068525500525864275433237078883226982278053972260049320953083132033324466899978708529031266632217775321320507082187061759530599675133279426180642247430136039877407709010338186857927346903943851531961235133364319842469663539316223238222322519896217892122375857321096410208954751968091437879563517718701617546406483757223687749802422003961240875876538808262956461687268081908578978633507694100224118264944629436412938066435836293582088955399939042866206379009084406958703581835294709047796054836577927904678666638212286219698730562877194251728601890256425529248985164158962967103793109698282887671496761862569726702961962974139497694104468190361075680284216799790090771639153156637658926918699222323589309345719276952221440913138763383427873803994133332519705242257076037193765424231290705847717744056252070090291410637815220624704099092532074435711841313345407345216311462783951406395805074506212650076867527081304776258777389150846470774303495475122730420098678481539836935784857093174259403293220429725515213861150122293742827008903208338089647552475404116611959546751319279780117205909623124961282195403667150112317229281637784613893553628427230261672017135802165982790105445508272121877644253993022253795114485108169809653361780316679332118325559501166077083441053196303872637827015412736672391154697706829495256376538829404528808241446756648554694743095723062344352096518656760876437627820747428146596302608167907246330598454827597003574175467214149319986604612460135723802734919106862721022638019178536302956671481252373706533364416233397270091631242513405)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1029134182844860465296489693679186443938858,9024097091318920505649698689729655603434688421993039539294,91354825628426372804296310891602852478679162203245,113023102063,642528218566996242961017271830360450477171,11419370061872342790353736928853035748077546615,12668217197626220155342313316212396410123201656,696981374102783361978372308610254248520826,83085918475215906520611185223248292990,85080734004733915321735863648983723137,3773395996563116707419159276674,102285618307,83085918475215906520611240202051529861,20771653708129329976184471011896455,748378731548068846013119936991750251364309243534945575,766339125258572864857223025466536461664408674009263402,115168161085,4558058486881987902,3109854085711353904159242661186,226183371850563613450992203622778574376062916432185670528718405408788940500304,23205196053572945155724280219905361,28272990841079768338941199932605495923778231261791531496843768769883417957,127329927444877300261357115246388315955188415102331205593256717845087886279015725926886911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16308303639787695436361908345219113092696962229563218851579114043099026217063067570839035030941881593268318408945993352460559624958531105696164535349063159440620023565976337280932015965727691722711828686395351695081569728244642937062112108287656083711884156681429279267394012497254621204259850279822455099451181749887613033793626415761937787320050092065730214112947969715927741470084284433529944612704318536521285800476902131882354601913622795208595005393674665200792349884976818697976162850993599254339569041152615570830876843403959922908077713959093414106978999193402675347439874750994672888081543096080570533354721288921100132092333648429746333354417144186597151851704905508276818989843333423249549122946406351907285097742880157139826665632258629084242242843541133180385913048849804149173616254775402906275295080504932088998249822824306322285410030400975936455918754679186694479942753173916165699719617996897962349062018474064913420878371606337227191294636780403357058381279578051739166898547543669046694271423738457191513661723710528045810862136186273113477953710234720577263660531873074858846185627201413019487466860862952858189213282208651324617345927009589427465958244799274487453042902432321800349593858332373441156974152762328491144588014016032310315936391199923260746240698796347813312389622149462258645429992216537330404705330307924162507237886340320922353073892130515105323528299842728532293449663582563760536330774940747226527131017155949191436120281332777901519434677395144231366989642408469079629066196421723174834492896946732035076580123954334339462145861242262626544741093560133963604210315035913395853003084967150987441877245960911163683911546951335503450270305028800203622367980863603638130758285722822496130664202634778502538005838468485592901609692407392163584961137039733310252784123879262643035046151504159463444182758938493842058245647842220866282593861653360635821196698733351131272442748111228507601405046011581744513208415131971594774916157663279708959699832886223547909505572906442444385308412661943195260198812335404752949143915976143546738582021976999786452249675845915972087235209771762083132312719906052182833138792256769271863538951010416633658480110382582644182144407806044484536430334616119569789188128060537123974754999481557771138260417221503012503352536004475241597219664256702376578978097854326841030565259509185082548935302223595940993134248702322949199216561734974171975523500292495482071498521873891780797587355269504784398815115976635747943292287563547332863703928908292186732313335993176050710707455723105735006081588213620784290559054015199371149114192271344131511639559779876860772307501855996954913675161676571077969336250295148978905565991501827448746479918022716339751277081455922661000272317949540625728408552631235893992836639872686090171510218047592)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [642515589602803595958675721652855070469661,85080734004727866412452671871337377320,696981372966661357008612306674601079778858,6277850114118228832681802380885381337140356362129559170783,4558058452253814525,5575801601938799057626507395550368768130527098,3387117599499919468162947461003,696962762638974782829834699979535342907316,51428148134856530597329323772956628865311812360573661641879547,9991915451564265738450039588425799907270275071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1490365018094320148904330045615921010725726976900610381526930750407351129651342135857683163753532028422309275266545653551237236234588659466553187233246409812480958914572304751707442194233242468657068814117208101932047128817934095384164443472212752170282738557086405508873331116087408338951626247104397357260585629665073048153768519742381726915626366092348652022803487248107233016142906333904009201222022308659650346029850707220780899254872005038975590225205264409007838716677174399080975722521136903353226544687626680451657645114514771894431045118897196055643600967355876789166360701858271059939042479423205029510665189798582431290946873201121350097178177713969051579918887815803056127642219487052473579746207793355652927175003088366268504158882287079183290764692230157858462440883033081940254215498399301775728598894115878481424433441514676945509524808041904341212181342862127416716741878584255523034985841305247754193967627193041618849160318332423829695714976716794611306251351213549388476477883808664309555490835812351977441156555711107681683820109383542525768179103572332561286693041018490774568262853472823941244502110466090558809667562419600257867065744001819455027170594069675279325812618886511888110426429514030470166295627479981498759672531300483623569790220136787268494372216436438564190223942015487760007992665675922560387996048899754727361590959727108825192410142629865360622946021840965041756089886606976071619520569422889444053889816332447188484674734544342208995042924303561169839745668035479217041645046303589297234815878550474902385322857791700140608686932628899209159653736525676168274891071901394407949640753716550543472328944761370846826073573477676105375099103740632725900455351513240825854321312526878769460807190787404602047983332746523643995582213571179706265370765559563010291350418010793676165904638459972184471994150878409458652535044401442592039821296449489233622677033286437020048428449922242198820708979670187823358021344585479394089243974370326723843790585773715602437404825080950863992045788053214043049101860384783075854758069955332340186086194908708703189185821761943910121828970590041212624778162115311835006175569535157650700082454676590549276717372201914501859709332114869620451994244579852135883106389810678990252311989135307004180607547567702291566506677451908049825786917032712845951024833583792231983722133553448205354216224894146761877999226944782990601041763434232357227623510632545609090907617955787315922120135326100777258383924328553394810028482948488254949295310114250966925612035418920829508454640875917317209084861224280484618194066411179726489736286764036148416888023782714365643629572578999441919647782985152822965457190788101779664844872083487334359554710607031589780903657452002748552103768500)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766339125258572855551977809860656095524202714364293228,4594091680337703021,2416681423240629899992465551474,748378731548068846012957677714921038000917665524658397,85080734004733911041550745017210810652,411425558658677650634465890428496880661893604893479892782543188288,2436495720376259463444412576067,748378731548145074581601414200277852480430613823140316,2823705011125797348349760771879677258956828878658405856781354790102711111898804735]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7668091550846058232439385151204499284447311340343063020040165998811530582879672501170238472750050251702085162042721571255975557154862063619485345417174191573702854253308654011341234240599433797894707546006067744425820855715090362291453851445867101824336467379343118398054639794029261549178005798584095329948820935464823427573579713767149386210777842581004335860736231104960201614687888946712344683918263201000164672958498299049852517406801891177174871556236770012904653237812787546122013629833593131549027237514070297558515409414396489917730568001492721534442446977742454000790719642597856171270695901070380868971886122307509571668330562496537049774221890912455138634038912002130069631616828718202905965382065880080985997746243509219761120714419405620526917176716183962800967820158617034592479660463846389159136772510761764927294826975543490662038422423761956592059424790601252698626069148533238683924435975031940861031208062689497577877967645264225463483131205131117870538119473713894525853992251107899308033865755793816670198387462979990995110056107551478123290927034047001298236241138776732959921044030283920370283046256833945467420818133490950359660405441895081329455712109260006993858244821753927764212695075911262569988407994742021520911131740692187393801655833955167558595588639696400289353039388077869926796211861282232845904368011800297756523391457916054976375209815886239217819452662625813199538869006205771568482392851383946210424471434933217834512038036190617070203422494873165708214633746989372977849585342976049328981884386169482568808294406655917671589576019843570620030950552898115345970033365059278959759517789554893033883655702305210373763643273763326577737291451203843709416594435391052512768656471840946247061294871448044368978445734291262259786704690618266350014457827736022271214356034235847584404802476873165342908071266115847025997449876156423537434046952292545195531480641723878257762437267354456286848229746250420667298753777894503309041787913403350271681789304474451038347297727132754519062992483089685213489086769270204780677513322087849927638041419144171007768046103486050031289892604103205310957439009311059985881809491663200588407202125364909390273036705798800645333477350109776780925508921092293601094001316492326284047364573238275521828898438861234198367621517351145932026196281441957868813625112823690007229477802990092799459264426422323416390117371374861030338804425262922155613284815672635042538835993897976774775355359324344124609432397005576348908699961705344125086542123600988678977983736979315121740036395615091086278383673696568068759552132768095973990185886717308945110304323689897442214978576484299540440959785444739874084972430298078517874405596225530867220581691704749367558258895099828)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [567391755514441,47857481859109981452440282353535562534,108189102944,1361291651187580755751433408472567621530522,2535602259293131225981238653851,297431321235707770099151772,4575940928966800285,3424324652286789931573345515746391454388322318908353218964959976666040,6569346113661900190791491196366689606561969308653597803797935027870275711236738943736359608548036023489115107,440862857977980690265020285574340828777725742622310386065919699913829190699212601735333846042081422401515267153540095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1664081713822010224414099764453203738052544211829440425645081164999220006165872066521977541491249724266686374405929320149925843229800863902847038121789961153095905449913187411740345131388554810515630588386784643577943155582398797878608708399362384905006643760230737337965033082754749996113502589532593467269530756734286559792334474487999098272743668583227171303821416951530163068607680592226622497071552358970443155612296280045318361717778426835997812917501495485554831038915878635322205452095491440809852614222937252738176030339363582491539729360090535977076662288385011668137882110349871105199489550902867295011219403350587842525460328038165075180473124923647446849953547656490263637000713166481601691234720452048430946831542673781954591629818280868294572257514238079820645418815030846688927727783467604609338077007528314220584478364125958891193914226650640401133717393029747984499151786774337125138719189068304173556321467587157925988291530829743391853235488683889486208198289315090963730097689633659000072476069086149296514478885570479237806673568815776064789822845622782461174819969767243038301380366183515239058669044604578923564277799309401966702956880972262375743774078720792685586215032559894741794164868186162826216507477486769667561504283348838535820939606017704419037139545475973796374859205046679240269315730927059673191262706806934613002308008630201110936830357704867055313243798941855397654673407187948031465521227560124376201209354755689235671157074908094431560023053760705873005046980680184386706642320858480375577305767799779721276833599877110391036728521860383436089098906626362610105205133066706887034630242669158813755660657009228179053917097893810610816468950203720449653068904088915190611512282057566605068285402492984197903148183099584195402935984633676593017218137439565652336103696440507787458894636092813584999008494230737239739031656518073532851054136522736517387569042825128517795828141334525306359653788776255576479270099167831701781709464490094331682684442317624618775605837284322126094869566013649672663175259504805084452709412258778660523531162488129479342388117917857554647277864046854549831638660483300182300458447086115350902201219451855596480533989107569083109527053206921607898300162923804300326769264509583239773862776023289833815354088079610800962681068631175165027781884888513898918106863600076091177073252278663951017848536100921910674791219332552771676182657648920350341026331942459685341042801867359757397585706295017372137794903969283322963043025574058009403345720207202866645948077302013761725626711028225604618878832195017890424298417748428763205077439288237523931011382920488660398325959146108076878202793490843187946090139485603694420060653789098201893345483914685577896818783010414466315189791753)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [29518267666326742807615,20771574454575832301632840857826369,25476618036262660111165412687459403,2525695109101813856376252478541,1393956766030518872744609354706095440671822,1393966071762472684154863359450442943640693,3119751561396466806824579052662,1227286875599762311500907668148751079717304770826777788,4053716906638193853,2525695111463248951900774839488,190100293683600364851111315795809744066,419653884987943421265021094693926903210834948467396495626460378310,170161873994442466327281771707249931485,11419370059878176228582131907306983390373131492,1252323525821113308850080198654436314690956,84413118002231678505266880406065493389,33207742636835680073104,305892768721132872779904401,96379581842,6130712573030955910232927522953748086751298140376793527700,3545741969645007531852361315733,11151586871651753503233614087441631558274463126,3477194577924470167,27585275527174011430884148840641944,3733781910583041524623104554394,3793203040733890052314861680028,1344917548819014739066004881477118440977828,3440877671008908711,85080896402660028639841881043818788266,212686864998865912905658788873795646891,116934136551436289893226915064429211813448064087468,696982703006131824495057818981187177657777,3169340499331282296842928010674,4467971070034228659,4449958879138985398,206051029296172733480382612589713798597,3070399609965988300788579677648,1143476699813139182186069376057564057044052425028810208,1388518230091056512478610488508904948217323,318462923146665634640518091512162190986249916488926449363142668731566389638650,13684930034027129478948186881941883394307749159507728385316129532560948662869628990493199079912959]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1818099517802971793059630382217904797302294550915826985097098518848707440536159981745422778606463886858710680964198019052750394299619963615593781618065018307876763937514101310015480019064730145051670105228573218345414623192598615841377316650826976882393298710272921853786128447411663682521316223676156047838540916533573750291386670348898205234799394846004116987199546773782606010610373400514912669045965034025707308371650339176317902854819949162950906507485098376497198252477923869391340307672914284991699522569472246820882581253355871319495941360270450708920588081831655533555797798243509307543008452222438769465248547792780794153954760775651173616036260856630213630491540480535415647821731423385023073807114776512498004874583504762135569069078669542347750998127747587979193927099565534047037942721988832693483416611117915499640928970485266131932134281165997901879547898716830039874556383208333495499212958249063435670338006062214375540989570540157836666871577277329363700761982192684658765642924448744262679726675109068031014365143356160558861973884970966583434629075350300743642811859463139353736678916304814320649105307232613322727916292655687285902497428883507618259750210391358625574917817832797805447333866274996372133090308377941322972262451356975127290839050876702339417917687655025934514443327512840944829770419760316104911863368412019927242276919185601374254780163890955193084714404049066944038071520882572094362993382515225894768969502958147504540852204622832669832432405594124280026505356173172144028664644751417959104490968683528419304979456703139034503423841253177276654372638971608816933401685936783529974373446778657778694813495064616585254734603497736175461222317353869668491974175935621649913082926342745804089565565253044571516157415329940319634730002360209437597661621329143075062671965316856480487959051225284547666459316030145562090310291457765595823229839469847456889523618227921141808568084736450988003861311555182749394688834551833223881997317867002698158194413584026881438067493412777214943887292713901902706596108200892584061148367735102696366842394844651461627477645420460431595587322355628411462072066729186588087924307875837848795814530132759223708540054768439419000419796756892282739474588100520744477182856274442891198630906513332157502576090037053845931351229288560922209222818126401518703339367716814792645144795777117966827554734987558641003494805388930007555137430952705674817617640361819193468203179927241598389192143188162935354289608712657135057945645773647270958596906443320634395763780084718546013744808426464891136049333141423485100160182781564941051680541557779253532943412925584862761747913316053094405366026288382195377658011371947804942607364008712196678899844916286157509292595993431127488013801204855213434082895827430949859679948133851085734166149654435513018444628256481626921090443716204755190379842266596981331138465756466849806175208843352447271878270804)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [50222871035880515503953142467462986414537532746388479762118189,8430667223207046588357681964248145754792048213,696978715322273208258412699375977609836118,1029138175072186824816761927215178785240670,46773628239753619989043458146156486531266333029996,419653884987943421265021078360372966318853433659161188914257376917,25962752060549764298616001279211158,565772500379084623233444815044285068280335824907056802,27610315342123759851358235672922619645467200520347180477524822477931722475,2069078974220873482928548183924479735772933,467952339235442466562087040883823103712333172693187225708972642103289395967514608376371110859297549155121826743727909,57850286539813209782054,18377158923919424915297082396872648060316858182,3179184781838709303914417502023,696981374102832854185859927442766586459978,4143555776949237579,11285521993327175760204038892090601987081549680,696981374102832860230489025515912459892594,49620195625686158399784588353149145788844202241396761979238276,3783403489073273679131273279365,3477194576313595782,748377999637567860137234792653790253955996292340135817,4449840131882399629,50222871035882708113346299201718304569715486898635556477614043,3329954961905749443552173151607518064661848403695124419721802059528191]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 32278881074284097557276861343544129337856385957078240053387838908007534534708052590015435638664366160670324019217009676261234352104787528097568368673469700838572206476823333988041679354471804479215224394216387534223012192727903517326463187857464971954373602620168350797159885860831139883478881780050329796309571704583821605491128017064398594444652742027858221659116001309368183508786354981434375289420738273657463826006774114754061758112644521015679657770878588007440978800728800601325514192808812078125873334779445483895060367862252427010165363479080452259962598238208774745476347039359861702902109432256209340873159514032144404738213411841269593291820493388423909597686922206035441366477147829759797307173119999202465921498035434162445535917964876878490297066954297114065381244339272136216600573937769919940223228841494703621849546019600820854153564669154634879646553374428320198952280731739239692136041338765461148081129679321716673078953812585032705363801986928524771517525840716747146542772166299328695298695502870018300550072663509069857791996102611520320350870476343893291161429673461690841656124937365658597008848206327629995033033336388495390199738399254155462994709494001728354981467353877925265918449182849423867428485422315205898567728535909901713089804647803328900937998586660865031112603145746818890712615296701144056003209220634462475821405341112099556204165424464206254256990337025546347944922692039681090229003122609951288429755395132946176463308209852039420837336168719978483065925624248046575246382271656043378862747586572080903037670954196346152961965811672672773740539550710862618526711367412626818571539572224323689566274538440637689675335791538891749050298908784459912263653359682304424365897966704734876884666112150739189206190086736713314545923951185605625356101224201963046392599147707246992497409440692905917823621189568455380601773210027195002714949568045552604850168441574046110014348428407075541817778066709134068676977029804798529392405483187141702380495319066569137958646953792321987698606004605239504122112190449476650703392654448173614993844996382722422499191983741505771585872647192402668064529529598619470157923635083648768841125408956558100396909478769979988365097488531925892590954264725945646498219502126418020940483936932707132317641398579291965813608539336424336928057255120206236912717418257067440958204786967291918332136274064462418904663064743340236573137727880541991467040299649272848016120514640134779180899333370525182183336978817095088794577694249579860359486826820156990640198482828225900039679974567140771684520708456831780911321382166890278114243148160665155666830016025105306742043147042591761370850857988502435946671013025526974005894315873822431629017487374475732193952)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [36454639629449381001433,3387186512698982193708495616218,2416750342048872217323494324443,1029138175072256157925132499101254870120675,5841967860068536845107952072800487,3114405127674331008090423922740340088298338960077605189884,2416724952245188803117622114557,748379096923478182727912679143726610233736628136458541,91354870229920758198834481302832728742063324674399,4558164037853526368,19797969280835569518417381255985505,25962752060549764298607202233399651,27747505077726246326192145067981156,1143498617029484713418190698875226301651034113960556904,3405119374789261674,30993393858553617006988345959463277,6228810257175895863886594232560509827652536298011170060655,71918864224110711375746000257670646989541924716346761210771836,1023772402453191560001810512641362027468519193067403652,3188933404174858629,15416364615533355892062609932007816,28485177969183144393098,233350577923548302643280268,2565253571358393237405417879951,38872361070713936705207913507909768136058534299449815845155493769277847969,46408074408124424391568101048736890941339315452348,2505885649293406934010556234173,272502124987514570634266953187492837825,295012141268764605510236610,9367720326530410720085438020347851903708923891027580762608,253897882489271230521626847862203333107,90258030078599159354167923605258911505331018021375]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 15995095630476115472249352499869022586398688813874396455186167730473325688502752824257798014846266840517889436534736867410173118176081634129871247652338502796755250053641600903759015071571837707090749113754018693166649156246371726171700427736164937826634198119540974066599652793758372212551457976713931437789006277425073882909709780464776526031861527650870405601180103247584875001157613376034898694535085815596278379748759570827096502606179747151874124852956024082237708219624952289295778211354813259704225277005763255407884015660768606423613351021267952530242867032893456750453757507839640505400497851846459673688711156683715664796797813252515015024685693342689938871412293156438828871010601434398411063806514943756368476999681212051693650013522019939643046749333637469095188789504596432507104854535024412724048079158550157434356905269601405018308321624879473253781001718774038784662905047191679413136878450322105808749957888417730930048715236232253431311231603740610013487466884009377017026951871955140511646913445073085977232294769092719612493983685927379892933301800945335495707719266158623296748177371640969220917142851854354178623731472001948588812006896395591031942976705430322250840169439684937253130395351182683641806700184842472357563274965180299947663365865434038434941367014929948651504117449006565112384369923005319387313832024901311791114911324898463477912975458805029235854359128524869062336239812296453286411773104154858214736524649679893170028248760673664775510419268687293017772244530311626945461667000705850819482817342618657482773874508407384201848818228366685388028591954696037928084727585257133186708978212864736214472726145872590096830099133285705459151111771186553174491955697858812609932564267725314647185878934121971133252730245488357293360107117849176455836896607236233515121496862368494625508987308830959237511373304945259062408442431885356187325886145391494120656756165702136521387080130143095024551011271247485840933751677272962649619757473089181250509932669413370445390017866630840261809839996675112995034927069424503139526251568434265004618167454740207954796568141763591363480520507771153892724411127470114216035666551147322068402450341797500437756789675747010700496477615363528811155137946621766559940880029164662793417841407176546582791191298422217010679310334550639481084989015739890925183446026007200639371783395575284960382038385593670056827153094955420548440146836204039043203483590778400129601944003072919296154639807950852609519677656080811366741346793254422288870625881154361775871180455389765266019210778841521838285250721183276170160704558830528379046737369888507371386984170726496360186903061316047189009975425633001481872679042454766250356988562088113197693420897138620588340561441547320351017197739278554440062872619236990132484208792204166554993280)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6130721561997133272907060667565215431663534742269261921209,125627218636741555763764883692453641147,20690504193756911240968030996020169,2238410805652417500228116134869,19429016110789766908265831775596833138101883347637346248831636672077855916744060124127,1303859199832799400038512180475406393895572507720057879276986314591206027620350938410920786921,27747505077726246326200942503181290,30830530399284500837729454212955115,8511591987089197211827541938724266148431145091540744967131380657913046516313857071914005709798392,37770157796569405095533234974260399260911982821537838322260973070372649983]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 57315761163444481031145665229935730187856453858576067980491041322726873891398294436999736565201001090061561896405278927303186262505306380783503254709668544624017934288028730961444785225713246827863189120131496451384513884223471585048993001371859536741878644114308811987331154039355652301763611283881231168374228707829306038895994204132456501700073538181717066474890493429704643425111851573642678098237111078027576002810884115709436765729600323690354110657712237744473272348911647405957926365946385990177011733242663317510541721350644380858718919561898707607511872783792227495105464115483887356812439907483964639017795198042685155988573885696871446630215506454979841013158922783835337459567840204591864751115401841654846186737740015210665816031630086301966240981254450912398261995589020758539150981779159033249462318435199602523242344627923337759808428665795285294708308983522281225356627336488541788698367752018187545954383529313448843816223711766371236450200386907907432190176788298931448304909387839986783342605857111616402819609599658588413641466352825230523929289442521728285994726732333253777306344575293909249925354120946930484787122746912667850166367621566343506444564579152620907963954517714606140544599664277713891548731442762716272512723317381347486695887572651088541689260732977264799770439122750797495034260572292876601422590238464564314848435608362412836561984892789170737859058886997293053234137635698293646130898414289619733844416827779528705481435924200524643962773241159393119932879895998776601381572205487723069927328047806116199234018898528161156572911949281692075542375903233929351986494723259464998174739763250566744811227341948892398344299488105422935502682790856333815327299763490238104504234326540997105318266730920591275867863969946845097292528973601926063268437354092222110274613732966294985238123639178756122427563950153996888197738377639173509478042628594261764766726485585160057940339406509031815476450093825888130212274544208618757920213122704579481875352680459142996022734452080675756937397793009623840505521043289766313914541057987788171545924319518018894099134573225329266394389790168816628900798246548811718753205792504928757034549351072248454958514747671669650882995699377411472887543452459199541501246059372710666869926287772943096432472210729792472261994457886544437637846258481702725916717802978350115323728624219776149971391805441406083737871157948800999373343269517825967950357203141488292932377739837306549732406720079250643826633676349426066899969454156420469942982734048152557612885265309194103751026217223031654242721401358322199368512812771814483408183018517524878631022587620250893536306046004262723583273338229657040695402503894681771602079716134341512005322882543422264006922587249360545417824266132038583586813)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [11151717557363373803568662268412154347471387818,4323734948028857515,3114405127674331008090423922700724794130872431336231976183,11151717557363373803561406204737272547924131086,4129915469156687636049093803280,2080011867345974157466462842796447872040212,18287308045498117107887414656330710589760060699,85080896432399607639446655659763580189,4594214796112215327,1361291652972512054426426699326010523532577,249905248999749881418699834699969445154,91354870229920758198775034789814785125204442627473,757359659243413287725733337413513374984984315594980757,91354870229920758198775034792619014538558120279517,657517080821219,5122916491296884327742612881164394966493327724590734522044347716353526,6130721561997400892738478776532751731739251916641213758975]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 876012641458691976539232383367542813517819041517595286625254233762840488893326940918441263647236954650748681984453045802335785809358755514808741475973994499071460820280671501130592107709093435762159173862212090142794430977044521870537526633007252846354420157738050258384661652962179552811583610644627311911712409647468371165594820865336054338425235090568914992270316633133434121514863344568153178102676221776610588468128481129955871566566950814284268348511310826084011101739867311538745218074799597108159720145958804423672510258589811502372445783320602134271910136725536555009015083522291224657125317038899044111502543934925192435077924087551109255476785060733506831270070568893093098191311370619981414144647719448440863872273973073673385485283513966854071768985433797838626794626807235168012783070385580831144128124315150630156826192083167283782170494717664774237231623214086731946972626479086823669630987925562590120704152373603814196443423874594204490553019103091180628673727066505907269493540615204845751600079776359437881693994387677228039508869999463689749265304914339861490167843287458114900563151834365358166985627425603896474920770832416820212396624853649937664650392839234717472653690298931285203092439408924731838468656430083669734282829692411523273711079593592260382753774926160702768802921270338508578497242074517554518968498734261383861235218312049641798173452987457391854631005078056109150243672251882205960226618031050436564812793596757506546692519187853635246057916691652064803430150343160169048768201572678509898516389805387074667521749767030093491546190886539996283123422471169853342539304065397591341165961296428409446787900877558279695621333528602452420554955713906667704270685253286098163913258842492151296841133488000223169143681869208630267087415934189243485969991649543443722148315180314593937607680597225343733799608384156342792958038341831823807070032060859345463263943434513411691525404165646614943826524434820343268944331375663032448395214689830870985838370706757473950085422719245926366198477702864997133820790262877788135454685770576423986228108897576913284210536489399621079743888704707929717665389410604022855490202093289933492524929684230154392463714543503449432960757330818818345376042540668723950732261164942496462797687461240874314048779128112666783605556672013911477022830619300100040168778118174259078225970911971767463663622425466254820248094007103692592294197852944177028867266180019352454129104286798912321188249495102603000388215402590781416287807202213919864003969349841746341860081290821479069088607132401744507414878153908986744960240633372545283702917093717810355580628854066971435187033487849299131668129083401938687389799988313271024165399001476060493324765765145854398662064447793844785894798389468204697)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3387146614605051960194824257061,2534746750322791214436010872547017007073013452624150137655623476437612726961389101,4745477212845205175659207943463280641947838735028821634281869312343620,46773717426390892019757148096312840790795466325638,1361293647139083716255054396239143386103457,298640689741153570307325605,2069080970334605964960885904046141680271029,226183371648350845192495309905358414409329884434345493529622912871956917305032,291384773442015392587497161,291384330485970442934992614,5554163730804347777504543664091395483623479435188733822147103316131738,56521567594828795391147129132321124482002978671154275221969120074564653502311008753221431018929847753951228641279]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 70090921326092255259783079627901909701796755438108393888886838593861929941962104285713718205156536128903362527808376911766416235957489495788105978989866479818604053593230232211196717542771517287323555948456559716962484176748692505624161692514207563438378366800836759376834851752736333312249700998448522564861378225009384199688879349651361388336364670163785926407276243633688025866589822681260892433465988525197068249621498136734386666444928446674226613512137854794711554121193712952778396052286449362748850612424756813089575089569087078733405892470104824126391477566753638440932351881986846254349655535365315007329322376457169651610425873200936975942249242521438449158566781570212417038017815381674212700992516377901390041207791823698133045616989404133588494831833086414488869355926600497403261918605309744971512830293032759357114271879703339484078943584709027798575292030382886287932259517570054275325412108646171339454228659608526781461107330173923034775987570017830233431294472462777389345697980977342538018186701601520643814033529488001672129820725921214667865928221180899811365554899335807380745475015824188767049866721758121006511791206888384824508532252324917441701549640222937384987263431453384075123746605605461138565446434346045791598595791633985846136803503929589769150043650543228097225194376184704440868878264494310818897564305319755414523738290259139486399901550674898124220952641373240968925605502485625088653243113676755706393667212691283925796345839004774516703506498733112250982182638681827361462529497219523570069127699359828849409145105474646789097157952666812734996169607388021141860055775989188026004126099842932117723246883292282782713314388229419820856731819815842617658834919007408953339980270064118233526190799738643343646430100397693785626785357453517355313503345686383264980340967660724490519312385554866039538317428774529791211701998919886111850288721903428644726872063339129544961411099670230310895469109360612170321270371934501341048703660138892646990063212903173540649452103563258640220333878239822466651497939279367243809606538558639403331049491986380129182523945548927057343674620837666088763692144268418854446945246213424404950088567539857080032177598186456192909996489949726387301398472522166310741594688041535271408812397903146257820194016147094469573534825841320534700074071798911958288640463005876022972072639307850573005632510835176729303798708088205341648393073799703564642310068458922923392555090717718498421469341668730445937509668655131676883952173071088365457578044649944286676128580158443020035772242155573072048999884005905907323091762406363071597093475535892318324788253192556293288458497861728023876676882701422590733272380979403287489459833657559981134592042598884189375951626194930867306970680954178978217570935510525)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [677998100487372769883351234560740935024921883877263817895382237205,370924477477891714812578612351984733868740250494591482680515046866623523340345,305893801954989170959237178,1099346371967148564908167905341,114741705656808581752764157055650083207239662288987,6130727549405125783158826908856802816978035655388604022940,411425759525963117485678174522641169633929439842813648023213195501,152007945772857442984475133914417482723233639612663,3370399822036444635203220238711365262609535702605209175921868519620924,13818836632459847991107046136119388090092164246102686890528839163636991584756118566582996857438555,1245242880389322186357504486359539926188499116819202400,3370399822036444635203220238711365262609535764261163918090698678223324,2535592586705766489045004108254,4053725705953755615,170160737931887636067191939911926956514,124345927325426391402904068391848445397991115792427584276463814243616277325240848828940799]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 20804250627124586084521985130681464921392659756024701174780428966822854520594400804891070721836533793456893878600299086373141436761684962020063120546051569427239976375374712319434946654857219783411917387741477056514088501588256274196146741587634170139505826146925654620922038999215821296994745434160571663514183934039576129183990751709350129188073591071412342457787223607087527160370632476071431470379318130761850674808659372223060686676473094597647954329991855909987120439234958823850057332182582056481285424257225356385335599226704239114748588513536117232747099190249665705624266341810397705809067326312427670058169492460830438357350234684057644694590156532266540492403758711013924499337978446918490116520597479774314066190383680029397582934610875477111737798336758891128964392971061582298248417472909118011573152054314649473514154948648912556173597659581524818770097106423556536252006159468101268703857813894097513046956762679583313680525786149176421581647544382450683946527306755563103074537189817705493205829062878204995169708030647372940008414670102105460007971968135833483414032667647644048481671860925580248838832163202164311631529350502599810561953741967218273389858156485915175976981037285977634119569721265781441831820016897255879247686068929501363179447223846926168123176393102110210255724673605463687867566862291100615107027172154351599537580122933473793588160030891676051539966267989247626092035544015489009582245967847911314862044143531630054789636714402846062689109537062252629037940572857496460971761693816963395223787782238143723097429997896599763951465604173016804146036733745152675072471387851220299558588318454483754539229626289511688736662769477195370523142712648167573449600974534410711667002885132248119730881261460371048190687615430485135769190566452971907764065771223392516950170740661011823795350527793999482540802978155535200155821177974785517939925022207207929228403068649828715625492882060538895274489286965481180711874843057584731247889624263485668490498938203391595289574883892434280077032274242605065435740932671460616022930080790012513558988358925674688957959136305763493935226144382443926896674484766075423167090619092157401246798264530853679169289769300434773791531875612010666326607540233533437848226633924311888651667844894682397105887964777744753173464877633099883920585946201578513636600019690763231848389078201865716301178358546813385593149004365407354342319878920716811601772600395315028404546306807957953880433151690228181960223171120741845964345085270561045749382619672539695835392727286420550732781663985370322873374345613538699719500891299605390499498533837885528381061521410648023789857089435189956324692405668218049052904519901287314016711918002293958487257723126272071221765841437904682813238003703917584125)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [27610342307010958019054329335839269665251708556294338588124567215946678789,2535592586705766442865514824198,748379827808242878164422625998101667469508352795099663,82763440000899996323651273750090446170034409652977509533893136,16771597827093312231742960391860971021061866003,3367337155239384912206964081172,3783299521305176830842949812757,419653884987943421265021072914525867697013595645174428297349186086,57422930892181766870004894852192854786545269764907956364379409017009840299551395493156984457290085199274793648702,25962752021863695313052503131996735,3070273862641348312204681232961,6130721561997133240225994520681103045733892898549873132100,763345969949920656772557909606326208389415647732974152,25475964287855740921818967542940235,2416720115655295506219149476429,289508385588785216095624831528859124633247410328080297548948659992147634078289,25962128096456822802567501311918674,20771415987368700346638795004625494,30019224103154753232419264168444504,230707163092807980624846906483403149814151071356168503721595790109427688194670,419653884987943421265021072910536804218477967406835508474612236913,41634771768466501998313450413884300646685247735378052291876601823293784714,101211357835,3367348040441701879318389080718,20041437438741191216707598042776210,3109852876785534289526578070164,16771505347388952688780022753581781743887467159,113023042200,696982703574168051256404607313320021738140,5709671416650163590299706490205537757142368930,237952014833262274298182202184164393716,748379827808242878164422626018657391602304501654635393,25962752079892577412450065658692482,50222871035888554610522906216725089573786496138699987312329661,298630506003372623554266047,113022518208,3152887019799790529,16994077184107133940060226876098524341631665102,560003725054917554716699823629480606707492675117327214976151533007972767723794298762507610813828553130979,851170540937212400517553758600594194451802793665798387587766921006258625347057251808868176186559630853119]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 17414016536185968598338535012466007232340810233278083442352264774996759805559178712973242472978921025347136669608383748911692105445240832712311648670686014543720087761322864623230971026122595715265589345582576789728974785620646042289761025689257170435383702628732239073330093688805089487171605976585270552560539308971715697186934590003652435075967456920602257149517199705299813040172198789638145335761005881724944219910775386863476176724997705349676413375631020823476175209973939706650658359756350836135764316463834870433156415346369408858406999770878948456087169271196680327756263567223340916924805139318584524711648447413799354987211721554287029307250295182119179302689249241617079360179202894302333778475831542183724959747024495704356301320384846971546833442217276060601715147673765899556425682363396586228317911793777187771295684572539135660919731951465003306353788866151371747142447216885751859864477697773981772126697527832543667442116737394445047687032784473008756090140620476661715968693381679371413644603261599356023054242440945411442898853447435596483666774847697029340384719419145040585164957488907385157209970870458417864593777621363976683841829862341554163248109140004367851717560575317484270550551116816892733805907584097456858214191920988932292419314047578449907331793294356145408309449878049158412718167268236330581970637539312421397863255444730337354226694272479401817589348069154671869338004670035706622138172685003569506409919694481682528832225692414008769075357728782010004104495643969755259721782318862781670432088861443105958495074328528795923579856951827173156439567878158200530861589942056539179636283118981515926716009243509291179641504049587535523583760242701915653269868058907209971372217276977153642718046047943744863220063573652714983648597180543533031256018715018438841688432903288322969721868552493290836365587174305368925138965897611247736438540491313050151238872877909953825431721902697447600345830020713385082262582312695522065859142891039373801064511323931881541742143089580975237505003108069073556405383791031376939473926414202295802118465427581260804809321637392259562829520732914090670085559530611416513211213950778047630810362393180038523973607646807724319255655991343872497407176428057636696059455007079023691251235150307712695471829046866857407922543049448223894005442650956184838721823355978365282313440581757637234695132169918456845799287983892900281976892687664267313840567439869077412697504106814821555908802956452342124002012091892593364356609361878533170372089373454878939487414099695898940403493078697710335796744779261778576250816592390810305661414355458427244521180114194086276338745937462062206632454215467715137302136371430458059049130398353424002064386906786652380274275771723257890608698470908447328433531022989369647594282638163392890895448200383462433626088)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [16949894952824680943031769307264198510180746376,696982703574227486887171118535298458207372,16815458861065705349108223685051515636670186651,11151717557362886946477366836995191555411821832,50222871035880515503931358412425447962538514632226105751913843,50222871035880515503931362401488817455461211574337121352828346,50222871035880515503931358412425477694860565028454539529438699,75532218801734540083712444335934596596859280272565704922383867,3853587659724824856164606201822049632465429403592211397919143171832613374171099658233506974898658604998772482556858877439]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 491598909793334130893494365207831867005158553595363417601016114708999672604850488289888878623128657824426492040400927130622473210410415956834716600272904088753651806124127018813860297587306196503060153658875321904643640161610068994189163096601556999232786959813774150968156966978605541205370668161202689803610808494146504003676189881507841456448314605149300529547240951798885109078147338370519155515436355840125607641355264602628164563938378177688881985477994945533255703036871967702563655603480801888467210444766609352491971081555848866397760725705024765852304518256227718106850243984196694012294258740601361670616469043094823464111054456650450738347702282490150023256835082994005993055485842725546965876971617272001946448284106252603300130473642229463732930357177144278507227186191777448589770427955412024248128755933523077200510308105210977781511470258396056297232092527723673100897523023755188786078846407380728088548642872684236442908836349362375684185002098434594553253153700603242705458756211781573898570088147331873197016333920138311975067367482809869725631793917850642061374176850550899330005208939500311978326152279640601561185544219854368593626716275038546298216911473702999595780372808756611755575215847899070991480137319227337415095467438836554669757512495880074708485601685308952803091857054372415392872796606839295155604883679500722131072094694390160143049784866323716249152141446874664441602975336110366713575585212772691638006960822493626953957403772317441208601311158027466677190995388057734773657215631848782974281881647561659003709721364783660948827294185930624592805596056160860688696824313511244581794642410197152522603205866516088167465281940929437827879598676000526269069779246038243106893385217935885867464974781756423290410068101077260930766218368279853694630139825164265962023175426056193622233471115317219617894858389694201776138519318360217381959303322459707300184565246426831619976499497523205345078005419641904522368930458107891375487673542375636146746009102669410362154323394310260772779747822695101574778862460012282578927375138704852122335589264164636575000484437254894902427707935193160189006092032265777542491352942393925753981524845336121463367260312438660965359031651546546824500829953152826898368268326324649204306372051277716028069454612505700615687857186856009299088609814108914694575234927891338835457855995953212676183990868480912809615111756759424287462266228016427837865938998276877117581974211954847947087278211769838051077433268139928527298392523178446927185854652866051906592578196273898283105306710828235388812702280647257179624855678814261666163502239183400567729985974064450478575357846057050303885072924676392402181665183260610413999933007098290996759312080882740732599343693)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [19554471412359263558652876796741176,696982703574168051256699809261694903010873,2535592580064073812629827602058,748379096923478178738524890131137489714302340629677882,63581030906201957013452664874280451804993821263704,63078448958727365448262238120290695387798985322475180902729724,138854074840264428710845078070555440805310652893183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 24857718421189045523216878375897442101784674388701058155891087178764920868308595581618601514210713681351638278335769392653090938478335483384881092381858316273328403907859433188346227153552941792665403001724978927316850886544924469844463844066609745602927680304718714578996245223405405905628330512889777222345026645236647038488365898433786876460686800708785165314653505872727455678687242944080912236501026355736912444974182400574998522737375571397100431754441135479785201196319437586452867240916712313542965353938163384002321835143869885925800330817559688284285988044892497555097614724263752713295829535092950479427918577196908075497392858405015993136897199068208113392928055737972540223024091250909367067926743556266814313129893368984830538738666192998704501062436192917857630898547199658304831748211799058398339269558874552414964999786666851523661885665326722934507261778576837857946092451597117305961821790343507574165168222823798078811849431752963024887007421119308000650417748913384778662441622792365064377834335019828012028748403243386785697120609198232085332313320643214381189556607536731562918125964374161344736114318794872215022710276843392640208391878251389603245339696597281329206747006736427488263948151736475170864735976763416892876803593752801717471460053323212910079221520965019960828877058867596553011501655749399915995909364151283990084293591939913149674381940650329948473168909807488515105173983351072843858929299538235679685405885770794801337315514506616642882456699151068580225734966133683738932711898422129794659996549920520064189537779598277529190534522544088014026054185568863837535871176478802195372139958940739790802555867429975259974663052603954776993940519153075060742922444837516137176646229364741374992295048933640439133717257184825233339692277208849819835552205844332072866494851554554622599995623354071403776603769678305638623665002089020712383724028101786239293555295871120185870387618048942071997841576117810669223350793130347351106684297188150859553744670194083493993104089997799819052344447522027087335219486129273654095255856168913367233959155934520252570454928752693865697609464509905715292136078682575179077543325689069755040247947150870250032113861073465145998771079210340897873990671855623978217213365607089646945035295299411153917801246305148875606539234850107382423070311872478135350656404812921445688750180404758155869568292605386616924113436874039131909864076279664986828990456719290770056792430541211192975115965999353612816740083486405889734692256727246049455626664813309118658406168715712797915205055272259296621865430554641310015977053566032485583555854838591720110226033239022779744945525865711543759565722744956324764782141043991299963458302584230296621225400814331811273260577501195605772489)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3070233963514508496958359455807,3763492480381408725488492267584,91354870229916769865542589127336119349890420197647,50825546377239972589672478774443399017308495225036375986194736,1065680231598922223085640093042479352474202607291746611,50825546371252565623187076896917077946869571438481801534392632,91354959449248398213430496340167976454154348022151,748379096923478178738524890131137489714306720959449492,50825546371252565623187079555535358507719726656983881972599216,46162330856871561765558373765818742566715910465118158208267590098694588850,6253339166392069955395763373589570745750726607141082909113,20771713134086476969771711251564987,8544979008233471465925572488570899420752457238397855482505364187142293613178533048915266378844629,1043088257840999934804373695212876710841341384838107437747339660735301058297016675340312299994,573443834146394916854679878251313442767992203122911059699094452624427071271543646132275979488642523384319]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 707529152419971880196667973996059696671682148711396118255470077071801181068638161993481945395364540683724618441755310465045282918852958264541287603907632445264664498902849336693026037306822344511058852249711086098510918731753034084374818945337471789631606972949119126872071013293219276316829368765221730095456477102535441824065039666691176180299455286517852265257314792204599918809384591469968121550154094127436680384968474666893787660720229531442129769502634492233171192190288668954364539445963102490517242100371658994105937109844714070196961468101892928047714529717649144814838568869634303931132794302494831841128065214168403775576067006775691238222799569125441431132788473685897273351753008450615338107107868328356550894073079491776222966075225357464000368280301383410815244378039264390611531701009651142337790573582944149460084508818909587322274522242059349814655146249839310889572543999558885720793948410407423023027153312096017896595347814966158818374896447229881402535676451793855723181514275143761883051823288061581299201675249938412945437220858198196611047949020306904868369050502948022554035485863521469070377707649570056005330043021754598382385052443322354475120609842934143705973680607989479562751150364827125955353740721868974073763067993698095632908807223387285980063442904416766383001227143082019270125497115448446917099303543825000440337459658741108662441288368501641659235917020089730726316033602888939510690916947254748758146848070574439622353534773452676758689764059708189782441622602132849819288488947964164114246486479713258917578682283424161458310367183902937399786728168605328015073183331141099549182932468808744201393073238032186225336091740795345033592282457002417904672046460063129306548534922616819494797820474517686668447294730625429672950703454604478517110162293085546741200237417148171578359522100430302747896592611250048951494873753048216768795337765721511992258460746187978969377953490278576994802167072401385468513006338006748145583656780394683869013936354291710812276935261583279242181365415727519111508782122797497847058999733410406308558226759948096600721060706623627213939560219103059611121394886012306391881582509396275582133576197821279182259764810435402891315846271838832421946427675173214089245953076251624820479538250665799072188975623747280152728826671372965480447262998321550991997269632602960744347428796994218394027440115617387845544972701388840146246066877112438019036219437096134745866936826508635765240137645917978929220530267780803910038723397583056819313472150174809040122365501581677067796290528708001329401547698115467225032883739366572011467401206856605052109949331489581600708584599621303269853889853052218647717798832148793654854923609950212823505700231952530899182683133)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [11151717557362886946477366836833022381576047477,92451130278736973355834819147952606819183901690781,33207742581858219576223,1875131692854802870069365820126341661438026607250872437614217259673983041853344767]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3783096912151732512661677151225658524877961257478636872153036011869027059033818915216238512494354076702398527926097612786031537772567118380779671752873056282291849992541191267473618517385417461331648589665917290078521132138863105801245160882012968941162351920885967956190067508649754875707057444948285216489483251945640121489715236534501690368014365659538506549067215106337528889421627617804341861863018090935219270056611707813385910628636205704144783341704681697588262006032915833046147763025201439562573634655125552292436632727328966009103478192881530311907701917828055160759113554012325030827786472217676325508136900404045663260553246500005444016858638194048532739583100538905144449286377785744341620927699754031258179044915881181498825128059350035735483625859180181972237892207393288285837347844652868829076167001330261210848695236190318091294973636532173223556795641979860669263657437599785244367944890645185949319958353357844910335103181247512560297374588225209000461355015384801979266661743268789402945193946166733882931313033517273193313860380683648221202848248967741394651734298008803392005483540686369999455951750580844401731379985820430972231578633558108430144213459962402881117556409837848363134123781734296854751195625845812784113704238552782333716200158484051116999551010652039844029510952223008855223050388910966485100841537052603628800355415939413807264500061665079261483369001974859600710861651010261342810970857750846830469866786211603252934856152497215938599924653262096355576444501805927333774516182181076649069017686528898639689339398421975954998606440456565105000272081254392651245897305976826003715889957844693642305235904973051346500506823989071463277283649257151625993633242057059089735156046581776479111178789540715807421246734287966802445540557860818056427937092701387190962540837606377167233730207908462671936166284167367323132809934410569818626513764059573570861367895538262133703491983756194484002760194936171763166771428522359296310268242689264556896895288992185557300037863057795723214822094105376469280161508302249309813935595745193002004715309615419536541564370627393071738443630817294307247440714105270932717048154856473799247299322514946109581152941713815628893615858562368665460042210487349314768939805126603275033890122307037517601273681903179650771709234492843534160583068187690780869334572776911950815476476929122881699374746918690268954137816171119309215331957181203602508989558585264864807977601477368247708655985210562545655695126411123076516710739668257983111747669068475082566834879981692603545689907221980192933752289472345664081163374293967761969528734440957019851973249632368218457911943246122548147997778780512926619343026203703389653835207093595411560)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [25151356648454109460826506562882789,1099418915043443793822948609254,25962128096456822802563098969951464,25475964356764069755843485191032041,2535607094258377719380438404331,35569520432581857266925,103894142190,166173540910525425471028154011836108015,2525628602831737796346843483379,166173297343346815993888307059346787573,2535592586705838553247386488059,42186844066464225896618658334668616699333115881812424189998474647043722498,50222797398271418630447690282475359412373056004886542117653768,30992789678531565876379086517947658,99601337613,295010370038993982719675662,229723062631012060769275153,748377999816017395815782464336667679344677240648125720,766340952314025494062124350366822942811317921960840473,93547479530520690193130413863137548191768281500954,91354736305666186012668757853597128826253469175067,93547256517624186529346536103791966416455778061596,93547256517624186529346528847137905652304977743133,748378000529717475388406052383739326841189427381423390,748378000529717475389055168733727132974373355868802336,91354736305666185931489587328980580579862252244257,1361291651836697116621933263671355508411683,91354736305666186012668757852268512862197318831396,11151701215170185274105279231795880133943512357,91354736283882795426938254586063693705463560031526,91354736283882795426938254586062576812755972148519,766339125392377331396108808804497291231482003001593128,91354736283882795426938254586063693709862680284457,6253330186560500964187440253427092765925429382642176511277,6130727548308865734357898441656013893921158154209554222382,1355845140690974540594698501302446861045041,1862194608564346372147537093860866489568569,748378000262075857258182946870932280398009846910831931,309517775202462680950525244,20771574467876229206003297687883072,160191365525838453668683377124073622851,169496124072522344049376725302693580107,309520579431865049446632781,3723874771756449871246980304207,11419370053896082270756466032342572712672021843,748378000529712027547465327909661008046796755913297237,19798018802064361204399836962639192,113277127121055538793767369857340445254305074105695,748379827674422082724871897713360875088304067428633952,748378000529717472065336062910565917968162160301985121,6130712578146925422659034700766677241020784916060735786339,748378000529717466747774834661853383938425375206034788,309518217924302857793490277,345594626592512786757273319856103064801820141931588974179095648899696120450412,3783299521305122776637540650351,748377999637567860802498025762662122387741880146873714,748377999637567860802498025762662417787848638632447348,748377999637567860137478320242502156993730659726544246,766339125169304540543406497109528254635162331837517178,3909388382436478332,3909388385120832895,3909460959330717057,3404862069740555652,3981454775251783046,3909566506004532615,3909460952888266121,3909557724138589578,3332927624226426253,3333000207026245007,3333035391398333841,3404862071351430548,3404848875600498071,3332927621542071706,93547256490393620671802550916690460770882564017567,3332804476239760800,3333035376365948322,3333035373681593764,3333000191993859494,3333000189309504936,2756530640375401898,295005056800169633320160683,91354736283886784814786695550624919355037650144684,93547256490384315913572779679318574098041611636141,91354736360111364719969369016656953161320144457134,766339125169304540543893482944171248762530881236258223,2535567196016494986795332619698,310712679785004512639503799,3981597725988638136,3405049010607508921,22433925260088940875195,2684330109825863102,3441027209422130624,4629977526081441219,4017487967631134150,93547256490386974531823627549941434481319349996999,4305718348078337482,4305718350764527053,4017487970317323728,4017487970315488723,4629977519638990294,4629977526082489817,309513052187373504032689626,93547256490397608355789906876924664937801592753627,91354736392781130562630309379763775858047631117789,393664356240862,3441027207812304353,3441027207811517924,3441027209423048165,3440877673156922856,3441027207812042219,4233759698275749356,3080783218087513582,302259497161586142177218031,267204780931648221076180466,39192743411,1361291651187580755753499822223367209635317,499217473883639,3080783214866222586,3008725622975843836,3008725635861007871]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 30930370028957362982204831576361829940825842476689683231268392140332131672737776493025898186722812718774556069924272669550275970083494526700857353786411705628906674332932849110581150315286776275493373503902414274139083017935010690833431578342296862430594473752423224423462670511558334615340288224471567801009244207471263307332493609562999449705633923814624435448655319882826398774605743928726819160830668282920173294661547923256599234966430379622646286353035890581325077446457979504926817365225182369976360280052084532397453458505373043906002478151326911609728241937998033204188750715507275016303570575421664010091649475586609014883199158420910033103583081725169723990222457610393193850813164201655801376471452891234321265517843521875035711289856624956874957314192538273270249528801580712434092641140783897820668785135831009013572546109720484841773598372390159435266059093167234460179864804975562259179561079503317916528646759199935064923095513317538391284901313327069605214146576523773746037070401050545411066090592442133138379084803998138657465817082678006564460190405560774558218438263657644823310248466652758151009841799635397432479766965803892195647485398193023853737620531976446184758156203544162936483907222866158335830332002547999099929599597622841714671509396852831882790056371934919276258145139063318693725346587547058442321471037843748273006471292375463175161608571505231124275528586388213933470991711123497078056258511793538037928038089604203209738979186780280247435600014651619001698655606883560429231281196352669894417381738695331561153896173370914004071390201516184980735341989317288790145763339208692587137767392958374928099028068186446614193228671682432448671350678130716795641692056715277905294626511046703377970897277610419202886911205000647464703482006488167270220215108987345401550328523794307893990494481407952609260272744445188798858257455141137783296377712640574243294476984713483303866672707064355701210527305022794799743986202517566305714249228788127821753915313312900793855206336910722021725085161773553849054680181931821707128064563742335482480341338658290007212287760463752239755526975744728749584160506852615687801361695271365710926500385024490854556607981545082219914158272288380420752076390314415709940105151145898243205390018195617668134846220522756256002076309906179568495734401763406833307294213033980654884272388045130892284006255595717146536767610964966124110659902266053031493315615235898609444565118283322547135031088114180066090551339954586486360005193606953191867941872245418491567583741238367950679056830803579203044235274392337269758587418181769055198615072053676242615262295545480109809105274753532930535077616013822577537636742670745802744027959168872059835666648110839868812742581823797407500843785110984736257081472764043154214959452726099552068627710521241180242444113099003034619996598148134019954358802062402608858612627832364428468336280923492033355467063108330989060986779409326192192601393179803961615028361216614990276624685663950708568563965541558217215941274264006350992305969532716081159754332975290673789919728838724239152116703041180808724381571582334661026044262981709843695809479082616083050697143861929966352236117892770435221950590594301622419987743148590486795533222363577452541)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3008725635860745729,22433961288886496775683,295010370147111172987047428,748377999816017395815376697291466852562135109491904005,766339125169337210309736143884534355585227608722918918,93547256490397608680387712876382048351134651403783,91354736305666186012619225743587262266839058238984,268414002115584923433717257,309517775202462693835427338,93547256490393620671861997429708044062397793193483,93547256490393620671802550919642264139041584336396,4629964329795472911,3909460959331110417,3909566512447376915,2900529283440004630,3909388385120898585,3441027206738300443,3441027204590292510,3440890865148448289,3188689286016159268,3188794839132425767,3441027209422655018,3729294964137348652,3188794843964329519,4305718350762692144,35272498801250775027249,4233759721898069555,287752387290181791840161332,287752387182086604690247221,287750321146750349220466230,287752387290181798282612279,4305931677227503160,4630226034770267705,4630226047117839930,4305958048055643707,4305958048057806397,4305687561752759872,4305958044297547330,4305896475404488260,4305896471648226886,4305958044299382344,4305861302038253129,4305896475406650955,4305896471646391885,4305953672291438158,4305953663701503567,194659489946288528196292179,194659490793035626886123094,309517775202445088764481111,309520136601859309996363352,309520136673969689182359129,309517479982482315373727322,24795432666130881695325,30845982844473566056031,748378000529717466747774923821341801502861216823529056,748378000529717472065336062921449644545603385431838305,194659490792965258141945444,3405110588628553317,2900654627765571175,2900654636355505769,2900637035579526763,2900637044169461357,3405075401034059374,3441165773926583919,2900458905568956018,2900529274313133685,2900637044170575479,2900654636356619897,4017564950893383290,3405128185109565051,3441165778221551228,3188794843964264062,3188920188289830528,3188867424616599170,3188920201175387780,3188867424617254534,3441139388331282055,4630221632965201544,4630212836872179337,3188867424616664714,3188924613985259147,29517979400753062629005,2792359320372530832,4017551756753850001,230923574609438721526714006,230923574609438719379230363,4197796888599613085,3909566506004598431,3909566512447049377,3765451322224037539,4197796886451736229,4197854083873394342,3693384928871468712,3603312936592527018,91354736305666185525722542128153798037731096022699,228505427822304281140055728,34535385497884392083123,214004665090040764055342774,3711282790689394359,2594383459725004473,309521907705524752689811130,309520136673969680592424635,309520136673916904034291388,309519841453954130643537597,287759176700890805498826430,295012731618552189046378175,267204780931709793727336130,3675247370293923524,3675377153470549701,229720405633275511835414216,748377999637567860802497966327033126854113134892437194,91354736305666186012619214859565284718855442812619,285332469507516692287606476,3441165780369034957,3404862069740031696,3404862071350644435,3404862067592548054,3404994014357376727,3404848875601022682,3404835679313481437,3404862069740555999,3404994012746764002,3404994011135364835,3404862071351168742,3332927624226492136,3333000207026638570,4197832090420268779,4630116081994845932,4630177654647836397,3675377153470025454,262366420385347144805699313,262366420385347147490119412,262366420385294368247566071,3909460959330782969,3909335605878345468,3981659301863247613,3909460952888332031,3981659314748149504,310712384565024142766690053,310712679784986916157443850,230914424916282972291714831,4629964329794424593,4269685155697151763,4197618765568102166,4197618765568036633,4629977527156756252,4629946733313412895,4629977523935006498,4629977523933957925,4629977526083014440,393669996269353,11151701206528661551132670100607610494832496427,4197618762883682094,11151701219156976756183912530607039362023182130,3440890867295932212,230923574609438721527238457,3440890867296456508,3441027209422917437,3440868874915893056,3440890868370460482,3440877673156398917,3441027206737776455,2900637044169396041,3981454775249948491,265987294922175630145376076,3981393199377567566,3008628865952599889,499217473949522,499205662723924,4197601170697637719,4269898481625091928,3981632903652069210,4017696907860135771,3981632896135483229,4017421996933468000,4017666091199188834,4017666099254087524,4017666099252252518,4017666099254415208,4017564948745899881,4017666091201023851,4017666088514834285,4017551754606366574,4630212839019925359,310712679785004508343488372,4630212847609859957,4629973125888495480,4629973128036503419,3711280565896335229,2756535038958849919,2756535047549570945,4630212845462114178,3765464516363571076,3765460118317059974,3765464525222465415,3765460127175954312,3765328176921726858,4305962468384460683,4269924875272474508,4197726519855042446,4197726519855435664,4197726517707624338,4197726517707558804,3044800624179498902,4305962474826911639,4630221647997587352,281709233787411592048201627,3711405951026450332,3711405951025926045,3603317335175974815,2720363305428275106,1361291651187580755753499822223367209635747,4305878894226132900,4089706112112349093,4197792503169240998,4269658764196859817,3404994014357114796,3404994011135889327,4269929247278518193,516831403265970,516831404707763,516831403200436,4269929250499743670,4269929250501971896,4269929247280353210,2535581701945684806197514227644,2612397857966018494,2612402256549466048,3693270590666723265,3729299388222099394,4269863276580851652,4269863279804305350,4269863276582686664,499223112536009,3441117392730279882,748377999637567860802497827653564602220547042045808591,30506952683683298844723240940556241,32911261507815740493779,25476301080086993326602535302844372,32026574447594496020438,3109936302112919674937719312343,25476598186909184560250471853772761,25476598186909184488190675033968602,11419255707056040893447286419326240565765132252,25152079633250167951996918132887518,50222797458137449055716949816858845824033405758735691265232866,273242325795597270055014372,42186924956182477437340392939457675524216813129513694768669983177247969255,766339125169228311974600451829740655377046809563779050,421299389471627018575677967757688311365339310424493536769433554927,6277850113386318331709219668372524867577188088459449487347,91354736283882795426938254586062378630179621654520,3404994012746764283,30993413601521029469472809687666685,282921554708838234358566911]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 503100670467678509977625171233635722226384417009859985513044062647725169958756405523987597469395617519025313493000540969025844587765884228170638257843991535165778295857067104854899030886644547512865367829579202475113622971636598973632550805220474231134907197498120619349262176694469768277444223093186881575611381323758669466101197888162590815358256674227195832301629832755244002548739394134264099497580153140190891292315372072775828816036194959113283807735334143878086778611378332887752898778526729083271747328704401090928091730894890595195099767913456836069623001512347032850181857023433002598468834837741241817517729868812948888660386962018000454731485742955072893214179201769367764760607310993740748393254562997979538499479933428574081700755833701830653182327456880485709151480787507337216944970319183241107000755315004313351403574789050104718530571040105107613302999871628962967688209706997115229970364652174024302410024763994988257481357744988187796711333176321633139547786181886502550688128394601883609490681342375246824771423571903923394639569002343762820613771676403970447028544544259315360787818095373732578782632676099420515320467983936562102984559739596727920021347632369378620327652907323666840818033777107351006894510744250392097561192950563833985237524984053915767285613963847108204053889806229007105785472953033194949329152864414576587793897559021348778711785725348692728912451851726282325325004166482989142269639769699122244603701759127335363745095542891048082417922435842319550584874861741076169557814108722358090413289128839836140002711629380155689077417636529506300748674303424680956338885657095771238538805805051927350035722338225595538447169185144360560479366790108239423248368913997936869584562769359280430408327383291130568675882454987808794601537320463913932160903238411323291687574259817149453166758645716210883219900138296309254344429112973286184942584844453617644428020518702329321522179808907227639053871966208664500581229706193474034090689005450773128381859199447940144373075837203646342399845631443399194946725890662478008640051042082856062981915008682004206346925616086701204212064510578562671309617783578813289350312382151950193916978333119852936536340844483320419609044723356796160573601652275360470638757787953432305703793888047506083822474482380630174575621312451996426110033370161728374430184904847742303650005825939872270536075546692655253674243389196879243609205320801114861239793895288653521845572748726593687222056723899206085714799152896338146706029597985622541100051433736639502028652241515774836671956275375228751199041618677523129516047238407406427459390910737264883586099018798904679446218817658721327856934769623936053073126731808757550618502959464993281544986731464993312716258012866435833211303092243058324369153477450017838920972894678988605604964655598380956545113488518539935870483286183824115951715024855360847663822253615688876840259792969241741877675551613920344039394486792152484232923333508066777248459230608096949705019102812259356154858261442781753337305027537355692081757886416482298221199999150389507823901371663007438847029006309969793884563592946884233109474401344380336942412861995349302300983895852267120007737400607096254697296237762316894614503658081420556888257973977150629266746023019110580730411973718597511024207686207526173128891259067338495938227327530679712869240224405490850148358746143740954313037789226771217017347438644129803153250944285699831113374939112801289159069993258661132845747346412550310572176082139125010308730282629964341237597874504430635397919704654731920830943369668134917091021549479266854690556049840636443185048502519755361691198744195793508256185818016133217189074273017113291462036126849669646167581437006026436080550220940598982027999829217252795106613852814581280685036030)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [93547256490397608355789906876924664937801592754177,51428148128867662262956617006529896498134633521104676005236742,3404862071351431176,32026574447600938799114,6277850113386318331695926901428871294608440233704919027725,32026574447600938471439,282921259560937452515381265,6130712573030955910232927522924095559855510635796344590357,93547256490397608355789906876924664937801592754199,25476598182064921902456563477434393,5149761238582058825269736190015716818115187520927984671986715822018587,27586226269962689858565979924746269,233961733657476848923948129604219097119,190097696554569052744184814922351071265,166171187616172941526735298587947618341,3404994011135365160,22433925260088940875818,766339125169228311974600451829740655377081998767706158,748377999637567860802498025745734503428866642241605682,748377999637567860802498025762663155657611587014512692,766339125169228311974600451845459348101883902725607478,29517817290944800510008,3404862069740032059,748377999637567860135855450151457098259232858167726144,50222797398269590816628142267794270056922759618120871840567365,748377999637567860137478181569033632288142170099699788,91354736305666186012619214859565284718855442813006,2535523666421118062492677787730,91354736392787776702609232746808274369150858186835,50222797398269590861365770870282562621871144996153074046881877,748377999637600541202002195595215815148908697817337948,18376625373795758843743072913312354685219164271,2535585328722621186348775067762,20771326846014315668791144641122419,2535603467923658741049421615222,17607013427296508956954656413601914,42186844066464225896606683885486323999968455973134603307856943447457550460,29517817290953390510206,3404862071351431297,34387469458657462341764,237950715709142713034498805983782064262,81122975822927058014492321048814760254728399900815,2535588959633159713592530456720,766339125169228311974600253737568686421849364875595928,229723061964424339798053017,206045836355585378224356339145839988890,6130712579608070204496660944625850099595614755283097243806,748378000529641238178968611116279618840480492235149474,1862171343747461118648444225442476274471077,20771524949057024117163172409036966,158859540529910643021247144022458847399,158852969029199059879975741917513633961,11419282936956148545323266902971534709932052653,748378000529684799640550543439410260389674364654211246,309520136673901510871503023,19797929663123696977594531801911474,113276769737390194680819037449463203127264531697844,29517817290953391624374,137392573159365415312520490496597586887562333540539,42186844066464225896606677308728956010904918398457264951239798799631798461,1301394643043727155786519339361888696783040,5442024358653394169480794048155268032884625605,1852894180543290125464033564604528366022393241728748088756798728053258355501322444,3763566225299181200210796925134,4179203158564733896331082587100630256531232128939793016776849425518800,166173297264108978973563648491696836818,19428586286030726546091284047822441100426313402363633184906029639023828853332250644693,25962752079892577376419072032886998,4089589551531872472,2052664329748755115206653801986368585322721,3763566225299181200211601445092,5575828793952338749215623386406777285230940398,115168235759,3119722547176363657377157435633,1393952112677739308835643495182450819911924,170160169955019124936543673270366163193,91354736305666185525633380220113652773015158149370,11151701206528661551115742482495664880722006354,34978954355660457267540,2347403937116210759795710054755,11151701219158356039290514490345234881358483813,25475320552990240451914939197477240,206049730578229280672846980363557884330,2367208559893173670125339955630,1361291651187580755751433408507770515902937,2357306246882693846941050032603,309520136601788924071301596,85080896363045942512174709269613957600,3723878398533872699535383089634,766339125169228311974681630985756833582075174794711523,91354736283886784814697533642584774103515851805156,344690000895308406973973772731274182012926685757690639476928315247829626474989,4139814153767620153341456896494,11151701206528661551131461174787912289888981488,5068891272813791908413781369836182824671564733828193365459466275738104,91354736283882795426740167254815981853100803248633,154865366161579200798224777933210767868,262367748839148635733119485,31073909402544640094464521235321343]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1112312002621011622387112750062179857160711867174033920462896925284135091255727818057445682999716962901463051202625125961251068055078694076310465685155272346250846971555837840028275026887444625317337027018732368296368517721025952771530809701919891532302565462556876944173370240325428845434045941528965862087208318870814256123468422718866762162542015608923771891564776212434327991372934602852709484914274927093061868114729768257846556157737809826427346958416489558320375855585572077393716119738048843167301780771388321146927769566992798261888444162977277366848932871404917077530798153896061857451467375223597662423617589660115709810415780112380883092496966459120124372827388960620510839184905426401574252595075652699849594271901773365477563640084615752367560635744299771415541525960241298067030519286572525612745613939494647714612006730161322730991354641874916076763758439569926846061490300731295833178409266677901805191822744833792979708573886053255705564281907141876643175960814731859491281942356424875101993383231674047562317655947501321359965796656509625817774358832459647535974312868897668333329706640436726546220805714284022130445381584639666665651973709870179071096111032201839463471647779976494827732503994368782032878886108010054360256917322183988195643757821698067088764684898286638250814710024273737636912817913991550752233530768117968455887955629289201626573131633067297206279885843095118793652830022959462910202407770174356472550031758067835530514559667867178987353381911099772342271754519590540815759838899194996243963290101918525591075518438284948677908202722512122741480735061389815099499033390906536454845390583047644821298633581425918088795793835936430487059683260686168272772363280465047152657856745955387685864262532772107132111845870712112189215361623027017240460009084802012026718812166308802765866897729693565945404489897172754895340790562358890864610460438625738631647136723923164806983923368722811562912105188559535022787386104796280670643842482013560173157432618688339734202134245783193122921055608364958991872548154286513716043016216742270853334905524479529700989368295835739777527722927200411793754446237245564071631753678693970334943745104310751469557081821758195345342686882109172204347170433780367464328081320385678236700493609356839066670424690593617543620134025692061176107002331726597068187536111159468809074249871442725439524549216896746098266797193622054937485979320708681399685454505563475486773505745990383545417638773833333064894530796530290218055052847724847825621558202526740477126670643187049597314429130017203408087323413531913319432299318399535430939627670087503429529374919879886840162325047275814578527437526172572089957112334618754148674928398407877907328553902548213208942448544029014350796581284024839083550041071493102596659801366525536115156974868590099157106595050122959818963781007498664767477046889040063062008044193950769024662685416469023856452809592505321235504411697378602876611254162616509609731789942146614727713747355059820733104440749450774787234457396456706651464425982922277338747526896687606004781923785845456866272252133331228928434590781874707406626571183159543895412636762311794446910773053790287398784865198)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2535486183817751905401205379591,34387469458659610219017,15543204031986375857479512778768683505055679414884138971333461376447648135070850109966,374782205260624452956705300,51428148128860719773258481017121341281930115634986738005267081,421299389471627016382533476492258027781571507282009544716594074251,29046718226213709979128291342668451,748377999637567860137478181569032746700285046022623911,2535523668783165995058103538353,91354736283882795426740162416604486683086519161547,3451284598551617582015572282193115479221087140084381465218144126522072,6130712573030955915694063826909064314499224855953464611546,6277850113386318331695926901389235452390974733247235904227,170160575603248677474355376916205032226,766339125169337207650630907202020738705478601705935698,19797929631686312068552430937887572,91354736283882795426740162416604486683083834807126,1897363773435904309699902257386992125677642627351363676342963735090082476262576995,237951202477067261623241014717791851400,116932887617129755614160934957868401978424217523082,269609053821662191885734820,51428148128860719773258481017121341281927754289622315277472677,231611788749491809880642738679173113161529106639818785950146980042627993523119,51428148128860719773312926195828691436085436452123682243498934,1897363773435836906542225266145093373830030279273452575469421723444232807599723463,421299389471627016382979491396228640244411895415905313329254126541,70000367886597433301861363220297011731345379295597365056423017365274747447982818983638865170681975787,70000367886607877818541743299783406749889545346571557549843254179425514580498284480821375074536412159]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 65152418304579062422232436851115221188738885274905761176722392494573396075149795251236645301647575503359678800930788308338201897977898666754725536148841486671437553600619283431171678357598814354284906136949999080477489094741061053220782731669325852932709017485523319442494026545659720342702114127443460747183349893571198492910383494782633033599935226996558537494493562579716209770042391845178537388707562852234732875065631375052546175155966344954691354897920263234130953877399558180205503572306539845244301856940421720559469362231839727075733966944090930098314879452646372348482415248953247847820726663463835704826024429976145413400312584013935701686541074541588739807143506452991420040812747655625719671940872851250151283628152089204985229769931714311962305489701481026999063727877139631679213019205266951149821184727267236356817426990341918890463829993366986405770051610652483870144207006180150442960963523850553058552533285330355575127518658045308956105233660229424330986158187759321760047376619709576019448140009159846188514221975726699102332592644436812357386270225843940008757196075964126850280825257711797794748779861246821113277575343092792287580947555507442231866847589635120140446869732286656786667239418988537997783965726878757364128425985373325324409686415519339712265732941524461185056147436851945073115620176333636092974562598561457874069072835947326667944451874913393730798927074429621501637725965435930383659358644203605040767045093687402727152761816877915781437484676170495522496348979129339146350798864604297902351163279287937192853000193068231242155502150753996257158341131718569074249017061654889166937569126718696369954499629586899151618793760064884595758003956980697084754095157328383712125978263877324440862419248018919751396001500546951288697366237449870617769295155034618399791676254584236101628972240519061317121242415873765449857452381094915115806523603469606097545614860730303105687956812089475649351782454268589476577599321868323142881642023794842990895958200659232579164920625252158428932643828748944181031034371298701706444063598169047235493880888558871764774298739869838363958642732188386862169943921783402949870219268149406753341975448359006077845577704821739959944316021678299806874763334830459640667753842579045443869094843987710418400182356849699982527550351151703594725579551885038190176461552077781416498029443796730879189132474825589352225110762502658292164553523666575806744494844178454323280085344169591049375877881555237590328128812096101349465585541496889240879412600637175339512269205375146546281489718532102935904327746381468714552992743580286818216497922990256894923765464798074759418329084722793227040050925391509440383305339901034951354621582274569026251436780298264763545810175337438487173237690919578052166571991265512399079761950419977509463330391983953676791239850670483419994197557493253859482867297959588821848231658936)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [170160494612290982733039075445945357375,19797612675508432251159261955675213,34536232504485276046534,766339125169228311974681630985756833582039977000129735,1361291651187580755751433408507771589645612,1029096963892536179085395807007558553261358,2535586537648440792181858522415,2535588959632709263450243618096,4278475537019274897607071061297,2476165419748140088784600651058,20771366469761225126838818269320501,6277850113386318331695926901389252377646588309363343447350,50222797398269590816628142267388503025024840298704055749989688,24339961183164980852353369560470842,3370394880300027805448746937994833331783525049781964917748050852599100,766339125169337207650630907202020737606611287206253886,3188858610537911615,124345623679638748024268476220303038673570531660599889406601597496846478950672235362178382,84415876716961412427884176111985218895,231611788749524720373523667869317886759699964822067513561106409527261625505157,4799387242994854250441876645915673097650252139802295813759539283416467,231611788749524723185861467617179309223069324832118586926759308539266010633627,696941492394576847197334719088890018092445,4314002891900388991635424097618538670872662424589680163850066200647083,3451284598552058940731341658075420361075631483655394880532120400221658,15178909127010632721281332276685754148484976808110371035575634784318875666640989410793,4697645168452302123129769792762543261094933602064585809847995926152901273072838272213769111601696877805524470,231611788749524721378056167825815249260152670259489763748278173985087270344191]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1606857271644390730178746958026738566829643621276041551345252457348329324884677605070375117636808933385360836701223654435844796235026398297032536455920758450867386233129532255883812997586098320178062464210867933781196252034520766049403186531312300650856272565310118992808003089482831238715595026398524559981915859325446497941153061557131755937322228349333489184672191101885812393804238632962333993011958920156578076528489183760011558305426558506875164771173964813181576628082689599254145346084923799900852802811030748403322351798841759025373315998884734666205245632133026585846740976843291849049989368516165770500864719873701705874014741201628076705577309014220513007035744907929002353034004072799676614027315550736707509332809533576656998079741773252497826753480151934028943837848339002404651378159919468972179368369725568663839290934789863516913038554724814342152587847398802680807116178310231649412595305193446668734566312911944965078456537496967250416215419559692190102732491246113349587683777855830238071830753498667072519366273115299309740215489820781057828667152802259094821559180263043797570740399823051727274171071733778986914881581160717554545121698785874569461900504922718076504172703338562444737970962772854680476778274738075146478524909050987030327225199810144919534717551120565871843786459928098958083677976669660250588599896359642948948490889100506550946000569319716894150961773683560251844331127439754428360851346388251511283538373743741612695699766733393078104974810378993089665134961140989921770733514199186343678438181708001395860832762660226444765554639178981988015388497460328083603036956152370934518696401807996068325367183320164317043595896627991173518534926797175400851393224459110822526060507730648274399420031862491063289462391617140029891634048706530156028686918644949052197537493380378827076759668148712628379672145331255264841219969611636491988894806647867780109687742152783581373176159767499266088927511181750095059002412607535720072572903865135994851609665575235941989952208411082836808729190390671048515972851768189777250537045805841265397570854618786900829094921379732533553632648963094609679502253811256916579537943537013970416568393065225517433756581536382962813785339893016421669298467313123345389147531864194567366161537757986787854618431955346458730178557623222176655839740246218062461580598386718452599215097840881537899372689652178426016059360033094012234912894484081061115494929788274903513175198911295719184449496818243405809786007808048531929842949728014695168947554361877349759257702581866872912773440976129539088978046015761434684262448526255210372835033075084869310386866274377029066787033241457431707072132356774502228078898314272101019982985100988815796950275958101727293057515786432304779191210119653547316670728622382530861876161664837775583535814262910741786559840809320401458649809414600733)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [421299389471686882413493854745534712045365162047367566041354786385,2812779912781391136855169586770,15334759557361694083384915069490775,28272923431337261638937956620247187127026606464004001915374660835362199131,144231542195280531001880487384172189278,2357267555795653296298357347936,14006555869632711227569907245027196160460478049,3370394880300027805448746938027504427097689574860644534371645582759537,93546632004177224145041513880043073560875596600947,28272923431338065451263040187016485615265128609691839633216473594920064643,50222797461128777174997700029463926225712857744466195403921055,125622431453288615953561247110061872801,1747775317402302949560148850773945526769324,748377999637567860802497827653564602004374269059552942,93547256490385645303827841421453037937329323005615,25962752021863400093087530717992624,6130712573030955910232927522924095559856249252524854826678,30507051718885703715301507660011193,766339125169228311974681630985756833582075161372743354,50222797458137449055716949816858825995225618897373276539410107,50222797458137449055716949816858825995228423396947631204161213,2476167837597725522666743879360,1852894180543290123813506393985058959024033712352153452394322111185797912464381683,44215152809978762990677700075650505004337710257916,295012731618481815470364413,35450739631996635640070354855592830228880607160513347893226569561470850849,748377999637567860135855410505941703853827031654094627,28272923431338065451269029420815459747182308332638977876267247048334432040,231611788749491809880642789562814118474245771839015434707700248524526311135028,2831111181045554706437901689255152662803411817044309769803587696669061082648631117,748377999637567860802497827653558698001338800691697488,411425156286624487969817741458435680140571132411943900915658872686,6130712580338821023162111186802945101097320089520085882736,6130712578511944009179548198857479081289032769627399083893,2416724952245134482810535303030,27610274859417827782236134916321321711301088928157573503398433762250282890,166173297264108978973563648491696838540,4305881101839357837,262365977663489378460882830,50222797398269590816628142267794309619013713090801688590079889,47266529377702080844158656891811103229383231458272382478809945024226056098,25962752021863695313032711385405347,411425156286624487969817741459098021904420042812845573412249065396,748377999637567860135855410511987071037835908023474102,281703477394408096768481213,345594626592504559234486713825160736119844002988966735475797019971629532829634,3370394880300027805448746938032909063179078539610928024578849095210995,91354736392787776702609232746512802108028426541044,748377999637567860137478181569033779934167750198056951,15178909127011405972991670175547554128890256190296667546554384959805869472279224637439]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1285802550610446405446092735267321246007508829821266899430558552077038768083329230082124791741887283999287656233456598149486978559797168316489839869864488959686147739380816250411746384955730765766350581280832646700543100899080125378843205793410866043849077709212370449430361887879239789580297507829056973792297888149242076962371591256355825488744946892929173228209005227715896655367100590781075446079250782451468664279308842082986073006366014952590368422647793536766296844198191509774017368491293678117903590008127213096731566483360319491821701719951922600739192634068514859202376714776356226912992632730925997979692948506937153109165408230824897825455840700296848903257164420569399532798814629488947301543231211219680009125213079388628079310525336039619543798190599512163048454499807744087152988032201080286514139012130924498108609110878986374735277056385924655935302124887364134316303047046792405057990727042500918689904535157868623015710857438075699119803873015361484724329569708321489852211242607319350745459621520868696534595550749147996661657052044147271142418015048751115685904334013105173332835307954135839547266930631975221682765267429565392121643443550416693444592917949409958807695814024170418649327692766083053535165104457016658167811457246638279883507470950416219589834045860726444868722393731862335351464147306662851216499101977341394148315180302886063472465653704771661035732714362181412425735250022777246579869919831381473370789595342210527673703866106436154800904283148799985266532626826264018401018229833524942926010990083901790373881212289829016483867452137810120476413768333873393491516091325550123036470359913736710664066516772981862452974963644538932756940506924195329238022023724464706403121529994067839789340115093311803657030512695925411928957883700614108254754593528079447084039915623347456792388993281567437615189536780624154761184333618023707057328831294196532781653639409227500979022325932840437024798806286758191300940456625073475811097646487064094094348861242145277816978408211220466944066550195121859882865569086852404525712389882400697117677589942657378048423228270514015042733471166453286646904909768187972601125894916182001384045863887427260108529062017437243445359697134938220249989080635835498857087465762164841750739851683228464223338735198463248925992095475962938947479921082332721086361267743539328991545811831844009851544442241649299328751905535348033728459471854311277238456764213315312491787574005503293061859545175568702381787556534816699511244268060099230287692782499280924144267277665082324350655683747577772579738877930396984740198466525231450742214705123651378250869952364403853059801279491040289801794047115589179435721417416698475971958165801166896288379420325706641424105946163519308862025721412232427346496681707827485965378542332266448229938525966610962275332154158694217451871765273397197108109438784320553517436867346291636438691654763721369260660672)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [226183371648362367942805143826418431533726557737463901249561125672357842638849,3370394880300027805456055249144433922420528589065247438248497938159652,2971186667866800910915966490661,13684710035633837188925064098714935641214518741066024031068736716734140223781116697824885398788165,766339125169228311974600253737570753339880151388215367,23192507264718076877130403085017622502838559559786257961039639919359207700287152117920,346499914938213391759941522324173410808381507693712740195194836580037584410816,421299389471683889258140601069651971388238787034748793674202601701,766339125169228311974600253737570753339875751730567399,748377999637567860137478181569033337140236990746876137,696982703330798934585419080196375429765356,696982703006072368314323423970137694263533,159655937796668522764571981899509039801153713850854745463486790258067398562426721659738381,3370394880300027805448746938032950936863069217689549726188646742022444,6130712573030955910246222399426577669501264890210414450994,769332280522482001151081598367143603073278380999104921,50222797398269590816737044589883564834817024611535298858277332,10660442288594556740127899727095594896500021720,3370394880300027805456055249144433257806530714746806180834805669648895]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 34050975710610637953966513328003600195382301338098323358284628899788500649174292136766647969384548552089952342645581321850164371737320546126561340733705742221015017084494011273314756101957147759960088294515357725800582798661718367296348483474623703195056108018959442155366946136189684969268975062877310900962225914842801500372777426498580842922870123595232595791648445737426809834434148553244495974509679020319985262585213745614702224157719950105486895060027179498077476071433337978836349856913448703693278022588386994160124840676274617199477170669606810257231291658016105563779969371628497829292440386268501013444638561383341424245375705724135648267735434635988799629295323978924716048612239859219994137969323052405951547427812508034229884561630650705972481644855726677646186547919774959407091342997078651331511352421609678395608900993733208351348792347476577585592275842021564398304054327944049910045858970938182164940145124151935996655295732126062601317275819180275761643585028208628510090164432074300480969822615309623725063372770193085914825173632684883626723167539189322744307224048533062787744591349816168300096602900854589956727006393108082850878047661647474740054679281542334342687675213556914142087421870010287055628689767315853618324748370531105691729068568666210021035085079917150834320865474338131838892759288531535650202992986942777066008418847264525877001461732358668982064450948118889959297883394566616584687879037032100359489299053217638920863509655828427338799171769455715712209862980492532412326106061640606723834509071151966911919634429245847844894966684140133583031450078540224517078245204905907591625404099630837089623780209568604218259413135546017570320427763434875762172413635117546960501921273219186098373869712563074920928237044308386093729580839582419232420153865182100830684071600255828736312609734792466628737428605118071374197563993748999583321942357806418514853958004661463260105815585564070093228965561012337663700304480995069854186578225509886367710371630659278795872612106865982342955604186619649952340582183979690026492096071664396310492824320803099232108361957935547735399627286031812609986419067285787782069296464928427851189305464363714293175561390681770898446853491531435653511704472939953087272066427290561215013473943453334682144824103942449868995882847466247183427877735456140027380434925278565554998314771908456827942788263282792649128727758100581452475044434253645879468335916681960293322575851174216524742777738861990444588736630860445358703928706750428370223568064191453753268261083372903521304975161607820095652910982257754009187551052541713355687458279056564769463169840513528068953041950333561615069764494804893651978609246635407737210584573562503731844323328043935148718513279809723649620947289012179389654420489962446144140)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [850145280131568377443076365597656458134371478436502048,748377999637567860137478181569033336725789263911115473,20771544757311302274575918110890709,226183371931471428637371621105678859864984261961525110465244091064089964468959,309520136673916886854195936,5709682303023148663088691133232748903168727810,50222797398269590816737044589883594549008286694367936195320761,2060125674902756505697456708539,15543204031988363668301735546872969062765241726737872967264519248478496102227214228416,3733781910583041524623105088450,47857481859123280521899758812515818435,1043086765506840175899223269994947558915525071448260514431810002378644837099697139266442157022,70000367886605391141651285149819392370649110248590199351581761434823734335549776104182298493924072435,940805995724495269826607825560408787840093117879864627543348156670582329653652447060569455662397664451583]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 63905672576653959808733039002082357701326603085476363486061409901020237011721294658965055674314806376351343937629322717155949415222683079696323242717260686829800501475331525867895379495615934523868665714853286719982161348321937616409390000388128609105114591664667557329641082723533975596364083702544206407725006905606953779724379262072665508229118215824764983473368788498194741194606792012187572151368222735457192326041940075880002817196047128609397320495298289454704397764746406330033081768754856291192043900362458582326924515578718370725170503337822798969800198446358364760017070933972392650339062818431238227449508608117010671892444717286194396672989424243175959670074484748269925895420547794411125562847440731711351158378407312272685977982368070574847272702452530363599488872600896125284335959871084379875090957728451842643116159761474127878741061259339036864972300076136760356265222180635560658081714961597033287942103258660439082724402996879456651827994060768982070316603301759033504144048962244956832691697151522595183144162247001291367179237631959903305352561036146030531523794909866675347814335370350142809661600065086812207671655499106017258669638055959596482989689792879185829992545099715358104014213558489493918513876761136043929214327871232298951741461615180639661021714408754308719037925251553739028520063293284115226346563670449930895215584591554702850445534407143562751977302225611879427953067218392020671824106942526376448915986823103116889351958541718533344159863673620018911956342295379475575547015678505336220818760951201941228078089215515480560764404756681857923061092108278713825331615686020460122362305980595823513585926583765760041023115475032497372409222065410081895026183737162742428455414585414593387844616679495295038059311071409127612431003571491756599646528004684630160603963369118298503463845355181149790617628243117225244190953637130348273832797757834826691084456413972941770606733074985331330725718768923295776419862484836537329047158436070218667290986053792116495087331065610835820849368863140231103369015007031712512174482547907327659911529088172692213251386320444691738272171319548052643289680176166594925263401455180543191805097250329861562343197134722990973842205747964617164577216132376000799066275469004386531938631923147763532901076508130125210488734105683091368074976772442142226277364360139815460584216153976783626089714937235026669824740409969425601514494402095709465817790920405856443563739132933122783450598132798886598701813451318752238471963563818681240272762793200750853385451309248497934354476005674987118669499640909320896900775552208630125615079045386268983977915972007625298870261913170195509485878729000190069197730718909635329783096782699228108409688238535646743178343795804302845929380243125227226228560)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [231611788749491808674924206152292137022806753766488142080395579742085452880967,3370394880300027805448746937994833331783366593456936389072863765224532,20771247559810670703081429056576642,1897363773436079549353239202499141731294585171720931758699282134824008780449733768,127329927430048675170727817599983362562172860225436655347830902054946883220434993051294860,421299389471627016382488738876949523585274357571441259812687404281,26043228021892487259820856322219260,2347403937116210759795708222853,766339125169228311974600253737570753339888947481239020,11151701206528661551139923655525346635507228141,4327482865233964311532025739229899858110071471425619089091417601629690,124345623568471103031543761957274656011509385087408942729797729931892977332983423652814335]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 10526783125924376360119170013436524251587467842979410586574862271533112812570010318573446668529336785679036492563340576904560457306980646915136865354975091030582607170609877525429636268687142763233112788150757513493586740393369454981846644432398400534240267148789136101557729826046464355005189592706844391982102753764990806356658889035549045703594457762174715836027589312295266646203172974287345367780220599686064221196991089204644265513142896731285379187127552069733430142389004434500932023837271412226826072582112894961996719457858268310144059538172070608474421388812410425835087255412944953921592227567694273839181411164215324824218040120931513605897977050428579689628686640478942816888068594542957493781822559568759634577575466199718603961942989305557642764092928053004491928124422161101494318041359782681135911848252905884779971529042163105306612071682355364686924916137443057701489162919763351131619963389007333821699288513294464908194682204418217734052842163748554164153744334336382616959511526305503201211632261927930226478680747600308851561421640479649732072508598792620447028476666844904201120407788108850374497975654507187220412082029976646685991930821088589549829486162030016444330102190001630984857083415963239791944659669583379138568360418802432945873805608828620837505366760380477539221517640924936955383778480564664295730115171292349044308916392387715905883958925832395681523585049569531008942358216696462651541181703471712880696838732719492195556349148962703122582469902022019095380824757735768954794359925204744346317920766632558217818149904620768718253814436665299234547145217171953755017329851771288435845054327371850390191287129226002055684499846606231250102656327487760821375973126849308714526829703653095292929887252693972289321356205123625520408399030560304493167735771591995992191727757485104065356729574391045927725495073052894908794228501981112639659344981967962896616776605899840713098309909255255558653622789408357391907931252469131036028543501058046496175922287716090592703418033690959875364095036297852641700768811520531873061146003624148953467877279328585560804034144511974855353962920448692216170913108939213620371781532882648462902767739956379742778710750172035004853505351546532641998760808488953818253394579462668196294231850333521200742291360059840211520701423382357674384134333165485582106507855500558963882955348604428493473620213569222481847551135372818862210699993033955656387484815863696368350792778144727595531348029629618427013282561201006555960026232365737432272323281547008137398094338003789269234106609132148479528974259968032024545227644027970853497480356691335466992815314905323734113317933632586015533438551631873843158900689382081353005079558702167663077847023683118311123970338376031634177120317945806440680799403976194866597200986256865595013734012)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [51428148128860719773253022542356709970203161040799864112963098,84415876716961412427884176114132704795,3370394880300027805448746937994833331783455760203041428257751126007610,229718043531108428878307245,103972638541730896039993262,748377999637567860135855410484177201349237276261965746,748377999637567860135855450151456212797502921599770547,421299389471686888990608149009268133747105200728222424747193556917,6130712573030955910232927522874577959022793854479586779065,4327482865233964311532025739208109158474334159133271573266963972972481,25962752060549764298613802255966146,748377999637567860135855410514405364534159232468672452,198285382051460286934048712,42186844066464225896606683885486323999968455973134604193895134136328937421,3387146614605051960187308072911,17364456118447996861466508316710022514097796623540866364371430827860722074256216678359,75109252228188723651690083224048459742,50222797398269590816737044589883594542960115929534424186544119,85080896363007256885965077524765401082,1624353849765598712555223015419,85080896363065286210822361660052201469,766339125169304540543406497109528254635162332374392830,166173297264108978973563648498139291647]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2625901564892733123919732926949112922392522722448662541966253818087558468720259875803796235806062821139647632094556514522710813526857890737384092503214781841440594590902529368531153334530029233015625087046248118630490894444071612255280213885299823571802269165818478453942663719183790471533488246088133960563868948338985123660101495343123909180271870795758768556360426192343458564746478481051717861473969373349531207125557618307941773048844231987514827713586685182696499671424154396227297689262878755434565796780803581520095909107857004651318338847574311012077751655589389563179748241932047856113514978357072317131377764519887940242846585216460428365872188054049848940598336860071139178433262323288144898444495232752392674010882897687561056815356292237689188685641877713050217697071938755492052351897101046473460199161640353204291840732668598046504545534044515857102222049367262473964958203720170025359513368657593021900299319484856389360414488949398680832509574259649633295636012557433215753381897134369675879610590927077836015734204655208451203153654539973080140070847433451388023554365115785609023315848908311926796724219757353224954143276253547305577174731918757047790303842384602425283905068270792373951829393865784742026778833218954561738494958795206911863124285761263220430606379224476966141200794590647988869731473233428554550810617129295245745044233365616422776774433743000987957544500314437457891911052040659610986671141831251812895836388083028118744422000866547960055078178140425136679400879453320482196897522834877229795617228940777916777298137057136109594940238809115244692506434250595181567475558691446842963812036923000969939766600357089966263945758915191176235031322785322069009619814673793012703522411761978475948656275945252555345269930427972175622370531362160656723768634287713106627334941268858756062545504776220895295686987692099498783595713730275957452730379726742720920041148706072681902737610365072165604769867434340231757026333050797205300914405953775067913892683509322495984894039484382735509996124196232980349088805730470107916341767496351797790793113039287447330136318020043960810554409249043432993970931315591140824867613472635542085677947517083564725030519836996366635975638377655856394904987766730687296726114770324237214003769104792885105459728788314598639663281299148333070452808892325271843692165376529064585567258309256833173082786801408609569536075510253355464318879764800544025823946230838089702794628329206694258232347628683077425738802746924556455722474759077230760007864559331673680943765252798922126113469393616394527739380250220625211700918023216686797533427897481108848795269162634559684007431622523138452464013627102134948064148997767431866629033716408746494974635479467912046858572953593456144887324119993524760032868222245873304532140543284703552122549826206897642142273309250735123494826272140010302040701544999989134408766745823076)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3169280050826692272139925970946,198285382015435887961595910,162183666086173889083430041983551954953,766339125169337207650630907202020738705562173179584522,35274102256442298294284,19797810801525452917984199697129486,2416724951358573955940830994447,3109849250450833332205639360530,93547256490397608355789905664309172205268550443027,166173297264108978973563648499481468948,76536555070407442828596177575270802955079977189408976559300678,411425156777088921062612530641161151667762655033026851236255588471,3370394880300027805448746938027502431308069545330939691081685130993895,5122801291914908185474703576403010154397563291211327515200324709048580,50222797398269590816737044589883594545377967550738288910197123,748377999816017395815376608129558221040119149337993609,93912631899717041156137866244503643587386194977235,93912631899717041156137866244503103082863143084502,138853807247651611136116780730895234336246208291292,769332280522482001151081608270663916869938417505329663]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 48909615986418623406284246449078603943091844527919969268969553458334434650283055132336471455778386239567888823729276641735623695839333100862912484707537186927242058986462577546122649642192996964032457285997774325547890895418141587175256518124545194879346304782285038201792625828928948641124723468352539596454937016336721107111689739734405390672225684976973055213250343466006272698776900315843726561256856433648942629941914673876861938931328694398330178174543179884294243509772439344241103482477410637974472196321933073609649996972216911703507373301812523415061972290374027685574643735654214184319400352918594335584606049980154453571357972722461493399979838706846209784176600650006294061583677198302722267018418085037692069998224519985094965398156695731139121519366899790768103121792048903145696843897622062804705393248476098554282938721360208166060546089841276900206225410475515905041148398391270629706821148220444425238393972035523258413649479803920938459335246296503528458486842907471082799737493014753055986393387828078980679084144162245469818424893734673918632860066818112476479103870498647372230385071717491651158213527871837242594266053395889668907477215949616406371329827626776667319835610305303193062964954684792760996458509527597604318364262684771521932407974529104041887698744143835522956472532085349996800150425338315366005448405675869230386339436954919467998197639673699522658675596878570350590269098553940349565995072332992581654887575579767854578449189570405330302995200850492659745508187067228172997829023245660597574699142894486258803825003033088802290171504923429403965264893767294398252227672982599974001008034690463727896694149742051397339350863178169750748532432740650937827921463762963637249233654907975502494984457351492797414052216987514934293050252675782281686676887948840075977810084829117563455344778181434990425213564189692356737497091439098819617866026660259807875244333503173681515677521780442278210925596019017296863165849912083108422543077752577803743175601343521295517571616818597450883003382677505766620221978834153644257761312464349114645921762205349110624710057787770420323000172527761889201590546713283968608090047144745559433676815338323748826280789610996733587644766935225566998746018548750318957110229934114384487042109879886289991443315967973577886701729545967325472408869222705023890925562652817884717053912763358721678205245618766200141546311493047457653000840044323753958976084267080435276635701206568115572363001686318198309660921050837971581740634197624149466120528737293016103695254829849729463048542376011367451681218400609406983941898563837414862658892035557706263458442421860530822483660931509854725997460006516816453998526261351302661545409107340810297568941569900064479063014479538368492739408493848991117397570620232179038236162505716318287381539040619927194)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [6130712573030955910232927522924095554690566416944157614609,50222797398269590816628142266982745847073748747226304075457203,83566909014040525284092263724565904609132305124319422191789040,11463944323695927875505110625549695197322863605,130815280589789915461141297103019863306235851301881,378175617831735616256975005639479827857998027345734110114432637031066373874687]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 54527606647316540018060809636037163333458902610479552362326031745106124918204356174736587681520229871959790277770615038427233870881930847755182912788759340109583799087161829266992149351843790392753970458939925097482071458713914258871616224617125814607245376434211640384982550809460530510756282633661953785924475864481974633700155104237935373251837319662103200719119816041812748141251428573628725052728522634489608104469268222578840860462791715900197758034910759383346555073204395343695862414565123756469252387595709035171125592448747671749488961420483361846526787169333881665151928208803147551850317018844802368762809285939391027207630205185871959769285754738152420444469857760891170736617396524728945763361387291974495147124486609300358688830259661211447436621551221848615381077802932836319307989318592356207437376406022306381497465751435927801733299567420791839824447452278623525675632839384442486634421750933046653377666388321117519110178848913340731576039296000903619960915220004029171435097280819854608921706172475623280509018653766312334169510757569469593994790204725996745549176817650778977146171085027325420919980761984717712293997289930363847406319982494706435375561248868098310076267166494305289782377261937985489686575333301373658313130132116703169504174726414768037206599027402186335975966681276458574020922534085828951935561235125677773464776323543539087506827238792511583972313358278029348903531430155701746421767044904342660712180241723678678346958085098666090934615972320781511888883262308441620822028400258454710657583283968047227830024965549549784052462455770356191217903367140320150082453726441030736055922048990075773115366085773363194273389295552642615177024608375524550764007447133690150267974497529785154848367347756486377742542468983294286989862469072164507740717307138154535466291783537913270012353185099651627159662265380029004494882342833901060476215406333581961378433660642540790621811583298400630617927545490096626908958959733848683447599690573158728542704304475428491778417863807713287193384967068434838822832133093965394406918132638029557510618801296122045578690702966721332232393004329309887643765831200162371865373877872475652542636439390030153078431300906588608277648634460797587804305773772624360867316424885432016597933981347677834233783172826879971419051030642407324386231038381722808794562555015858041337025072524612034402042844569323484645927104658226380319063892174115916699861465596580486185055009619851591439978889021093623354344420427392630382201658287815831555948223602946928612009777633379924647162909190862201067167467619830753798695891521590249836366821896499059328823273798150375205178789911453370834726343890587326462914086142493901876684165281830588723059857908461364941199281956239548195452662339694)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [9342841195118096048412619332918799188851851713266600010759,1361291651187580755751433408490177256121395,1361291651187580755751433408503373006267444,11151701206528661551115742481919133750010733621,8631763264156323618134346312321019455894266147295655388214,9220241551848824939743951570746767200165739929031887447095,9367361123771950270146352885353204135938388424888036254776,138853807247642305890901174850529256411610048259131,1361291651187580755751433408481376868131900,11151701206528661551115742482135324115451962429,11151701206528661551115742482207399314829501502,11151701206528661551115742481919133741151609919,1361291651187580755751433408494559733376064,9220241551848824939743951570746767200165739964216259535937,11151701206528661551115742481919133751621346370,11151701206528661551115742481847071757926294595,11151701206528661551115742481847058554927637572,11151701206528661551115742481847071749067170885,9024082122617991165874083151271517952075248703636799775814,9024082122617991165874083151271517952075248650860241642567,2971284597203671494452746544200,9024082122617991165874083151271517952075176593266203714633,8631763264156323618134346312321019455894194072109431415882,8631763264156323618134346312321019455894266147303172236363,8631763264156323618134346312321019455894266129703469343820,957901067777464419269393632131350398380399043971933263,957901067777464419269393632131350398380390246805169233,957901067777464419269393632131350398272303855748277331,8631763264156323618134346312321019455599046166930078590036,2812828269813671312266017530965,2812828260959180107091223667798,91354736300221667655046947834625430380274378531927,957901067777464419269393632131350398380399043972457561,1361291651187580755751433408481372573164634,11151701206528661551115742482135337309591495771,11151701206528661551115742482135337322745062492,11151701206528661551115742482207399316440114269,3109933883669921653864525030494,16949927642534461168322897320621216327788029025,138853807247642305890901174850529256411605753291876,939942135657942284210506752906931827065041815528727654,9367361123771950270146352885353204135938010107126174344295,16949927642534461168322897320621240521338807402,16949927642534461168322897320621216317050578029,411425156286624487969817741438494744897786313787349266272292463727,6130712573030955910232927522745814055146159416924410143858,50222797398269590816628142266333589897513566546938377909757045,3370394880300027805448746937994833329511508933253500538852142961058936,1143476699679193148211224717450342301678216360958256250,50222797398269590816628142267875419519305465962498781093717117,50222797398269590816628142267469761394690814311810735570707584,76737422325939816613038922836813448281607278030710595155649665,25963356136602866506544865778132098,138853807247642305890901174850529256343425294197893,3109933883669921653858887132294,620405440907492947483240009966388122807422218258090633927194502281,411425156286624487969817741455112042194116292807038000673435083916,138853807247642305890901174850529256405011099444366,91354736283882795426740162407158564635099106567311,3370394880300027805448746938027503097626304885587629822129617887716500,25476578302488006037503495057106069,7847125547232988522654872634420080492414346380184273806487,1137490388972702108730490582577924206147946510214390941,7700005975309863192252471319962243514628122949075699655841,138853807247642305890901174850529256411601726760099,9318321266465089298566531832418884240486932742110681916584,9220241551848824939743951570746767200165397653261184033961,411425156286624487969817741454447428196231085178462505576373970090,7847125547232988522654872634420022462646767238285327000748,28272923431334449448320653022804457821563204500865252869775803351858898093,7847125547232988522654872634420022463532156899632203457712,50222797398269590816628142262763628300024451802811484309742770,5149761238582058825269370591490029785071220249928937645695083782759603,411425156286624487969817741458435111678451893778564433387126187188,50222797398269590816628142267875379901590347029029299181577398,3169355006294408417527798949047,42187652874742490504593889187393409066570866049962493493825196723405415613,42187706893367304086221133210462916382443471013877252566378874896135447754,6277850113386496781227615493235672934571770930149579187476,51428148128860719773258481017121341281931148940891840572253463,3451284598551568518205347748879970496885959827700752767453736100357412,2416739457730827779128292959526,421299389471627016382488738876949523545649393029877038011418338599,91354736283882795426740162414095224960556207105497,3451284598551568518205347748879971161662296249333803774309423170348518,3370394880300027805448746938027502432525340940137820156268184656078335]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 94578738384062582188366697578045807503277154848042665695291134186904373146864184736725734895616358259365087300460279850601679947618562111168478813831838619337033183245992925331553321586222019056944591222351528193424267209084681181058847085015834010960175819244910118765211167900201085281727252925825010173412066283329053723308646093020788214034855483255599315884800440120656061703619087402955487138979250970025078084757872455752535246801912833094887125535319748787249912544124575214236071691886225204498190942556500135401749567184187469965063369178439873769940728099968261192907559352085118680018961168175538199241227447352058617634087867602608568386588367607154778891508582862355162994296499286147997407594164276345726055928231346746745905707532508023392303110724102647095746873623407410084816589593530542598526884484986090804823126255330106397289744160777527767696542595081097091391863726945237868862154541833222636156158895903996485665965140335388905129221318700355081584320467498530806236032221408950359177798055223546548214300642912074902403567570784749220684922774274843796442504123197715168591280711030630475569732025090780798229093981290740126142396543402137785153106672035131374501934110066737777376985141570455950919782397031328521218442268172777281649225421424333090636311544001837533652967834588978967456238033388055336892762442334931652343290074653938405068103628020798060197019328700691531540485170104172341954972865505726134180713218601088061118677401767208633373770544370358872944658664303899231696464832495974201218280824436545306244158318462088424136413128034092250110141758748244685435165508512073918976856943624927409970163967847955225089803206107310385607923515854564568074491704388523435525251934574190161952431506656189560304586196283575689986702444970378917166539767671201130436851991838650659727610503934009237004366992070972247743353504774927752473115561267562402805361327471049834084102992129090288473184841980140128113145578489990401159485892401942141644867416910949397925555356354677796538386577755431617457870259484736920995976145284559041652477378807196742738646896623208625040695680000754555534361524736365319829623404111960796962752959294130410736977464381443096854906443536801000599796006861422511175838436324247022669175487824542626148978906715709017624393566774430777347261082859080509663863887971334925405066085314508644928240489364167759605618844110109345776363545733683965108240171418517309470402928470839707337295150021873614931119085655445836415393053637364072594282495561208992823475430877295074669090629347619085222831934036312943029209983482405856405585573886425687768037600297253973047909916515448293610975008373157951405246559997638270993340138075540721420938305695574474735727461864786989891477535506986316370547056911095771971761138425202135335122550844886682762116121310649351385279866308265612012986144627084052154107430230093577420090413027059352232377014046407011667094133732148589226518438068883207798144022373310910237131129635670606514392943118957827015696603152934836761311038972875009869508658677859537475977808826490228974374968139146554800387319789361043021)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [11151701206528661551115742482279463504595019296,91354736283882795508117434783414928565129505826337,91354736283882795508117434783710328671887991399970,91354736283882795426938257006572078595019391002147,91354736283882795508117413022750175501804361115172,28042365962454143067685,93547256490393620671802550916690460764296768546344,91354736283882795426740162416309248598161137231401,295005056547932869278459434,1125517767559671013152337838225923730488955536651478572,1125517767559671013152337838225923730488920343689455149,1143476699679193148211224717450342301678181176586167854,302259497017435767581795887,1125517767559671013152337838225923730398881336490878513,1125517767559671013152337838225923730488955528061543986,1143476699679193148211224717450342301534065988510311988,939942135657942284210506752906932269858957181548586550,939942135657942284210506752906932269858957183696070200,939942135657942284210506752906932269858957183696594489,1143476699679193148211224717450342301588128975248057915,1143476699679193148211224717450342301299863414724257340,1137490388972685769858262424375534782737812653251421759,939942135657942284210506752906932269858957178058696256,205541889565299285780227649,1143476699679193148211224717450342301588023419447273027,748377999637567873430245164858451474832643995414980164,229723061964382549497833029,91354736283882795508117434784448198434836373464646,1125517767559671013152337838225923730110615775967077959,1125517767559671013152337838225923730218732953349547593,379630897388925621103945291,748377999637567860137478201397837876473724581601830476,295005056547932869278459469,748377999637567860135855410496263360654515370070042190,8729842978771740505069280522058647707159728464057955673679,8729842978771740505069280522058652543305782889509909849680,8337524120310072957329543683108154047124800333168765462097,8337524120310072957329543683108154047124800333173061477970,3109936311410168766678024250964,9367361123771950270146352885353204135348002465568284730966,374782205314667648484763223,6130712573030955910232927522934009960060024834634033030746,6130712579973445613830051612693217424137720055305275598427,7700005975309863192253802576228699361038046767760584664669,748377999637567860137478181569036288619288783201396318,9220241551849047990766038765233301452476215280426332153440,379620269830417386161759841,91354736283882795426740162410257527567490032297570,9220241551849494005670009377696132165365766688931200001636,3109936301521596900923434526309,3367459261470054914375727867494,3109858921857336197246878574183,63078448949738399270932245051913566083996485220265573590427240,3070215826380479234160023037545,70711404659968603392081349262058716794748675822857100863661675,3545741970973353268924210734700,19392142779445742668073200320931437,50222797398269590816628142267144628779250096610561914703668847,64283652482932641977599622273721377117524481186094942004471409,50222797398269590816628142267388602060222374616366098106312306,50222797398269590816628142267388602040879561502532031311537780,6130712573030955910235587439506689492665239750493383321205,2535552680640950998165506451063,23205285223946417571311622915188344,1361277694293426917130786150703863811729019,18904463642770898426850956665153148,19391231570947150864254851308316285,19311151821751001351771730061256318,20284568800800737334238428569462399,628632963694098977694014866780176103218155402716067792821740529282,11151701206528661551131461912982114734570104452,1143476699679193148211224717450342301299793043295037062,6130712573030955910232927522874575540876006724439930791564,7700005975309863192252471319813589154684577248839335863949,875220383131278,892812569175695,58145434444992562620048,58735730255351268271761,59326026065709973923474,59916321876068679575187,58736342854866250917524,59326638665224956569237,107115243158,3951620676003615913322891601560,108191344281,4209126711137056274081923884699,103893362332,3832797777406804747994717906590,105505810079,864225266853537,57998473091917868852899,106041501348,58293620997097221678757,4090301396164705704361229641383,111946950312,4129915477421837873158001616554,6130712573030955910232927522934006333282169651986919581358,6130712573030955910232927522934006333282169660784086345393,7871645475886842744388606186854502363428223050015047149237,748377999637567860135855410507149596673695564036531894,75733086048277947690825196529100132447176595634823019384268473,684580118643019983127283808086125685482398838879361495527658710718,4179203158565003615544081794316281721582762274099757078950809509029569,5068881398580974734757327938737401583702153380335753386900365676013252,231611788749521429364409082336321012120921041469800682448824001425817275623110,1393491766427348741743739267471666023765077413651728426403756759202708104400473548033465345738,70711404659968603079762026125215292512194337662861026972853969,11151701206528661551115742481919050178267899676,93547256490384315426705817508849936543514843834221,11151701206528661551115742481919069969477199727,6130712573030955921138580074873016635624141489830485747604,91354736283882795426948158106377868736036607027164,91354736283882795426740162416309266687324557600748,50222797398269590861365770870038995413034094570877753895086079]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1823626150628216644752336224327680190206233803226267428089931108716624104295104730174796280394546785554242259071069197039393562469555962921755692969564210477008140118720068373654113852469904104288700961125241843810472096013568657914863196834616652466270295561190320591103321401652705876496084756357494875525283948783135471751369179264255785559002989831672426122652364932207934811505633333326950607610046179510723353334311637115829003904781383908444257465135633211031164715250271681297143094513127972140192270651332078356814356861977769192440412595288994237749633518921600033796180132477801485258995099427593843418282573484944627331157612887182074984177005090659720279685037323772157540687329247910215504606241487100405078226354702779239861224702473815672291671078534594190462545975230010718635307814441254779648257571905109497477860438142782381602835862410652238628186595544728730449158127216175583178002072102476939951551401788146511109140775973914262112427884844500039533841092764155472580147893868380833438951615417281355537683293462743050768865686692911745661707637213220242622940542202740842793000312206716326593011586339524864734465820628028273498541162973473490047662039688274518382976500756538767002083140052993743747831230285026817075122919237682668647913157028956715183174718666682168813803209180273991839594350177403747757138714106077096297447515781363438168187343011796979203468145558931254383731402379653881243526123825603482264963201730494885533439774828250423495515193106090509684954839279393362416633740587138153507536280148291990479842462518526118598944812459164673495073178936156434260968777557865088430167159278250523078622714431918163956944701584810931621073006585651373111891140946019267674797203485049452548778478781182806312301625860838714472453868269699624290257254472336684668696849217041530594585904853938177855388424638273066072481763376005519111604358915283062481502995147924446594931844428602741641301429817232862085310471267076610258666829049682662109506117160961180362867949748199750074176391940554273229156136612484844809292186752100574236658257735794353125678279581781857809008224218425317859061940302884013849213130276608655002786911013835886867033296109464277011078800811260088517878776548748610776591418648456230899108408312956264584567530490112823024088041383042928293863818788839966505668762134343033936049869722206231356294658866109766028055639524129505284214067624846941139544625881438674385173193626219510785413255482941442057575062160707130983931175259065317055288073354386014620628386376218658130802906143803998212628710850399848542666565402510310663677804227477048484168320911866948638068506150854054443995783184238858226346059160191352623737776170314348521655275972805362686880468433477595661642464312727095539954570840756105502248647787845550068618800207862563086045330470924887333701357726325704403969332776382032113489816022065598534934659216362524432375954707657651648138119176166401751098263453462073376376524588281207072060706303570341132739171252069153483865820522307478124472610744652870909570771466230281647983915863748842145688280580256370351573028576548742223259283688496627524710420844240745622468488719620395698185068514151450150718957874482868143310437703988406500929747974689000985884878655430940299304)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1361291651187580755751433408437383248931149,626987459136777771651859886696618417798071757531330163871216265554,626987459136777771651904624311926840914260185826605826858659309938,1361291651187580755751433408437384860297638,138853807247642305890901174850529256369822432389544,5136281265248483505372036191818698076735832061308237505194713540422077,411425156286624487969817741454447427918885367828742400503635700166,1128510922912924702328818984763327563556904427346094537,5122801291914908185474702684275188263346441727324804871750523139615187,91354736283882795426948158106377976822427663952363,91354736294777149784163349388694919182470124038636,76338777343853886913182943337775970394258805241813294948968946,748377999637567860137559311207448386129336224875276799]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1767879017637560101283119875991056028382767126464657860554232043608715535996160923769418179215395083023172285223536857368465283939900150845482018600560281093696309032144780848810092817623987955978861435402210537191379556338583333147505760661812439590326420393700073687336428884674875078277826620537585708845611104215969963095364154553115420136998990510177735140352036840932860643335838906493081764015245790178139545017259786371943033314865611738363279904771459131410377228664178493710184494210070530979619402858833335893637158275279089788875799796886628540944914156392831490684446406638464215765080362675249863405472471500960101208021942325445207085970673487994280600015683016196022710679063161903871116010751665821632034647383856366614776406597065480623538148989900587440745244262424512358198903270253491511916652736427872104663169097568521170077409464736052958188594413813800504110835845635291541634625060391957214091692291005031521689985676744934779121695718243633732765273170125435764962168364341319111148488482009806222956374629091350196209412153264465045393371503200637035740006199116906726824795295872710153714713517501306035772440228479598497498782699795737217060482374345264598623830173339037139741345582498544060969684546646515242281922270443406532223430879629291989091702482847639080835786550677418709206938372488246200240239938449764209163439427120797308715530865394067751165540997306606732923723867384318446325297510677274581592201139723857617673819090038439140697936433590069267113561801889034291654762828625909302583676120109515665514073056814113716113959941635986992646597612452591212365959571297983644803275919828256245321870632852302135621528405857188248640786404731210440240241613324693893882326935300965325959486070659564502557566031476569998446265368776695906223721602472253328014957482708839127392366221569732534029115728335259717228843891698170553507007259360599341866202416628108785042182924156096583384321870851158053428002119797851899943000783258793712734080218594026488459474288779815024693808271570275937039733249159096849493218342360995870922796309265477346313701230005740819609681368082683398590762310392836383703193512951817542504087644505612635755248563812253094527820067817902167189668586753996125987273713337175524067809742657307675433909384514728186939174716209972604623267513041635390170483055932482426540719604651959845714166943409445153000576520125612448051169630233586017513406318343742581456942593017075120095621558955328184445514485655479393696989685420059036292731457319740250201039954590355772795334474135088029190818957969288753639385722733652948377290545303121603180255246908013234013706049942660286152742400437140931601864311318117755956268588751820532658526350216885227459112153864027837832260834419790587101764766537704385851652666701122177832355548189091574715620464)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [138853807247642305890901174850529256378609666812467,618759936350171741441129778399140088379510693999046737820352735943,9220241551848824939743951570746767200165505770447156439753,41634704358720980793611896108192947009688850637859225914365045610948487904,23131754392243130040758656834511489079679630083544082474726491088821779895596819901195,50222797398269590816628142262844787657463810416697552059951965,3070196483124697587720091855769,2357250630834178825629524257739,91354736283882795426938254586063675671271962012623,166173297264108978973563648490891537366,3370394880300027805448746938027502428630771666981070448334593021930479,93547256490384315426596878782441019724358302526449,50222797398269590861365757576298456415490651415888867535842295,27610274889038517267055439857761114789562092356859820591900011790806739964,226183371648350845192078417234138579790210358471815457224804955630032989383679]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2759085042119617371653966540643176498871580042022957122977984870141791730715065950442259822795013643612283132646914894513466301060757015470691844361290162542569948577382616176721337749251233347429849316200384660818750564132454617338023837153676314354890185222235194707064259006827852285706693086829100492155963539357970340990000242742715783047677379921456991265967559962745615471223725952709930728040350064194021245228595882470379982103848670349444945505090471524253540605520640174369739360595335936106035172902041642817643083084794865847376743728670233269748771642554156384701815469303567906030118696612819659896140157124295329714389260287079090283723899216185345807068970048280679193318000176031524949149731488305567007553176885829014955420713377119282300866573722952633311596426001018255877084767884511228310226521862869269273761163343646169935907660763107429739940196876646568895862889538603863964123864765469858319157266872563544903809837139313127379726319883546184191602427618768415829130259833048076492700286596152544671438411672604131379024056489044511746676122860884711742326684803395238063371464839871896382784024505520180189445880485303238694447421429578790445157860896450108078268790361580553633830009746095289292337492109685888217632856816145233333276304068227926189057926095847274208170302068425890544694213300296684778620466648619553084650865207940764386650015219808467680500852831146824721022126105062549231565571542760957027854325658939295678477383652763083168478754538187776508066248498490703323514678548343047535821117793038557058602364191768644641245122927321270476134305113401742122438862078079528489814940473368782042126720880940097530296833980262850926423530739518145350983378836533476525312123408730564829082233931715434656118761134401259586160534369807715144465218330864912185216759653528380767298654767613340926369678772196877710660997963929718626410028649510588930813768046360003612308521285330025802840004254493479578901771104384986976375290470601321738231633606548169828043114752303278640044665591172042110414369433617622960684975238854626770851678012832719080371889830470868179010485510740945000761948981359582080484558550062091169062633121973121154836285864604898728784881090311864043104981692261239416186725817381675965553289164121742161125404449971640872628540470805687438461122550677074004198150611488644961585703938412053209518366226576263011304059872342307329382271158655403583601598995937768097214504083161440565502844157841753885910734192793885350353257626714512895853777503773318246545973826676759459108538754568309210903181703946697436296658499651967603246598447045066974514403028782036760178574984294431702575233441491954090425075107330034121336384481978428210932008518537063774221424871905548465802419697752358498823910306575629333431617521093190830337201514083251742935252060127830860076765765813656445753862061)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [748377999637567860135855410513191125890097591584812062,152372697392953157884285259553154874343427424283679,42186844066464225896606676577175207068478317495623769386162710345447631936,115104405641015133470091296318889657309200762989777,766339125169228311974600253737570753339899943403023601,516738653796256966827477060367597941535131327745333561315692571951,91354736283882795508117434783414856305224791321973,50222797398269590861365770870038995419073853818594035970272660,1361291651187580755751433408490163029044677,295012140097652765769231814,411425156286624488336308286065037442298026935175726339057928564179,626987459136777771651859886696618417778262299051124850214480899548,528257185697505409122561735743177387509008707613219306244924698081,5136281265248483505372036191818694090755567113267359109378502858567156,3370394880300027805448746938027502433012029640152442998422089933712889,411425156286624487969817741454447428077341692857271075686428110330,124345623679640558159450343744200351480495641134518925235117155401108161613204670599097855]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2010442028073566733589440066834107070547225016030342345063621295230681454978930209073063749690973218671143989436709898595765767301384942526362077329236002641006964411877581379494802270768242038876988069426142274102253503255161173678050948359724202348709492659405783116963226510143436440104208679786566804305576988921623344481533223106362837120120199543083457243876681852356278228708379670120031675304809511651454339545207532959392510429219956588348272975158005883253267616234860071223588741933280471315383733520173474667291192462572165028172200785518805509743206547717355408487838922432101646200307602308192798472602167531086409958721199102106120977857387329747952682255457233041474869951717910085216795418491263002405441028010534618510621634004569758985339324734189068651472620593129773442886096137511087118750197023452453893322274424165434867177242819873120134227186525744397128376073296808803299187326988865649434058564890420130758096137308225224078803368210089921690745617847673573393252104266881446751923822598458564177307447578808007628690182087050538543661799535199736988545815861946182786463889591229757632172349935612850422163589347770583304669848022627710184487888037877615252087667234778213487999807584645864754523421737820565843496942832606331070053015614788706991331523422629521555638796562962985626977196555851598530868950558277268684593704186663550557463578166519359043942542074435883800661655226137898840623843542858442262796251289003450958319276184660420577156517132948541593992257650643426142744841519560490800405245325182756900346116598522312132909482299917512791981671502797416400121101098996520432456809672225837179683855494046503182142410846849626542774697695493726634320198685730446880411966407259600230824787194189903093058573301093380749603807245405093425171764642579475390621680037159479591084986323854422178157638319156367749196721009933581844196377955165919909692010237790922469779228742282403179656875469574393545793525257923189683262779730030163566308822237339418767326565392747645435277493079769614068238783784257545505919428547685626826450941654507520415487910116371267994119859682725675105745926827887845127797527758171669114449490733738136167573530197682999852104328532737593642855627052726223311015953101073551869919929421823186905702075468729394687391028557630331632250082733558238701373005732251691310771691562228806757283120271031671786497402841167338133661531683145704082483236418654414060792003533218680399937370613741866593099022454679908543822155596116896209700566694324322486906913769053116471294366686299093943180875224366776138965227752358377748112207061298801372265742446401117443055504008581507063311350222485402527405582976922878534333106293348352544027748620055320922241929311895135685324072616668412610475519062470028186353684162673245169346481984353120753517316356958961386977565749655546085393492856367039634518137561)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [7079788370289323539,9367361123771950270146352885353204135347822328180259679790,295012730393388355805146748,50222797398269590816628142267875409550494744840170109752241993,5136281265248483505372036191818698078682943383258355126014883176279978,1624353849470522869369565310892,1236264515630057512682140260109833678030132206246719405,748377999637567860802498035649254818450646514881982400,748377999637567860137559311207448386561679590080049119,226183371648350845594425980399336549427078128134244566977414331777527745802220,50222797398269590816742489107754329560793233880432614978285567]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 29740529385605403682415044533127893374935640280048259913717041601331728062645612481804908079508289106853768084995683883287518549021029046423434419710236234265070431744437345994215013170311772528347741914015135085090812551290727910316413888810465759855002033197020954753040990314541548887869747699760045139275758900807118074978129997002728820382474609538517730203874427669699962934527129074475608756459050865829222468832778360446789386516759607542284893421046168309351171707899796910794832551254835775777490481446310443362727096292522918334529987291331981932943261360854872742646497668230099712716453351812129844035913580862228127919332500145612593812031406510350420220377247975776964552918377333180627010472069443643308175106614607209345886269344483292722654185259613904180525260157513196226331756737381746869548921658945470103631593041581256592008485513574180006104880578532614701271691800403034157197397022487036541668346063642872109197976424502921852121358654629515336537093684281388209413450303120106091661561077179288870887805928949470951357459812643911917761264797745948307785582949495935971398725350302822993689001324609813520430232905582580329009292575676235948744041731019800391389846563467549173407266803854668566911938833166445111783837748619640152863812950015715383622041895695827511954482832472994394154801343827034567779559621088759855356306652069614955015203989874935678746963981127751614838391517566121532399378355039228831710348120174609119072775917999827920821243159725398156136413663880394653707693447117689969167462803986429817953501531658622665466105699593512845194625902460710381956779749016392645019098906906523209049842753326527383071497148961295608667919570377052788605807337871109828517297504292644653238217254728880430759534385488816954356657948988417303243024345542366238803912579403846573331596380773882381919974529301087152796969658454464812362038201723392835827309157728763450049981797476143585999632882014946353980281268783026382149829840401324314705563383902497291030286472656660135234931420605681042835002965766210270691365881285604484785941295156154811915708434738502911011652964227481921567975784908905170281290127056739623798610301820353884531744256495055045049150936769229174726649611928393741507347088279587677272603737286862950943765193121872951042645891779094213955903819032918306532218212050595866205376526477609752680710780690897548922422844568651848504451013568232415700871800331043641249697308321767455574758456425589798883831887030419410306011530310936766007838616441811434261087320527615799709267602581361925386366151529420307535193747775354909432452228538135478883771756900999130742583338055969480660270015191395500653840936265700385984360127694740967146504427427577778462014329146299911594245266849451220694536778365889240053)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [35341174500896019235873794973534415308036923855830957783091006839475597364,4233123051898937072250692078531362339570814627742432092915023072882748,1001888332163498608682044671988550079606865,11151701206528661551115742482459627269087752453,1137490388972761998427068667747493760078898494770409734,4233123051898937072250691186403526489435435203812904311562608826741039,9220241551849627810141200561434981380413272342048617951562,5136281265248483505372036191818698078683299913616889514250109723799928,5068881398580606905885368654101149001999207052560538083047350698176937,5149761238582058825269369699362207893776779118411565526260431912006059,91354736283882795426948158106377976875206101856709,5567640411922893742086708433211012169217719064586873474697147586638292,6130712573030955910246221263413524724776899355999694942719]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 48468053801227654913024523984228065458197954265530733815654393112484111379893039981787469870356629552722824337999839986403702819525620364385427267658339151376167652097331158582588089478809617837881609955888559925592642583729422309372402420339784894112435978181358591214869774771558070601731946805463982010529403825863927799309794331079475322516506033538460009750236810932255617744239485126625832306949529336336691362351705383298362794335975618523891799846403529182555971176305678580100388284938107850958765161912468948108608634701447577736423931566237062121570807488798046339453778920706057943313198495776457776470497060177622643714563092235904565668031471188093330534906154143485106026346743811704457865231727754267293254691258715534067517981807526968961774752185218118136788597088748656737253006596182894602808236412767462286106032602733680535080604796530893109335931165722325465927396431148445997121849438483781503722191779561737137620498257270057800871983787365134723568472199876583519406532309073306296326457730236119957995899914251763364606592476786968930581787880417132116439702337742058510798779222675802010437811956132449654550836902937284607246102416074929221391684613241830750248716234271501597026492315137128337792407122409441786871967527469612924965796856252109062474171809269348669965609430993513584644627460170338499153545769901441227153866915580489727289047829689248758198067822351300102551054108591242634029312575516662451526730386568804189195658185028949186435009154292336013031996501725627996818165317910326704724240274763164042463557534191187258274354333127519197399446710230192239497377431477684319654550547337698134732801851041469517151186535208697528671830348480342896320242632118241044115911404951415706790734499488069397061253542145175055868434779835372004947966550266331329186859750879056221724570358118519251574370915384347402603589564406629267366289542385301946355211033714017675096327230260695679489572747901190001283639707539236741912308160039034506302552628410999549170337850463260710985466518146129259635609720183186529032799774585121097424946823358348083151472598100466356322678151414177732514382211795539050996246294660429019886246274949917039045459220609586878826084977041470759708186085265469432766792188224927687206697575445091135813721359140627649736264527812318804913771532633586450237503552953755349869654332378979583974854344397166814161020218618190946349855726142147601325507801530925682372274132883332312859179527816644893717601648077987178059771444181392357951802605255855017107174989105582640769400635613996693887906796507124956956776839693183573717561821961579008754314646490463992352380464601156250690986166559675195181982899802921818071700940565707277299199650719898910851827013846177546616792312152691971184022715086968635789827183667756253052)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [939942135657942284210506752906932269858957182891061882,939942135657942284210506752906932269858957178595570438,516738653796256966827476951465274229667411523902852344449619030791,1361291651187580755751433408503372469400331,511802140124293348701012043917602989478561651126274362946186310434,1125517767559671013152337838225923729425998262788092732,1137490388972761998427068667747493760078898481885279039,1125517767559671013152337838225923729426000461811348352,628632963694098977694014855879175362664831229461309979415908348802,91354736283882795426740162416161530510590295896966,289511588241734583435249923025707795838878634271138243653636903114603590480781,9343218334886018151565635815346510707070322545402179417004,9220451074916964836303085108968391407313865116036002411518,4799403700452183352477977712132785107480255953710654636980658620232703]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 289361451455311366853596276426337997194955268895612254344985602303491154023221001000928672951599834650273534623551390506014389331622300912663142940126602519385672994064186752844199801013165801920793796722496660257377901907801131111591965186245592761212873762289780155547252255639772747478135515044076303367670917087666521789690386534364818965617920165500408778417426631798107067041827346445168075417163765728265788456575628797967453796160221238892591519362907851047099251543015014161563017542907705250319405074263732092048560278386737976591904779856073833123457351260320905674551417530286971518786089080785069115633424069821127959607517519610151104814344150027399458050871830143274843263351451029454133488316180764866112649121617875048713696321321702882362205165377716935938964306731928982051166433101544028181499482526578581007831281905848458687623667337682026415917024156902622442091880092491126261527343534429894803046453554013735111599194928158852920435920869783803356868231188949838307957162036695785185695286245891732950885680906771967104248578937652184787308134594428505597370441261274269750760500244614436728958340979712803416947908647255669466449975337574379938213814295269042895287616423510548511181577774357582761600808908071934612891112497523002850317216467361766592724021901672720467325105824524758320849358566459269615900138047049653043515807866555776620283212831676440079030561376489935133831903010201728738480868076972086126780704798708527755482627175576831521471666123532841197616102477234465349606568265260899648882823311451871765570174073264097304921794858180384901454265233824983857257735777358595016855145107902617890275845353436782464410284178618379939551227692427171097428449195332815126671983512330459526882492689933885322382530603996097913353462832286376375171131015402977309592310680759068425748374625463478385244164795361884652673990090415356375715341743756529540435873897929839039442832814051479818891134503141577357749463234921273915956762500273633046886165308444527551336428499837323968953144868373260467129788109324930227500920554106278159195928682203195347348443038451602596950086365169855967985510456271056608296670914607703192900503054261342878309151654806627889540625489436246367047708561804051520497871387152197026327319320517383388426499392607255047558469551289775375661382890118624978898947367556418263428962071053099652762491646081386178755326612381497126053403767225505970818755118044116626024494113752691428285218776754654036395080852779379038305282392769200459940671766432350192797646822491318314472212986241490729864577006805541603761785182962473504100756549594003076315441965327849171241709507290978989484762549911745955927131899966913705435574684260605804294720908826210645820420145383166453834613754265412719931703479159400002116569192344403308879912793268716377589524)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1361291651187580755751433408490159807067473,1361291651187580755751433408490160613127558,748377999637567860135855410507150629673360289452160432,2416681423240629899992465569201,344703914896866160272246029000382892003092797784855885320529860033326170797515,1125517767559671013152337838225923730380860341716940276,10480916889062294689817784418633926279533463164452365070866599572087429875633826102517822793872895]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1478842203982904171957475841506782938785864641096352923609032094085118910483622728116630974764072139299615787722694636498457012448139578206283031854896785604338716559280282818846490863632322073065645455765510334096324716574876616021816793326118663039518518694881167836315665334499285185482162204068394205431640103314078646336858310300955620325239352546486550026896640256538080258567348927978922025279842724416363748378891046685404196136480199068685697432358189297565646174450030935666787849699176046084792591073335246317858799444903949522090718815603803005656242133165196910732160806256550740576806066107035044700345909046435825356598308471682393220297611443962514023995590275349819219615235221089570090297905620678139743756521935376186945828511724528176080200997632806496249668568786740285480207804303116778117692274226559250058945507969230737193713773647995493253592689455258947159759913950260334533025545496318711932122862506673563468124327139815114665899931437331249321300449764103448333955975928797323650208603286990376349225705196950306991690783424637755357439791458750089039187015909252651811858166244950869410199841420838968818436549320501632195612085225526412689401555156010013365604273042300071893443866973852064269334019553496491635835476746979644422814443322953576770671887630400638613619400316460515412811020296210544804932131432180764980455180468771511403773622696796620552874503337227282493313984658750481080507605403152619490463976380855881462564474332872628517431050631288341183053221425580299510573366336086093764883098302443091420724172694047734575501331853945561507029119086487142299124587113864559806738289258280950725577327790565433023550333707268153553826119417004307424755916546009672942685823347958540282954115160586975367107901060796325676897276508189994427569860233361621622378083727641330803839247154416486384520722540564627173026742299791678060611854738534541678894370369482182031755633946494530904321637817958219017677071873586185937765516576126004968629778747792875811069464154855960216598015166227647354040982986794603304656237412732953062530324708577646220567012235478696455122992009648013090198396688499050056006606594480250433958536800062961210569983584043149093087446042844777222126503231795254453637880401526350865760067835347486060623013353672459013981489363960365291215127559207987481807850403599477741563641947127011700936374825772344291797365497272269898950346923097007018703728996159096249614796427852094543292969511605938908878955149107234048976900395489337789188212911662899900156596459324106145818752824368565994397047179965391614280841259655268253443962941268615751470532734423119318236548436705376647380568358765336860012030360467204299589781889788902778065522542962986053945630835792440088075927998598573675050454522971179738563860299036516056317964)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [166173297264108978973563648497333990997,421299389471627016382533476492258027781571507282045582310779811416,50222797398269590816628142267875379901590347083072494710027869,268409573888082134455547611,11151701206528661551115742481973095573625665353,6130712578146568567165756322521472223710612840648191473499,6277850113386318331695925278618172358839443112397752661879,11151701206528661551115742481180459839379666926,51428148128860719773258481018095075230451635625955006656968691,11151701206528661551115742481324577227284314100,748378000306644680548019783084480823805949622124967930,1137492581492892271378262271182337594855633159389083646,27610274859417827782236140397799998914077511572892579550890070846110431231]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 73168186374476059775188495850547827684817442361557357996919509720151375689220310237238327045178780257607552566285997645953134927200804551901507943400664066070490988402431397083962163537843569394219277479030143477366122034230309515896773631253311808499187789226724445660648289999232683464849159889167374335959997677661305728572506720374697290920407494425477734222610012739444758353900931214294079203256909669100941103202596706928094510523442638164378837735146690247204645286500339665204312243659148605932823171274354851247763287576898957047139938642776752361262120916623406774317480268287348949029117904823168789621283130984050326454119735815201665326632663131557879283814071699628610077789029517346630169655503811732092161099414945220324064820784990777473119692536435287948478193868435590248722659773165050576530508894713830839209629970935633121389003861340540766166270989411912170988995698365166816065877705858250469891789499834234237374951941921174585510705231665886620639574429640302097306422819172057250162076534455359632244590029739206869278171999061928725443562179839724766216296217306901711024352622283698704398568505917139579991911362477364963879259439653054595990503647645141591686025621405661570681655760434085323297456275686725607804076769497448785889324487005273083800739218405218815844105262986752658466993678797144721387831462360043100495888990887673604027159440173540323025191291357541782280580092526831841794350664524980425337598941054204353569100557683646202143043204861334644371449497616753071011153117718835874687087967107160055012774376021996682261039140166146238565332893083601746600480733871332896438618183804437311383961719613985321191562766892821130469425147013205016914444584572327028424898513149672783406205268668274436055796114661203821448385313207315690104125673480634240799627385171134720866582747097946129060617534475471744219847068877841812980711028845797766246359409642470774166196328314163376848812026564333780482771560698337162116469066737576307313657366976270243402907695611189174804624082616309141133561450784906293609831056775582504516634268116013047466144004255520016049369265162241417141398882956470926467459133047168395439702574798924308285503479338209101634646687397589431337197223005363782860713749336992977173755015891861801004440541886681609969220997599509140294171603395166146325374085737240696395394592235361965307334823184319670975631451946143259096162446416842240636963760987203181769381628719280922274461141567276936811052468917813420227919844798945798110745957912090743021365916502840688820090666601875676108208411340081099826739131794475370612784403481809958788147616415230025777297946222601093403715994935434117297789413705050491162833619946058440501140789900562185661445598689013197159111216835521719111592195945753883636011773007872610554298041894319241292810306435163432944059105762966601463777302757)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [11151701206528661551115742482441474332112681161,91354736283882795426740162415571234722222360393963,6130712573030955910232927522934006335495778956226839869722,411425156286645447731289357446109409527205385352256685230834252070,91354736283882795426740162416309104471976602925360,748377999637567860137478181569033632143908222420023625,166173297264108978973563648479885687278,166173297264108978973941990455162599919,11151701206528661551115742481306558429922753017,1361291651187580755751433408472569232390650,45611862660883960415554341441502987199951325671209840080947914807104698879]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 460859913580403291021386471351310335470857428322742194461567866329138075073040853226606473063539440319130424718772255243115042194592052341042524587971255279269531668543186650903839028517131186776761267521172543081271107611608583740062243611253941762318519789117948995514341471161984876028821214334038398269686604033637334636874816161442212389363379129544809136892885077913701850604121191275542082772305539116983142513134093693689792142870375686875131270514006545178498255572487966217302469576161068637559335795447809543857839363746850006918971366639558709684623293791347639855286835866496517734895258505852512893457269980978439049266914298393253467851699338463264792772863611362330237699519660868654015533652143729979634553118739939942047857591732232042757922616182843906785219741076368891135298021596527735924432901678470037175770952866999553271791478157409101964570591635651731338647665626912696747292037205561615596790268939464385230033605914748761161105522551181601041884166514291187693053938608052250558778076526222457152401824242509656368932374174039158157201481836104339185123943623179488876838427519572227159635883302562875367172534782659343348450629125857573950030517621358096224597196613793918918916781830639463163456975136145808504680635865592317647121793021924145789550130133411477001835339007316664458711911378169284633136918920774210683216512393638888545762083220711415356982588834722278977105977854373578811501172391926486634875445134738008017392998668092451249734296296468264875372603909610218279947962439158113330171201145532941201587456611060492654078330940978630033643451095894668529179368931052619370581810627751204899302879654020576398641277664922523926308106215533232962981571874289588221337200157726072358308639250130626376036003713792598641972188577489979299104915910275589474602394239370598437579435343526859904299857124422506445790178250819311982113993091263577626443317516157934579025116840610020454209122993351532417379887212428489090382846784139973722735014425571251588587202458081056476152031670920183030244142465089498909604958756757360568963488302713542083925537225843578200712145602824445978659807942731017724605247485359803314402424522383733549945629796665229197487666161644295180305025359258641686326726571811897054090204337155286349593834219312758225085686176385619441577450084563800570127161560226699661279228798791671631351264845562747026818628124257753755612042211998067729778787483904533164083018908928250861280382764657849107703820135952672973052825015873992638824629149356178561707117115804596959592783322588353545646869342503329963945377912748382443822128889112687332808324699010029895517581919158369282490503053251666939418590827945182545701827950570406665202372409697884786671447462096584475715080179129032529708435307715967550130962619428397168402593812355567271317370872415622220938447317523967668671967223663085616841209)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [20284826326185178097358843808480217]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 474 s53 31232 (Replay.Compact.unpack 474 31232 6588797038988982336109215168604725612315312866423725470272628459799688064944031383097206119705399421291611718882459109338191606349940561646147408616088733311213659043033891489883863788781201703533311717104532664814768568546855905594344995668401801867567573607800868854421337028722257606833750527479403085652794001721462128822295846492982001944515150734240952869443526908873332202764679488262933986387199103361659286376559927556183679637138176879510750917678480776707239798726682388715518715270586028778401128961591348555368983344721805044422259524017181357458065796932434390042081702566991464784029708178184634462588496701484914796804659062345024258273860107492977563544899587972817655621247637492382646714934290864729176659008733842755863798836143405432597845475789371489903135290241947651266885090951644700971492659798286269327805685193194229301769562393619875876574858840896581444604252590099719075685318152423146912412638072949348849628748056560846510485191485294971556884559678388422586253462592765174846317786550443713251383417656930334885307313303803161594217013557822852783050276803298611759562889076968667954147222692449912281647373220401494556103942011637528632930198441260436008488516486205773880044642721778287362627762795050696199162314986794402056872481913287129143127033589299444894150240079870262876198281227429487745538187207157427085018861557336507501410238705337405516194150537008892481497404879305359831941671102502994298358291282265907061167180722666402232049877868892467054109445140710418328145377991168227655830628235811839732004288862792863658616986555576611661685108671665069704395425561902901852449620797818297128642425421028546045711303607889998485787791473616157986489652908090822289123629414643208673051975604106008179317560012794024763046620916256224528445688958082728826067529809992566416276046795787068178688438586959522779409690687840243567008082201981963320381342908247778195850330695535524854460440218400933496077629340441720613398833152854466849960678140574649300748428745363601589392695163694900441507745682224337839663328107606881007295258090823477353245886632504503556399677110195937878109865044189045996116539253531998052986309725008292074074752568056242486733065619170398136182872859733511542155497907592206911444367574067404674219005871640462531201479900923724784331630155634055447045539223655896686373790377682117235716779576238585073011326721999810093994694307418032570848443109456536342691885914748668663539147412392553459834717359537036642098527199863715014274310395012660965534787990329298190684302079171128167953913864732845430776775030344847904455374930586523768)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 1837520947792414374782817093913912832132536824183688602260718316323493380096 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31705
  rw [show get s54 31705 = 1837520947792414374782817093913912832132536824183688602260718316323493380096 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have choices : ∀ i : Nat, (1837520947792414374782817093913912832132536824183688602260718316323493380096 : Nat).testBit i → i=52 ∨ i=146 ∨ i=164 ∨ i=189 ∨ i=210 ∨ i=218 ∨ i=244 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1837520947792414374782817093913912832132536824183688602260718316323493380096 : Nat) < 2^k := lt_of_lt_of_le (show (1837520947792414374782817093913912832132536824183688602260718316323493380096 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1837520947792414374782817093913912832132536824183688602260718316323493380096 : Nat).testBit i.val → i.val=52 ∨ i.val=146 ∨ i.val=164 ∨ i.val=189 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
