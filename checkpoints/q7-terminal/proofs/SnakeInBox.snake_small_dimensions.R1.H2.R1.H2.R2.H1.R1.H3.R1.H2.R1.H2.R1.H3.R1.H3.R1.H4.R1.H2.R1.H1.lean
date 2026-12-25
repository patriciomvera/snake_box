import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
def a0 : List Nat := [43759800321,11006414850,41075380228,45370347525,53960282118,45370609671,53960544264,53961068553,72572331331595,178125447532556,178129742630925,354081671974926,389266044063759,459634788241424,354081671909393,389266043998226,459634788175891,389270339096596,459639083274261,459643378241558,50583172648983,59379265671192,59379802542105,340889143185434,464034445496347,464035519238172,54981756096541,72574479077406,125351037210655,195719781322784,125353184759841,354083819720738,477229122031651,406862525403172,477231269580837,477237712031782,85771840229415,94567933251624,94568470122537,217713772433450,217714846175275,367281180872748,499222576205869,376077810765870,499224186818607,90170423676976,107763146657841,125355332702258,230908448968755,107763146592308,125355332636725,125357480251446,230912744001591,371679764320312,406864673345593,512417789612090,406864673280059,512417789546556,406866820894781,512419937161278,512422084644927,178140481818688,195732667863105,178140481753154,195732667797571,230917039886404,195734815412293,230919187501126,477242008440903,512426380529736,477244156055625,512428528144458,512430675628107,28725579852,55572861005,63089053774,63089119311,178141555494993,204530908565586,178141553659987,169343313154132,459650896138325,486040249208918,521224621297751,459650894303320,486039175204953,521223547293786,521227842523227,486039173369948,521223545458781,178142092431454,208928955142239,244113327231072,178142090596449,244117085327458,208928416174179,490438295785572,525622667874405,490437758652518,525622130741351,525626425970792,490437756817513,204533591281770,208931637792875,270504288948332,244120305373293,235322064867438,525630184984687,521231599505520,525629647851633,525629646016626,31947657331,33021399156,31410196597,31409672310,31408623735,33021464696,31946543225,31945494650,33020809339,33020285052,33019236477,26577834110,26576785535,22281818240,3664450022650534889795930886273,66311590018,67385331843,65774129284,65773604997,65772556422,66310475911,67384742024,67384217737,67383169162,60941766795,56645750924,274909317206157,274909316681870,274909315633295,257312835670160,257312834621585,257308539654290,556419732115603,547622564827284,547622564302997,547622563254422,556418657849495,556418657325208,556418656276633,538822176313498,538822175264923,538817880297628,279307900653725,279307900129438,279307899080863,261711419117728,261711418069153,261707123101858,279309511921829,274910928015526,274910927491239,274910926442664,279308974526633,279308974002346,279308972953771,270508584964268,270504289996973,560818852565166,556420268658863,556420267086000,560818315169969,560818313597106,552017925607603,398071264022708,402469310533813,221255711304648091763445943,411265403556024,18580796880121712450221644263854266,2287973139692965937119448633532,2416686262338794028546111672509,2535607095586705459667439325374,2535602259293131206188419682495,3050512761932211677828496658627,2535592585819890375165622128837,25475914766627096899847910121705670,1393966072005861603024280109615997102526669,113022570702,35568925878272918294738,245927382807899233248558364260268839129,27585225975720745998851077149921500,3070233960267881539989504987359,103893209312,71143887073,124232813446966944188149453422171183266167672803563,301051014280030654671982830,567357127332082,38960820608334628917492,3603249178610241782,39551188485081317937400,3098819629918097658,3675315569814835452,39846372388271364215038,39846372423455736303872,3711313577287061762,3711348765417246980,353021097515452191936155909,26566410312165589324038,33649960036470057144583,33650104151658133000456,355432160788891122726408457,355439244338615427194229002,355439244482730615270084875,26861594246142497984780,33945143970446965805325,33945288085635041661198,360275537912893099765469455,34535439789602838221072,34535655962384952004881,34535655966782998515986,120960507810067,129756600832276,116561923903765,116561923379478,129757137703191,120959970414872,120959969890585,129756063437082,129756062912795,47815474015675051315485,47815762246051203027231,3819501138447864097,4107731514599575843,4107749106785620261,48110946184425621393703,3855534333513404713,4143782301851160875,48701314078768254816558,4215848693592887600,191337842970929,186939257491762,472847183614259,468448598135092,226526510551349,222127925072182,235323140444471,226525971583288,508035851194681,516832481087802,508035312226619,4305826106662457661,3070233959382329738058779529535,114095001920,4209129124560900398920001327425,88860627266,128159419940173982030434628,3477198968454582597,2416735828444972180940004954438,106041807176,80270692681,128152926073697919178445131,128152926073697920520622412,104429883725,398962198239209832510427471,309513495017344022600520017,102821106003,691532202960220174630412454347890863542616,91546620250,3060328026086924428792954491227,664306290536714091588688754921885205434723,110876397924,113021522277,5263591170488516853157416240474555842886439274,2476109802223759500190706930027,36749967911727208599917,102822351214,1881881656486534708601947722095,19311171596153290128352630305919346,110339461491,102823268724,3793203041324257920268678074741,35569376273417611514231,87048562582899218348249465,5841858906835460724707835458883964,4341894499788001661,115170054526,3793190947490656690368984846720,27747505066844585657975383476113793,58441194949686898069890,25151356648453666738968737533628803,46408119009614821452725243974273801693513428996500,20771554662043051476821303970763161,110337102234,83493556635,110874169757,84567298462,1146423081359709051173494930149916368470526892401299880,33207904797208590684586,99599684011,287752387290192794472386988,111947911597,29045579300823467150449069700649390,5442024358653394100152521085695971476661768626,374188999774176999474284675531371280894844624387871167,29045668442177702254745893687464384,309521907705524744099860942,30830500685094714224180347718767057,82361852543539118446030449005393503395583065096555356515897833,309521907705489559727772138,170161711170590016205490883751681823216,27585225980556892053241351174525425,27585315141253940271372244104417778,110338150899,102822547957,4139814160852034674340381528566,642530209001119204771914347996292357755383,253892851867369733564258814605216944632,4630248025539219961,105503625722,3477185780220891643,111950074364,102286004733,295012731618618159744029182,2416686262338793955978072691199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 135789036248470422471983376188281207271639461233308792803426383895158440119317098822211155162583959087710063835016664218645037954476033914975429335094659473088193723995384950031374560110893399713318497015688413810457395647099089614110005767071619120235563705178011406213091217160686190931516585106544792505842431311859465313127752684797309212476161846883811057915311169889832971218653478061265920057275345120194579496237008184988531137972106611730840983568597977925951050265088154978367699471557525826666820691563136527970840740210128727397619984597222613292734301147320747824190841720294191914682417033942147519059648314494770338829942896805008360055116775067395871540891809502644359525730695072908169676858134587694245921619057944766156000433141923912838477172101661660925980242475997637198553682484915261960278369595419612644004902814070898795672281167428220382760726813616313339810322462201530418541328546525993175603494507080632015328068329663969877635423896145939345061102043785029202823637145522749801824054794315529468710910279878799370033768747789670516040533258672865855266957747587572776141697084816933788557080220939114136594323658506911738707633077681787126529492910364818081141420379790468602542302816083891613756320803390427293068353894606079218307361694733929021285320150730366284248748232263262857184082217983334312629449415798390251296705572954038653729068105115046144575620201761768558674537083696809361078753643444889609627241973630589004267728647809844687723679215626000029779569435561072720568735619126678239624494673261846879617086682492524820994552406610699167755792412116238577175603158490645405296493772126475286134718598991828898073960939722353650430834750842128730691654477291214994079535302391377047331742255146237178465259822039711978589446911040368122308748676833568452038212455127605502090416218352625831914800244895534426021560480352105115070367183173903184388118979986663654106280343877122166149334610552752383017740846048254727647221936223987755556622017169981910767029065686490671833233955648332371580771754873201185801544079658885383449045991230961940857687717654239306575063454891131959931127704487766024046936409839209907602774893122139778876439892349231007867397513817440929551799316748075524580801206129335492802980541577294091724963609351077204812339428469369477416577176440943689201723645438420730622733664721280690110694146393110432662024781938929622172530942956910381690138659184258872722656571195893568344525171826922171890937836639889973766760722272070241675072464892444508186052674079991801184736680113470551605963820515115241194034927079404873975795952326445451566416995720953195497211691663628425798321733150270719633259022232204122703563704971665571228062350947296187783757449153944122456217267883897726774044331891507253929501766665487446276552499887370497561338806396032803241424105884585934832761090424263951623913605898965380815672052008261904020067067901319067040115788554381450258897027583376916337621281079174960450505521241692095918564771418455216935351115949543939699258980379411857349351065109126715889745469512079387318963976022314901853731492371383005936783725082059124512919248529727989159152545295589022302708143845978332266946126299343875633058067314034317718382334161191580642239782550166140902202503871124218846400082576445931505757759310201507488365117527574201630752409177449716909847817806807834878021979715231130484042867464457349834386016758328163831347693830582636450561897511897377636316953169466083034250386343133798031156004284075794772977035085321449995878929793086151203189629625682594234043223085915040401351882954488313485834340518083875745112729146542166973442203081218024063374800150198569484354160831142817135648186842659802367525212715386180588883435324754420682343259428674664207390810158595992553426174131004255418332026238377537250552089454115195161080247591739792028219903971614483333435082493784114604583556035786039491710667175382279945283192305178100948804961454581922656416546222252551498081530347817239151509778525044194988058507590650055098370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1236260128716436345514581411448730030123252846247350790,4139814153767620153341457404423,81092076481532481588218929402447565320,48848779914178937917963,102822875661,295005647204097173703234062,1010230405321830141081739137555,3477185747471667735,3070233965875637697401241178648,24989077542822864908519858592715289,110873252378,114096837147,96378524188,3080137487223749159026731192861,691532202473600847616202951691865775641121,110874038818,113021456931,82955899428,2535592580064145896618587558438,3119763660248158960301490770471,25475914766626949073676149126500905,927988508145836960159571448872895479048618625301713457,110875087410,3525793483219698923553518916147,3477198972749943348,30830530399284500837703066202313269,295005647204097169408266806,19797493857451737184676600250798647,308311358446291260796277305,302259497341747723753034298,302259497341747719458067003,112486945340,103895568957,582750290121279,3109856503267827205040684044867,5575817922198589693134867595385537426811916871,19797929666754312224099216353530440,2416686261895423577639788089931,30830530399284500837729454481379916,3477198975970775630,23204007592449161826801109162463823,23204037341696174111842369117295184,25475914766626949163754738743677522,60064508428173338612308,3387146614605051960193750602325,272501313364277985388503495721095991896,3070233965875691740596769231450,19311131982071885530319834742985309,1709746774412153686617185782105441393611362,3119751561396466806824578519651,3477194561013027429,11419206705730752361392077793995639194311725674,112547045433650365432194858340011540241995461988978,226092004878982929274606196,168831915732862107413519435670656062071,268409573888073368427500152,268409573888082166668006009,3644748160043960782833118089851,939964052963605136430976316860694142766222832213168769,30992789678531565876414271964287619,11240915090981818735418357318105210205590655632,304684728561435145441514129,1372185341336703790170422766253609283883668,114741705684033830130734413679283952974391093236373,130809660115948758400227298867712895334764616618654,302259497341767512012460703,305886274782583806887563938,110337495715,102821302948,85080896363065286210804340662056948394,25151356629110853625134670737805995,2436495720376259463441191375532,297423793991242605182685869,297422907880871151198376626,305886274800611399536579251,305886717558497965584782004,3242866625989743285,2436545287220325404174139757238,305894538869810857854866124,866424290087629,2436545287220325404173333533390,295005647204103766481146585,116242879194,2232337407897719323949993558984027379045089,718444254030882932948745075926472785101810319791690469,2505885645013239755004593181415,111949288168,3109852876785516261938224763626,25962752079892577412450068075025131,3763642387625762865457791898348,2505862676308218966950254973678,290177175950145439869047535,2535573237251032055952305591025,3793203039553154298817187156722,696982703330798953934873850656067734213363,309517775130387494726537972,7847317129638180619183285279191570152628120604230774854398,3441152579250164479,166173459246060642724182800826098094850,13827670832345931437733634192648360555548185348,228897469204771529823324680528497305522830764159138936908358796385161015366417,170161874024153026237185287772205683480,308313424643772492255564571,170161874024153026236987067785613546269,61873392569053578320622095716912617945227818518568282826380065,297422907880734811756532516,111412482853,25475914766627096899854511486964518,208709485287821148207919912448893031210,25477232090797299414222280179225392,4594091676042728241,25477232090789476877842319741457209,4594091682484392762,319173093982479522598753084,128623920267084559830782240332973500826088066683714,163513786309909755584467315408288715591,29856974723800044570508589390009161,11374719556190340301916719900503023323338871641,23528615266908756793070460555334491,4594091650541491037,939940673576349451906257404838202282638408067878654821,19797949477422161223124238654182248,409051884000105,88860824426,1119225955967157794397414495084,113558524781,416362072011807360069441757840720851751199448410505995026202268538,2476109802076023400420111651707,96378262397,86178108286,24502240312974299003035039470785407,27747505077725803496247984981840768,3525793483219698919142050632577,275159607235239617200023450577058009988,309522350535444721643164549,34535439789602838385542,20771693327046291377819240342885259,25962752021863400147132925538177932,25962752060549764262578406019732365,3644777174263631538332431291278,102284235663,85080734083975371739776784942717375380,4110115682525797128192438834070,102284104599,297427483448143740028949401,102284432282,3179184781838709303918712460187,3654553756924295329479976162206,4594091650541360032,25151356629111296455078831629243297,25152713539559085437913798896751527,3763646032554925964266571207596,170161873994442465294372205366151091121,393664624464818,295005647150053973879329715,37634798794635295495093,116243076022,3109896407412199429333461144503,208707051418449154710689428108804527032,20771693327045553219814912639538105,25477232093217512236695176133120959,24340614867489533776569769833665472,4594223591131091906,114097165251,2232380612918848667623389499661999211779020,170161711735169264629319059953418900434,2608842839325950423730545251720269286078237905797022234921293861776613002510767098,233961733657485311404559318023930745854,29856974740725743986936154312676351]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 68641309404528272608046968855240696774376218915450523262491219829495994238582458897703048782133927664741782247173099359772047494064151740330334492807470883585135004758607373442338723074461646263840016185284743499686162826215304724986395502673048161438011032238219514021165573899625559379310381993613781452070025333896456339946635321635096951135399169835591840182473341123211402995272651338585198585993044572841690905788605994985333293651639456593036502832298761609463152025677742162646219613456560222547881551777035928150131385157831716006574907168197371620102730164889621860087817272464651140025953963584541036333606036005494583368814687403081728203763910383007985020736000008553172578344873409174385795760642120192181281612274943204749059524826888012375336894743236523126498223303271611739121611579531463379361853631615013526577371362047672318275111758882850017887434907534658554708161508823318030640603215892077918041703947514653597350031861280126400948737055049636153105663032788601590068948637287601595424585962095689703114407434042567652842057213634467197872731291982243538432972820159004464769316584480625997917141410549945575379576156434792221539338050345569149144126878711867547182913201829972510142493969644870390091126297507435721911543544784706466344483084469840248269317736598296173545770461168044453992369744597988345510582360734522204358949817242558632347619733885129864536886139081370448977255101975448683698482792461050793555994140868311986034101934889471910512674913764095376658824502465849598401211729514848784550195314262080232277652755157816223184838631554649016892875093271009123454157276631405291611845125347127883287438970106613147956797364545401361676550713162680787835805803233285755622568074659156525893871003039373799103755441166959429324270346653363709918692421959384212786686854437457018168653404148291649818638497440478258423758064076063104333947973927606559850710388688427646937165477577112582785344992975468395492918192487660727950268284754538202653963432598631534714160716931501363413193927356407837777698377736568866331676138183997320955721703793798168279944478064077426905292239809200746290372645038556273202088650293628861118660088831911276018022037325113801171411873892142003938944826480698666794706696068040760212922860849122924554468780952107340621148362286198238091872366454301740377996976494548300368317732530927677506103028339546826995831682726092206622502262951644052393522579915544813128733959038237947460078598225765124965052750537464949320691211094785524533443143550713372174547198972896359227168748324099224693584745822261511600711577226102131623810460014306496831858187266883003220618890533805314606638448165944358457293921927291723120850887147931791834973243700746899733560707640258421848847335080932544384993441344527484419771327428011174381249398921613416782347072538207265202920988745333510071045244891606012949797011066179100534602384365179174185021047899617645720263614281612030121921911345975690389458947530540460987242378746669384731048484141651428822823337722681683419854877051502306231119639410366386922635763998389532006778901251396408024535316099235353378325523629109041025334172800068039472773542066580217954370664150390885569336068593226530516867233731856646866290778004552173464574526984649002452037320384301285876953768527952243649512754469707426694807065357247322634)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3783414369257986177419018441746,149812393067934484545755346517851862398563823555624,61873392563066171621756529241284771574788738150411482478580782,76740315713450163893808563567314695915961174387963544514991161,1372184012270967280874837172089093773988923,28272963881133101237344258654153254768879697692056203344011902169360798882,3783299521305122776650426029220,3783422831886387513202363536549,309521760167576768899454128,1017785367151666189635756146809594018165191938579272891,19959772941322316965993508047918271,139584379366319605018482480407232486402350058804418,231611346781564979109510042720787854500846051878507812134480137010104356476116,939944328311675563910648229450047211933729727422829784,466224338867417,3783299521305122741461758973147,3050387024349290319090063152348,18287661981695822283105577121369513093571712229,1050918900630157589959653741283511681586421,17039163293761149720023942347767640403063280887,253898207106860092091256152391807767806,25476618072538994457226647624914180,3477198938120852741,309521760167486577535751431,3451282953448132652975926612629076343819786378994322673259346821813526,4486009690011669783,18287988691320952312292807987228170134431372579,1881881652057082074984403113256,33588740009584300080734222559909162,33589928436858160046114411447227691,404832893140560918988003126329647032741656253685835001468240172335,42188219043496532716003475033504537404226901556419330208394812355620083002,1119215073272697198016157259076,295012731510465797989471557,1393962082699073473411617487997906635920710,51428221694623856765162462051616538252709627239740316595426773,20771653708129330714904572409157081,1499435544354755170935528471502490726845050777582904201659876969144770728268556508642696828407,297427483448145943615608313,19959772941317003943381522643097082,3367459260879326738659706279420,1938453072505124126963317885601132298507773,1938453081591722862397926500183382562575871]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5083765831519953715643692682010707475269804693150534650386312600214534569103103401478416857795590675338646127617500728412821193500908041616240589702661526294004980370366177878075453527901717325537217077825779631384141877022005403966659732242582708808755730542179126311704572121567334628936400441258570879371098522016759185875539240539296305892172825008406858630553284712013657728059697665351854391046866279271625618666078170970694217513677119934158578387350518191359335659921416182874415156264411804713188306316759183217418757224371921824523455806890787335974410839529457873708544591883798234721254792401850114486695576086486964780387854974799928529752913358245265445123506191094051128163043249826710055500612610849578165022745542526009748529991709453525332568707748169711228747342808386940061825586039179265401972091804263534728708733087767645459018021566273614016509114809934609836467348088777153058948681069366754209597289173165837158138475920132025579380185499774433412893595631005389980140121889448012089724626323581536630932326217602368113557892469320658528367603824758626334397962312189006145078761758751528901069196622894772951528365704948666221296983616676046174099029998585433735859141724321993634860472844369289424688434363392023942813050295392202017745071645288934006168593187772817180488679463390878079043713886546558065836861339220788065305105585808894091836047703411937173937969783686868732150723360250995353734878161611956064605582898143421564801877181457582436135893477425388534124884841812353400836123458781924614226887761068307452806214582923295936450993907444379320841483168439501040433510896990418691464307566269350514848107973464231899545479658383238490828008911560595452647437675096632096564962430132115523304676144916817198298478361231429186575542171309957076157534424473175559508070365608985110930455650185100125138330240457077923376856782767643885307467742766781367901943100016892583185922188929338257087169008380727593796797691838574194849049908199320460094047353080593224604271902025615549518396994975441118060541874048680516313550125952636113675322149271564251889091438502623129121444912133753738892216005133498290364382787981372854995728073944646188333777764895954189857444622167634752368246214403153366977539818043778522689915804681920955557015433876349057406251560855746590411786292065540193897896443119748823417464458685919009716138043871370932011942990542717966574465866912227368697399250511764847097756371782130970435617846726335432843498841394974820738971104556323632263669662061221420602381504319800509339897149227832549717756913132665083080181211255160173801696067885993469046622238474134657938706053889358192860553648721635626847791443973484255034162908717544489894195277915364845620593069164257323635351521600279562880066545539589814907853499153978233350421028018307623440148811857111454957177393503602314914039805)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [71517080667252773711042836477497358462517616805630243704313353,30993433484724132335358417040021007,4486097662754625040,301056916103073189237757458,30993433484731068329155527873435161,3477198975971038746,1050918900630157589959654407825052625442346,766337661392757037927594833567701119411178455266400033,13827670832346499355112106696472461363037935394,124241377766155684332993077311018648824093279688492,28383297452984741848544967052008990804874656181100145712887481510151493506,2416739461566039048844341319559,231611788776440233395454848225732619674011997225145069015212606594604046653372,28272950399514264257202652059604982254672979278315837809392149455617038307,127330170330369114971067614541018890367060576138154255730367632249241570500482254397937663]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 719488779526957306160774261320811282537614847521356497161358039131886022338141254397734412285160864056314024252392059300409508238059311666647500815157003740289119895025672276190936001720183569292854237487737818349878246663237201062415295250373167523811733168290584779738104489026611797715125814274531408620262545468487943411905408291102860657973796698770689340533962855209951480558020981770723091280498900682051883816779017625603316329268304651610822613717723594235066652843543168772185141303483880023518872417120529640499367854629800164267510804811191333894268333630732733569298981577661380443869974745074971455421301288042105240685049905958734795242718413150824269311787361578119379410765885169559120795889375046454764549499162208531499667324593336384281987622938749594212240002468506872574956663495748950808139736305994316878261554936621594993974920660042231823025964074381623135909159540496354659025883800575475926998178203529530723580100699211139793484777070778613751978756147665159680002382904232306225570413984745013764921726079599509148962393863376486928608684578046422796026352348483294845842505098010780179957579512621707583516826724447585511325496771788641836047403957573720977366799667975848150656269505499119579371508530667800004380382125592234624128686771898964717986611321911190771015364321606627291451535892399927500228660428893252217674598008965074897590903498615272929436012489616743157388174647842229387561553995632875479534101113306424414723471666450062363930034239354407175430123554526230486419233014142217592029804920495217306826115246052245927202887507287694826289145461668581165311571135618977498962993946188496363153329501612786538915317476499366303035461940383785405772518410286867397796372669862789300480924982170970209595743315127115673245021593710827309588918114262266083303503163914743067130719559823756967981524576378290181099540407650943154923323476352406930307681595450039481015191958417766853281912099176022982334564589229916686760546343454588545147306739849292656291447842007987694543132961282403539223103056060099265669862366185112532017209374491320443572292380174257323960119964743487801407203139056619279062636589844169900803926972339491805505807162094668133719474574966101556029782161077379180782365663470504847033777242726708927550228610277785011481008552710332957999141531726983169254682994979386304639080115769827556870822303135609986763378148428440501728936942275748936168654162286961673554598312120542182739593219105867454062146168470270238781636407963289010078390511002743732768245711096624529490369761377575772443764015494495891105323906386191091059927262088868326938372901743768803025549912045954019490516009984880668608741156036428777559728979495514419257807924702670956749653986309576596)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [760351351489098292708709814943294513876017308159088826,33914447000181500003836463190284477,2535573237251068093545417578717,2535573237251068093537361271006,1881862309540845713086858631413,2505820363165887938671947782393,631635859755516942799583328910709858900221,154871369754817045694243898225493186825,421298585536726236252783528483376062941193525404798940412287818170,3783298311641271234297616865726,244588336937372383563127068335669418431,139584825397561117332766095938199712906860937812421,73926702557105213579746440576509837264762679330399496209930704,167502525477800362327216208234809530834,2535602259293131100622416812504,766338759882885833803863930556982571459563219703470590,170157411299761297377436361581273029119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9178940816440716671805232317805905470782581275127933698656742039146299812410175200610443132044805274242229611130571193520652615221703972757390693667743256525676938705356810360615828790932995833502908988140162844084263223853886088302206090783655274060347674551471462344733236566338135839538954309811215191225513508883663404230284027744225788186888636980580911040252959758964409780948449772589571579244048506576575233068633019977765713224600748314678165006232802373042157696034053452503680395774425374510185673306021430261189133509195416185951764049528918344526488426724077305414190313261765132547595425650482045802091447499658566562313464078334631051109057070128140629091684153138815277054627000657504425283724677464001854282263545907833715232639621560708732428665870393155374615743803134533808717319604930280274417793649619201024953998243298838498134410831172008847579828912767575035478129531861399899886549636582810413382211350796390183732384497346726771968020733342856137710391587039132403301104652418554859632643232119012188796407380228308628407158089074150573534682594934173741809872145284750561352366971986390081655790988674949485118198545728881007125097556210047203308994819276627971460911251222507291164712667937273805695243149489780827893280678806767595112043752686402495423307385862204963578207217402787395752756312083759794308223307241237943118793345975453928324862669155450248561016999726060825667128146924541505219763645100913314339975132890351851417059081420530965870247449576060979184767004076084585938181505698362915258632513107023519159480199053181525238086288806415886003214044469508612433747973908537144949033668489571687209547103314046891393935283172907419954939648391190125104275487382089672875053194471336643577578529105802341788369140079346513166664668778956902528704596762037681066173186108450985027155061857797270411491942956618512133779976021145412160242703251588592390186095450559959785143067981094846999106753329310076867660425886959498844464662897892645370417211402339503446298705601451978084751137442289603200432757021514073346045915590555689652600517993943681549238975541564562045452941899805184249613029353116215422725179458965130048136099833578642908863493908313420997707800603261482384482322541023671544936103827139146534816116235588672781582304747676651241246828328781811253461355746413590977302511255399510740423597326401477926309674171909630132099706169801668005616697971481575383572243928928082019453967074441497742825677463935424843795173617312921453607528070928541273201940600723838008493562060616590677076096701521613087673016404200009358568382783543531069250591997667644391066384968943580421955440997757167758351951328530512034758371900414187877801705038810966345861003450531196305628688153088752765923177927225286153867432)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [302259497341767508787403454,167503093424890599385280950127148833483,241813648722548677512272588,139584379366319605018482480407232486402350058805966,6228798273957123927831963365553599222081908533002146585359,84413118002228051727808036518541368085,3424318069866360257040371472158762485009996903368921212476523801385894,7761356311791987652208357748317771480429927339,70525973893202126464082499475122044322338947111892,3356896807822147553707516097344574369835210480529951223052307502013407,128285999206293421967499262680810200043,295005647204031198442167277,101171694495428899642239393653803387534509194208184986135467221515620105121733212010816799653317024767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 170790267621837942038115691561175198334077501928424595049010671043097321485797526900631181327334650484714873703146549476126350971638895037370543967249223875100282128266689991107721872695278509000751088664227398028552090492365241188007293903495642936803098961644385909710869851437242512615928246782913557851976145418844519778197437410053662369596121616035854380640217922162388320371765575010341704976835871877787156631622145506315300356315090637554917805240458899820495651945933143588264061427598292920560064589726569232451857127846058559002520253632118762053358573417285323094519726758421110698691655744191293604614506439973594017505864016765747464495449556775730836528889778450975823000305655436770748120706525830467288498156386703197142576881325019677067879961142107018209241079287203272280869536705057527968695430570229106966913096753288663626936864291855787049230710943808837216895645709126693922976242628895107695560798781012227349548141249353475031615766787266352897804012555769968883933821369163736195129366865302124897315108133751207764920102213970155065863369896379247829206811285532127861026296997155918736677218937475019514549858174536657123961022821085747282773232755694365741984790572390845660397806238523730409125257353209726791380621473230691710631351151579305611788734504403021380351321685035386880310753644597524537914141797457362038612318389654795715221100263164988509426508023237642581103193040612935977688313969816603549758847939753489045897868456092888676353345669057962659017248261376145697475455918355585113732289616426645855849557852981342449940821731893628922023779786518860315897015598967366169129739380040173533892430467019704458083276152939731687261292530224325489532023975825671261129625360142029978140355755024319533027092808680601590737479326855018273716062515668283957078528993049757007649266312263606843865778035777517610102843883076364719847767379545471311798825216555469991040728309854596256799257751638881008938556687868359886607559332142457728770934416648650173571208886636977035090276441219425539452731756360286525338164643973822587735898228221220431119435267423326787024834627047157745548497382147817407263838755485277792459296503011220071469176257844224873551563851450569422220593746897143389085326378034008457730527423644466484448625990170994087852770678617115204203002309913880935376297354167948859091111334203195069934831635010563805756850564944815148833633730072569936999301519632336682115434799516291637386650951498524831014410101966129599111109530238281070151363428402508453481960583023592286792946554925297863878556003218658179638798547651607405218871859051825919092778274560099613222375111450044810214484928778485982622089131415914278523692503061165986169404655458445939233153340479365700877213999719460)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [16414742426208287731836949072463892422898228313,28272963879487597464753556985908999433741947108321556094467065484808199272,3654553757219371163867393498217,760351351801406729468267760772103767387648839048404301,275170398715242333786177991446789266767,370938723545171805569246619412827845333249057264294511246094994103395732430211,84415876667405124492317482042158128524,1897367392159831949888451745704999261582930074105728195300366557013311228641975760,4110115689610211649191362960850,5709606074459535380182459239084295231383182803,5709606074459535370278938924801253032190189012,23192492439709280234985607465188094010370676774468717732051335256561509166558164721115,12750566080590915121267122786559271748404740957378551297118189144496257214610955957704586913816053,19959772940112653781089466627333624,297430878405763610013015545,297430878405763593099419130,1017785366616355738090219906142231510751457555552050687]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5504289589831384545712129806405539213941308880694779428623565184521927509368573257142414910929744579831594331718630974425469825017812396910480913611570121232306528983357168351110590516018907440831500815443741657217116501977642277324827076073736725349733890341136646507022467862482755183923821785038453795467002831304678084674091247805156981905843962885441093420062886860291236061688346596956131661894296413812276134385497647075977989939064512770152062952657367886975990761074289449351512497592577109347774413308706491128682255438338194894637044109242355903275651896816742897808326494648996211657637910007312093082927951324050296069663145066437421104615040410239997815353908021745168288994620474225847686538767600634420876734769025852689750575482482905035077783606372626259454469098794787338329124771567225936779316401946515802003406797794799678711182487001973525353353216992417071766020826591292187604903853570106250076101239077087185623638199381754914727421353405438735707669571007070894858053939463016700779902655975013471209915001212689011742896834961379671091499664263167523239661866986103371259868164899652026203286473646906482884576132479718030475302727695447850986459950218604057717022390247045833748400056516071361509143144193346638250036569171006417656182277774359471362899640626727512703260811788719274045036701340048284182950860485322511835191659568786583208019341795273519059028101384331992548983475552209643140818932068565839801252895809273346652494541781013914175544803143667488265133287316883469771936528842055600879474787168976154435202061058649740358323941652567916820291817399577401755041725028635320684173516947686736257986987273681486648362531774924547290188503305892776810805937858712611305037513961497992704976218211094406154273621610281065202355481948079556153982321033681111200009511056547698256702732399444081660935353763076097190953620622871754041185919940363508310254681460823439425059802727403019246256799260217915056838520147974570480012973912422135830643414878530839760391408090905348289940433985493921660133298981400680961176239653207667863226645793273314489484362476138555985454123658500147449623083309660321445414109371362664026895209074506194393939945198196015483217813071565989699000049983939048464081205464464079696956932754746484060998982220894876681500413015941492266714622156387125662255074494089777178521557063039134157664855606023675764810553222880685040335587714972763439737399590128506371417693691924530807487522167771149459800156664430346644683675631144312786534819311608148404359818429965411390234788444495736515967001993024320417536590736779146644542007304391208695181071914718407420851204136599658748777106964469116712877309590620694710878088136149561791156213008154606955640009085566831214267503212685312517)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10152016800359315459535458320917568957931147389445979676167,921985396014036066592049157471427003081497150840282944,1306842482686674560739834924410255950454595,163510459925399230635826608529085013834,3763492480381408776066027921227,3424318064643468124653237196527841497195128338203559688695280518995795,3424318069866188596580033957828853286209375829262215876867304608145268,3424318069866188596580033779221443870104936458279200882268858169073582,24989077542822864908519854834622383,898039056838466172794908729166655872321888240260259764,28272977354524015633589800383225050544533568608064057941522285575447420922,13827801532682143024047942046662374452480253948,13827801528694377887194546457522848121933602815]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2158200970854388093509016863033865631930348499950881395439328569384987388709503606584889550945687338358869098461694248501670261897693699402368664067883082906980230719466752450090021501612897416082173569175341174521018015761455275049380723492406017310502030255001744652968293863785426387280759613316504413611799357216903588887396530998988166543575759104030558168706803223179164662322426873530162726770736434553787505782870548945417612834821709830509088990426773293055902919121462844967385782856441940766306846868855468809908851236956036464275613967667760780893459668682038299356598608591524673632926282347248078600651112052911903064164696765622216292177119733708181939796732200722082341246687264221980059351288445847169260646426574855669029822311250965730279768791871893941425490621778713139657274566049098516598278638877563195943777793015202222862372636893387310817838469505360664231456544106999395884199770238117974408117200461525960115362673252012737249185468240535357558551517210999659586811968935775344124208787876381584678899668642433317730348887510852340162010454787802881406165943518403267305068561382818880264450131384096895380123026264951997957636979813866466149190438650940034787980302862052683478038572202398845024886620436212746022577815535453228351007713149169396153025837632816290542706258991240058303449480236968213700280116698546495723913981012860746382980183422685343373605884150094220237524058991656483666918658242523334929813660206173372537394194113005308075966370477094853285883486511684111200395773398477950020705660416756829656385966252854703199745520260258932744302994945388292903019988672957689971316159371007282537355689358842128834047489498538142969442947514609529653098228193800261503454799233940373760193731488692839094914322483508307562408553250935161638925050963323466483317026399751913190103059035561791711037414625773769529664426844019462224246054058068645556243997921550136464267297110927174943448933190171163329123520790213102672723096313986133290029038225609584013489222386875142134687943069326142101847613843034905023372004340923342760490939896122801605434043968947736003361718353345559183649108395184855138754029209252039556755437644507240032670749575663727342271318015922364541848622693099578307723291110900501067749346133821577771929988142519839004035450177977159884267297843672836939574595440018641307885295680142677395989961131655866827028692974505369918213343439052792390959186757855924457571579133492371166990714224384396151305773305656216181859762670036232559613723844114823308757734315529945075269774139967169492430362029786218861911847171432305118320407816875286841343840409340743561716441140082403490426604143700939289773684093721207507486772577137954379812367970252085677278799256265690015579592616281900029)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [7552895385046432921142830876600434924693680723615076491390,46408163583877311761307668623887937608645698560274,6228798273957123911495086683359090686157667858626571575590,10054068741459924416755323738324105506466347553679563727167,51026315460256758859758850296749676454933869127364926593999212,2476135189665971407406328553837,3070293205454462146271476523374,253892933046530586921427729203942367608,51026315460256758859758850296912005062453011109520386812715470,566723779667460839084347384399076345807971764838366931557656159586307482319722811397836801403225543451135]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 58186515416519357059687492799601998129289240267628825581063459341812865637230026010100637080972231444202778886353825019275398261861047234278171482054866629286724973304875894974838889490193229483833780093260474970169228083761903894535587725632538170313290779204126857553685345404467519415780362724185256093635137035700260807837421923633819232592336835299406078390370710464152896066745362587114949469085350927570610524124273502082570310185739743933818369426360298972795685717665327233893608149408213908684399396139257824720145275569153677106255512231246753203485204564229735515939854174446279359115249369050739199787004981907197808859886664962865184828605632899318780500423750132715188305350865399231793798767097006837629430877526431653021353489549338686298815775925226605974756714848417550623041675276307691408579299328029721427771526806914981319838514830792358108597956413589358724067843532220413230472465851559848572625569125952657411267305873756824190549185629071398060985284959609909541363018365564059010641809786012496318219502118094768821780413341207953244081744026057190166339241102040498025293503428572267803275780047990404955255007454625853955827282512856310486315633442428638401487672164425442412114449442166642621535128934652451849023244871870452972967407486391923561631410354109831069770061646797063064165096525328443672004405364232361762877219067483995610763609479390950707227567891706337505526294182736936754596241465264436899623668130313544699486996218995313432227005710855633069998173136891151336075280454249438546651654519696930565999041210251481411514687101099575310193768935714524048612082170414628192432476844624258184542094811381801172384137769231583684251275094394583597760978502974066130021025933758404931267932531428741817339326431185172033380173650352827638579708649447031693440561513895268897301555270944393181234686330738308263658173565144348067560767462181490977648143223962927469943287814691798173752814346560106877674117145877784622229813084103833713256856582274734631890712795763957530016379469086458707048276288258851643915003364657504594642145103576045367285434578740621321630694037066130133587487592025358700091335885985453578905563830686042544196382580345666636307334484425073019258475625338204018518704483584445846500793941468296425069384598965481698334947039040332464517315988502625124205087718419891943068883368491403020235461291337748366399630849665275397342071676491918208945629593695278388542337515781135177686443706272684427499274172335367443574637434777360723709372891886596013695761928857176540691736448195767686676359567183264981810575393692024571913899240860724767871903701152487403464221177330604249145360464143687066396902546993114813493232174602108754761301715460964457520125)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3179184782133785138306129797705,696982703006201152764478089066827624718924,760351351801406724151355777632440275772420597927027279,297422907880871151735382615,229719520423795522978685529,691528879727753558064454976525493576049321,3179184782133857213492353770154,696982703330798934585419080196373282267821,393664624534206,409780054101416315739463857463011981631360812354787229618718614216,92084639532657286941622992595053915622554050405069,3387266301803076757033658819282,11107110622448522971676940747050432089029223124,139944491445850604175865709458556928783376467895004,6228798273957123911495751297356983144094119762156711748498,82361018737247148708852523962244730106878164909761960424514461,2971255582984216922732542436254,134472423808343525672424440559435052600113256473504,42186898001172725693157311983220841102262593253715476295625321360168756186,927354948143685949248848427164005596803666114301759994028162684992648393056118571372084851348925691208703]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1961271664448236393367598362996517606910255407098263016686076035388703624633342218848159467154468958017940814548984485709146680173150282860578142209649272553609192118582931980281817572396731865134674466673806180772387904049731150916400790105006768788162288371979854606988590303198125792559056940380890717837605627542922295031362312981782978100770747069677994749612127730097783198168640442630273142743988551046110696036810583842113401231844190710433624473480863110856803771667297603074839694087745329002575948587652599411819544524587381777153390001023997733898581240709348498758045338932968435660823644292071855566880331176199898468736653940236657778811987489161506039978691759213865264564678839682474574587125042849752307561247388108534864301846215446495128249586484655595615050387129596585659279627432430010821780976291481734543566675461476373544974813440083368405342933405610266412237210752909500580494311033933469152686468159527698951953253355532958711024115292133312843088133879131127381985733915482113572324504542824939328241163115293145817812074130549930271892680668175069340733261455228797524796066922786094324806956626721249031086625661358314996416476792239535152529420508026088456846244698203393327068535828593563668646809437634685850453928612532437803989323332277648439116101024921027335682841807456467496557424969166103031099729628367377431672509387579085189317916638086562200171734249285938386662499946402953206903921842720854702220846152797263548292083617818459145910092636951656567257431551784655259825260813623061119195896575319171673002651919860038696640919084291906389846083015917237731835802026130317342123351395961413960271440029020253993511823793588411574618043591455444213748093574582513774572472879940294875849440184039019134639259568030702839205049803845933777495166901169887637045331471546807598437626669766439707247387904513894326901524576370308919016344025786474831241908285456522482687291880474179459851322126477616842692149797266853924666634215058866346771553330880784365677487235297600259372351557085354713880694289147501754461960769841576446800978295087779791273362592139586257158767914292673688440902826720972384359227599648179125354012554745588896361979409030306875873043948458402621171429548197642155705357948097763186342496992409108902083080793397192248846702829882191394865493758167689480004108138332090166954183928598093948002701265422574630754746761586720730308038157754837260474728613333061555340047156908023107206683178304211419892385761416148326007539777169693421979908312195055801939422955917652434784107396640611252647534691723093043736469028836090878862033499757143445481245301827945818702491438492321795862279392605530402726252957429034811268590983935615483736211959468705224387271371708936632250095947736273885957906478668453373)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25151356629110853607109273890432035,3525928884092159442530753193156,9736121175700384762275386838557896,760351351801406724815969775524898212224324128067200263,642530212165224627797439172829179458299240,305894982708748277759354228,168167301239736807164546599860404266367,760351351801406699560556478385074163294239213910664702,2436495720376259463441191380479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2507943386099420039835893856620758991056909431229649802205107301080905112690534029322406348342345704867460947925026803278083835504867611735810449092924519679602329348023750727229129906910685305751887104350728058831233367755140940669244985332427779002144846188454636488594837634028837799743064055078019013399326264321497147647362410174358215149337001922098415688139482325897557129870354805171280110937902185189155293029080974610635784680825090566450829646552354792365708552695615744323073795911912932126048987254258504170302266140211053278378516785925369010494649861015285917669031154451113054283853634041999795720577143389964609677117920320654427743159623285354108606841876201021984407797727442997632107998264000814461626065689108540304130525591064045420927077263422198407236981947535715313416659827780648823917401864789328270346107602253647811076755972482974667815664469368742299266989369847227342424164660485362351870157751552484394205637781770261999090145162600184130332489318715948133292110317819314099842530537497105809789045487099947826903343337301907935971727312893734730372211547165778955922352889763350216864076434141541072702753227973279083489064719721018277580222927150216857997349364538715630425358297657041845962109828158278705268491065973760400413796358522186110209849789126553354490280319913417169290671723058936701626632591368973504301946300219459797668025431310943412751385101567475357435632363253835027485811625109619465131134356417998949349835996943037053815399284993237198691916665686817676326976443804630626815315820895271898336500503573816638134534468406279015486099180091333791673583103563299650431028331451835187527494727358216543588394950894058958933473468705429658265265116111305911309738278467445293840636565682479326288990205222328703963358234398053538446425722367057872181193074376510599098580246131257863165552931130554563353413666085463384922124331875899127583963145986279816116781318892218861709742510056597951672911834366667819464111201542425495440453666769369563103093439165913383758974069179014291674906856906819761948730090188391022314873633797916843605137248765689561966041111475775533554803149438959218624204817674207952567989804828580572737411588331748698449071856882676597414044502877884590085066927329393001861310775496384377183363368975874721238267828778725098882282145100650012525653944360158404835068366789889362319510340482431834628039172337297805398233607144061349414960596328385235062359490542116298903652217443499147789731937001707686559463359529926733824661340479817713220964805033439741053078495240729027778570130599481974773946862076115515827078722275420308833944399927815742760174540109377538024435796360630568529466273060863323473109384833740826241809595998267759550522152874477858899290723238614696987637317852)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2436495720818999346603846379008,2505891689642337900718505698819,3525934945692532314654112884409,301058836564314606005331642,92816327124195153754950739571480751433434415408875,75110144782981227075068746440690280178,6277865082452712311009648246244630455131629139576640251640,64475022584011598543288648080481494781,27941585644010642959960154733338110163112041536726793437411812076646475543,2060145022143449308805405746968,7552904366339548134841564418568367107330819410868487235376,7552904366339548134830928322823659366646291874700294268724,9898935108905744071087423971829561,416362071693102165461643067717376280497410022695572938183265920915,170161874024156654785567615723463649183,112484329376,631635856185367139739608831080037912553379,642528218485460509437607453847659352500148,170161874024157863711621393336489617334,170161874024157863711621393337290663865,2582563900855975156711954789024785302113642744962482190841954661903749671269710407288816507460286565082129948579311036398,228897801257010608563779718106158549736893978851853985215488581952149312677887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 24107791598949442132610719288804123577594264965371904958577634952972136317081279545752841491407981429487946612713621536806488831336573058426160454332926587672238951072152981694918561145112749268827054397568980068948744959956126494576188774748645910771183147587837557730635879561830721374995168816481839453494220572733587746772032147310643429341619256785163017105928207073850962286501307692408710321058060348232346501593774193309471938786964239055045126909275747649662540782724825113256903442530958928613015394869041461237330418373078147548811266602202424032877331097799232724136237980571570355175258358982750178226082442386137184847898862283106074527149774883418356759309332792805351172438674692063716567535206816327648006834252479700681193049738760877481034427897978143368816386480821197425579242266437017226535429924191528956865636068659042521465908154135460589570727355833455920752356648886890014402179321781544317379149477785591482887211114247489583947609503031998907039149873169199706347641751295053196291223807579933349883805319193084238701890256643663583154241332854170741868657578985625808453193373927835611866096798175452787557699814584153889092304188141920678106974185492652391931561476778957004093767197479067147480895074183021192872271014201568372480570091023045351730770296729704222988846117547180150736003043929778186345346627428416205418186245839515136260232775711684020664677299487753984424999392198850712592303758650625629895612012101490630973678236513641038219577502926711115694239623770308455973159952824307933603253450262473924484021271545568813702334924303647347914392170216301709477619941736824668147305976136660189434340975402533981598484406182539669544261090392057454542941923631160458037022700984850533770143850019090780792577249609041035829876467005758186457933728466546042109514785034858130595905231419464885698493024104527090495463313935409350024923478401571832057650733324442316033869802073460656613969562849453500130294125173730570155510090612054896702963186331885628477015847280278437780519868322380660329497624889716193368559149622244178886561861624880997892796286947789551040539449677368908074032196299143583822537436791733361599969445044140194558571866689988244263205815562837014867431532634338096064085612282591699131238044311330971480342184215974010209357258087055910678392493580180743438090750241216857142380719688272907437251428649675759950298943383636484103076065730086477351751297041994318472540566535718808465985247507456582766527020159339249686623792218162579851371384955759995958176031532733328379546404193233236188420154850563453132339080027591846306469852133989050086585958273998387328491299853726557448742153517656018629968825145762048787011062064121503558078687027995955361608775305947978569314944528935021459719482976251963484064017826528)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6204278345303269706094906743129731985461749189396508092443,231611347051205587613308938611718626118437552097742921354315172321247991081168,3070196483124643542324197959889,6032555033817968320393978099551198423353704600146063305162,754364311057813409748440761015656234503561901103294932,102284044757,1355847790628334278319759990412968346429919,68906742532367003470782362814153065371735165931984148538993581627381211168683465006808528941958998510,49215542955734339721549280282672643882873158795885619341863423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37737755294005661623040737308069723600426541061668026111207582756332695375226185350229490348586309897849185462145140792360244598175114703021449180091414403588206338676490781393465096639375551861957850822176660194615209873933956016114917988689274194251842738656843209171192050886545668619760667208474549369083252167579184833954245576186439425850794061285770729254491693109472450083741765709560087698454918221846699372357436278154262134719443718059373664063784443119221160581820073076428296698890403669813525642535710244768003641718279451030358953072418288241417617225383087272219054340767519737773470330232195288813423880084447436919712568228586182128597347647644813766642299838113556939064016946624142048540398753864016577463357927763207446004500041690732094931735855063145967065781827635847047846670683090850572597362037599775133345093653368173641276029525135228509458033286945124010153631106465462652980662866633661935895265155810775921942797495566324603119079122878008880457308264577755353935626620480076396485792479486378326866345303038825415294759200522141111834222619983956075807898815543403503129646714347204610082220212689450491932942660496094184456998333264280871016774145981709505954253707494055869134780902119228361957224537681066843214441571641083171052325410314318629105173284469705424078132329424740809752264082698243940929986733559400219631234676150835235581824557189724954728096318242415475636185417653198753009508174144847661042155870702610130265897920374243349921153166218265410364133191851946471090349353777572240702867433806635064955813635959934552382626231869496544582632062923877471205419803837152788235441400115424161521835636038631934643858765274007433341383777068701602884892468701313559386499266647307210474611701227189650185825657254542623336701036392771388238722041383700526117029761301152817876501635801106891248711217484208747925049035987652444489163358429285052176469298728011144914242144130807740259075794769825260225018435647386557441015705547009758586022263978769773434328013791010686538628392775907339206603744946605112937867096779372350492684736927393132312143639602063009991215648260267531650378340268073594023604593665972659630703348467127752954703369508225432100126886030002629816776338165690918887838907789923613359673509723482837243194387463580775257798471815540320945940052043117082661642168926948557406084048569497756047416384642757223902527573237756748161249803401787030971406756515724537395629544516653770567922567526978624542124511540058637723960153671464114054722924745405321801167370960839185659584634189114762284685067676858711294517688615611697981711730754490048058772138628150690418846706267077007771353987471534895240888210038004957285435058745223407843320463256907406054713812434530865149)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [115170388527,112546733174202968273068395016123678966299329735220,26566410312165588838980,736395878151607460317977225280410173093222797286484654,75109738728690418756195016480969271983,462825229948708322984861304081945560263346,588049140975613677539383123599038117718725,308310620360366529175759558,3070196483567473486485089397447,29856974723800044552443613613894345,1393966072005861603024280199687984817613528,228897469595735185923697294744476499547232515255584164504183557258223444470513,6032555033817879111944075307004553995106590579521250831343,1434227515756234783284736632155273937366903439433974843627640530669234805619616153530392226815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 206673124116287339533781509061167805154136645772130717742836230106113359562795488058534452021377695073176509722237000983555335572384770849507084594374902201078386836942801103122545219626067651399602164011995268543068943681088009680131347414612316570517156837000424625450166690350524225818931934443239057917534356932906374939813320967872369513992763951962447173756172637541784989824116129768586945132420180026401183934386698377161764916593466691576167028865598547857762646583458790073590968587329415100055337363524658773897603768279242764445137969790765491985674134165000292607680968642312968469536712364331688617732349768807125796235535918113765540650222312467367901418654215763226649060537201560272302232587238785063008311686162072951646724608642514574330027092564138281482525644704508560146309916344882827695589949853604141913204475256246102403386943772135098376276137798426896516328783833046678048953171158005611503345222532024233745422442611015866453789502759859291107667497414460825196378899666978092937550660742160242911072485133419972943150268117983559021405002712700801098534832142833687276282607165562968515881507466043907528974587357578135989382460945403821918811916124085990764769820312780241439102551398893544226296125860793401067343247009326614081861251145933920102468233413565055726069310744693355077733659489604094556086842303300273166784067511587347670222721482539039236738383217514737589602169659788952884784029384906102370202698913613699367669179917687812286704281601354916156624317891760007331138096260508381037859461709401279851762508395386078648053798003171953092636314236133916859750667660704399705766621478877991897244689710688202862991647013305218226689890768944366727919175696145715091138260961190607377637219844186082880928550840911494463897030039999867545771346735076731571697055344245776631322178340483264831162980252958190918426522798821151827198928481095878546235652872793915396610404330304807063917871069685520187788827799002567091255295764478176708500255252682521433127198570204579719159332110637479196580023434838431286723631922215903741473606705552548354431791464357466744848263246514199213827583779796472012840445910051500645499659952008656518587669292398196609947249303876913013089649617499176224723194852290537711070775122416487001965632258713603752808784152645577289712729395329717967403159753804288116306672176507970295151048274538497587665184434035401430175154020333565419126064606427542820148919140749617704831636282597492536021712474659811346781214752100277268398415763049343679538080676244795758716284231051416936510954399179907665678205236542910946161001919299098211264189295705608903061740275598968255352221206411782906513135106658844745752045955589547753945926996976841698362075784993180581663878368040793500328470703383369101624396)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [338266019788693096095796388890112012640616152906509329,170161874024153026237221331964535843862,459410703171527897864088725,459410703171552091414867095,459410703171527889273859225,736395878151596571282235755249579345105784980703718649,3050406367162404153156858981627,3050559900741495211062046665980,496991795516798685240501984228469426582166464649467769620381740333,275169100621086468684727550585928592686,205913191766218338348631051373824277072012981843855485112977082047581314980450204233248055,50825448204724385075316105035207031129618593753111287405915601,111411244498,86177918419,4594197249559834068,28162535937937541490540667218460705653026089338109165280028747414954225138,230707494363109868713281832812881866945586135015031439817017010826454099734015]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 16341495158032510566694990768861456561025046615696888740519369260228445875563309838254338427423004779713914067446845708253642215814925159382268493069270129401699196725774392907110403779152142075130668975439816357268619997626276595651635514737425609497736632671368384853835940550589529676378780845454537836199208357314504036937617527465375142843705582134561665536249865757547590108010808095610085832257568011354147767911166489281142954630153470738588557657816071852830247708414197705637626781957360750103169632852766924866807329439914976006294594495150672246505648733805854922947083995634425357297480076117257178757757225858831896980800366340397939937806171203298226289877195134332473839530873325615411546476424321098871805337727723215795638693265323225035756844118963313795579605083516719643794211961329180663392793282047560073188861105680083894082831313672766620210558032516427003677043289079560307867491322425723414301030896545878863247227522145401981017955864869241162030743415863348059556293160394771857053681552380873355704968727291164181771038015023098477795803594755039377617034618557157686576785146437602423160603206327730855563023165493411894962925495966889030879595826799602691172499300046500740466888463148291510194852373669299297334209770831446594622409151442176243475078629038947451392603719460519680638178356650867136668156314322212414320344053297310987021953616979303851422129354238770997094769731417088971022979075021627253317474986332579193333093290810670633565285940593330991250076826256409423220372632666628103253787946521146320210213435857978391691641689615126598511365122761447078351721780465321836953641318517281424199777557350728921969260758715075794099037089541302014258666657366756063363172018650984721167559397523139174652473439122365887034808349214253659464743070630262196882519150478745585509064578909233901395925022763085429061631586000478212204958107344015916496197718577739236512805766972203557144749125916491950382332704068200735038951050707687646156286224946579308801941782754456809023787817215118787539761495477510454247929721490009971528621913824274029098796150837667505239043532402328863834033769115304994907851814873873232436212720387091685198131090725592390944182114225177615974685908598580760347731807360878219044948801518081988204787301184978889648780997186623947701814685626792730544723920479887462250600632118522851047776964089490400298229336588488142897626030890071631769826133150316346615689560335117400715209778008722463247538601452109739939088568618520218362676929061683780987262940212564693986398415520151750250378184357672895206484781166396486294131171554254685801481544991590984993682707586636061730912228400792403789805900815560867806346668281495724028476148634623215354827977306730279093886945014450373615921807792)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2525698738978613970200258129497,85080734004733911041514707424098823808,39699302970797993635457,14317759057300646657309441740173528012445626103,83085918455395561951978647364811271929,16414649803598287703991332724895221830107541344,10928045791776695702033044507570099369010442104,89892074969673325144557132091579211561736531259317,588075061083800667375652665046339448909750,11374648752200497603515641661657830772031532997,72754704326,39993838276462363815879,104501560033977133321086949323536565204344136806348,1339500287830410285722172609260001224667085,71786506460144258936858119873542565839,2327598105857879732183733514193,1043088257598144073100963967723482340089932720924218302046329024740969448816776013190492237795,861693318118924967775916535781,1686793118514524565376696487518556362312076177941960701734661261522430098972459305354344181740,1043088257598144073100963967723478724283170708867778527750787495035833840006872795551584137205,33352554814453857911251746183210181066889296314128314087950989085942132732,510163863330490168423075329955245051581265142440554061318859534335]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5144505990630242202743722004756610526381404673442442251329313134219853861847869831406575570281760354658380584328564625271885109562943788578903007288578716623764222188832189231160439791543253740630744438293709031947758096063801301780714178038572497817282477056352827380615281046493092569995652188555033721882052417485849188746170586545025286220096528404693859472617488859410104293451432837881961548102678861093079579492419846022430167055115558467160106912721463866171813220700233839570508750153467434453792932213193643530531187569903067302928876837221056844758283425517519627147502065792512069121708017966883848691627681342465655064677365231978565347157172775136924090808426086382580269252669444001459706673073531784964192697294729207762998875223333916535049720657523621269859332404547506608396235436054849468442256779047346909587284384013842676866163519369095306440296299543688555295378136366789897571701517863346180949815200321985232373914241978915951096291787840093568683455567831376951610949735052151165500505296416071298455062562854050699947310365270741516621423575290288305355262208869012383415325897089286987200771144489024300683973036993800692972474155744863605050385950986039795386179472771696075106878377337682434630606217135901781965818858097991948884551359358167767515927992833919239922707915296270189103084533854114577822647477954020404843469018890247950594976000160533816682444019986649936114385063053208366615343377354399218419806966737165297679145251077142789866551387925719227929899159746792220443965123099860699367301400871652225978301554217980809092154539866376382590010268398155852140768413433640460922516715504406686182604872117103266257066475844238776656719368092329496044986809539622912188907100145136094886833138570272876845482309995239035566532902399282358725061378191112066157417292392820285396275712370447875060070935169907274413325289732233395955778871739418165875514568405934125355192641169162200764020246019666047541685702140903284668009595389779546259255745967853963681693931301449842553421106106500924763203853918009918614121815714886625189642309213532878981474510664079087225189076762050228115741016680405047583783881857344569421791350048663820608137139953777149625704481034981774097518211187683332773951068084749726518674793275079976261130329352675774565100871121287256114003902859184498473038311449089855265586774891769484047797753095384529942939309877300434345987334504810000154286230989628418375869189578807418338151451353315098478300599383776956222768314296508743709289636480694236024114846010160371047004992444901099129825661413939486047890876351811028301391092592338669692920940405276744451999268168346251974547081476030938777096464593236413190935485678432373191657165785055364318725419870906772895171261412)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2535534551182010452659606696107,3134635095102959861,20771653708129330138457019615293712,1181586000137374506903695000731365002883355,404843138057342658417339137341797296595675403848068407765792370985,24502270023535241852161637049774378,631635859755516942799583274856517872202031,113023103280,642528218566996242961017271830360450478388,1388506927758849805116655476276589864857940,766340952447840858277788340856658137171360380168843609,13884958819752459864219446137236846317508559041260020730014161828129125964943595191854415681073527,1851301582542492906420231016852476113367422,2218658173032206768000415510911,1393966072005861603024280199687992602734980,6106177684080208340140663816430942503834423621957669269908,696981374102783361978372380764608531018133,135204155827133928973630319557056680825087407501719,28162482013106488411858966369981572517360547701545065395703887554388865447,85080734054267234995057582657896985001,83085918475215906520611185223248294315,573444380925697239109665365754455335532455341119228131145966669807111697425121418970929594092495163011535,15543241081838085698782791513635479536962637012747876845169664745110739550557001134555,4697656367722658851951471931005652111565401009766034614061884905708822776022256770739581567112933327106093567]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 53860234666623859844203718660735298562873083698933085557059316383608824759350002028664811527432459735678113735846482418425865630175153639729744074568651289193300903779351599500276909705533290115228431282086939629743435817512124618457019463891081158126570086922377538311277668522515187632422555709084271400194209588199657706302091930231794252096468660348280353532885813647358812355782073844525055575132643918077604396968245178233553071617616614284011319496089547589477303293176079261423002090225599605014286145172902397265630211947474739029168538425702504245053679471851616403926237223520647009652466526271039308198196917862532506278911961137520133311120046106378314106648265657722746802413600015937878083075139172089598999963447589416148784333490174409222364094880028413296251457641560612427746026085174018496244193622710245766278792307858588617165558075975506871443510905574923624282530459568929215139205399983709742371372574901147593292512745459179922083418866198067132486457221197841564280387319449058053255009124609509314054094496365724032144056802222578766907601813083498038064971305471161486528168418789615309055318099460700755555956784448099238707883592153563622247019898371624701417845593161177729799729467070405226823233106654489484786938069818406148922881299175752685404768594888969353221076991833759631666894589864253374896787067565046062467940375994795419181770795146405531423296873718816040660269194771781399969027079592276396547325892119506159175804525699258692773876162229011398342994244612164756764980894687048908069626197813549091465002205034955994780286034475554231216977411027746989718260597402050486217829663159812843528835746331033367003628886887995413749245939538332906059797329920137671492066533281146765673452543316000354189344145960364625763349427527179953845148076659802350968432234236606682711384281647280151928462607347775693158149566875631330371936887619068502454795996376401023480725324926044347111992129068645153731686898405716781141057077350743717313544779069361583193188820724565446676131754845759845607709592767805225012376049754714588432728587688947887111001251547376323974272273622965983217473691404602881792788296589431658030146145185166457864578697414392307796870861123112402018241710801219927200499772890998137844571885640977916205794773928080245317119696694802437675857359043943336254698714032915607823368453253232835247215231557497048696207217282079812763547205505237395606336409543725490251283620828642003984508504395962509830602161184588447180044808377840097600066955850350864288645906769089075813064212250354982550160689305723540662125899332200896958295934687230981544317172160751233514327431141978230392870585776746767275002441770537832781720641474288488631981345380746223587796846532970527057519188233491107728559226513249833414715082674200)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080734004733915321735863648983724710,49419328376140461232585343913793615307089282696290813839586082,3119739471842978618173023204133,169492229374514305318117905782371660589,763336099371789873331251655572545175770743908720587580,3437807915223016801266386014685370400179218379789680191761706548376411,3050432971794649077610860655452,2069121502133010475661603247339835493069661,49418690855002305669566577664949174241065949676560635613066098,102285620083,49418690837036794785603923212157660573011453010250275771823033,83085918475215906520611240202051531707,70000534785044465545221629163762377841662597975846139971032441838102611512972215165815133974328947711]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1628499461413954661682752489761663388607867108815589535628361669283837154375690157958879169290261305936828488224044367585528895626503571287579788142736285210514054299333014557381040990260425948786266791583338053373299290650085917021281720992783810520140015539634513859152707227449735326125483662303006921442010969396787680481279543368865594445944681107471828989851213236387515054724958363625777652340252870842179537059374845215346266423082165332195578921497804373635770060145899118621960327241908135984755407625892558991715238510376518095515631286191071134079114423204821723814742685550237276897706338901385035617927788074057941215949152780579299408915430167890545594490563794261889121880892028129360425306461216506103779308980439448522571793807752285893892835068068516554607586357530195604371339573278742898481052910327158373732971474579050820579855955606417790871883685361421050727602536549168785557006237026504188166910619935840893276081074882141410813919031114842481030200648999222688967591668559995809581946045537909413791568937682424716666252430844941379690447543561793679382857170142857806422303049627884305677391347371312331041906110378168062716649934857011231861061127817662606813851701694581914703388507175098398516350345741129390905210904903144762955395029576729484570579821398804723191452171638776460920870598999061018779828730924063171671174780879073089506992636053826374486841250990399120905935115007600306247425648252729426378967092556714526432692701140527282294680548469281440866175038198854725256717145206317178441452232529150985770337893250956871869498118828083921166270878844139401381095441640594665110277057978744390764555509300342792658447971384163325984833150228426320110960229922335208641108334404785250943407298821925062956646250011190211092674600392654914419082997450271983494970331234346856596452245168992094101703738615819979093004882624543523725320784161874357440094048983018157969961034465655683111144301368192206908294268646815953820153230685090780490662046470745217529219017248546133522291843127743491440965435181572182486894819531068503543793266892423292817081421200877942826129896258522777865198986413873291717224626988548028826471710815550862933594701697415768078249100857484921564520031872014279911421521668095036349073147812759524043701072900888843505695865680623573041064452562657104804738765603005354348966538944701965142724693980264535465378186703397517022745128477571583242739509637843873243819897885971285854210795982928835105215549916965010358035456923626495354476371445100755828311978221120302782185694041917452891097918860972258028448266763160104573450258887376014741712206422230147019913121642963347132154170691864962349573099541599475149296287270469424611425033133)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2505885645898683543110690649137,309521760167576761111557170,2535602259292050106946922918964,736395878151607435727177906217540213063529919952106756,253238623681415598033809484899729978646,51428050013228240161934183629516451560725337494751490884941106,588077058089870051169119714449497123009849,763324407492479363747019448885357142417875545812809035,11374648750865509334072600262050856454361363848,56497220452723183958112934563301733769,115168163210,3119720129029576518541408613772,93181969995405138172410537783011008995645430609317,3437809562937628920675400329894137250144500398719461032465574837269934,1419779519232844765840328222479352910572585450497237268813584237643650671533057199388474453616162916954702393994841191217014869243379,6253153541793663006590822641418422186183477259661299070463]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1001662533467960821540609042571364490601871498107231101110503551400978147010453567609278630667230012807868850492384216579316488911103600318896531975730304634143167073607804439702092630689579538758889765306752075550446703288596653424229594189048142746424220615467973061960837166446777636874497854323110087191654021479099937803123574949642744443107024336766591848140388450140718225072185136235501269139731782029784953354562786694660447406200851647130140139527850269548684188891672127362611693931851871063950823344366222499345652458184264217348330245195010460395174090190980383137903658319855448211385021094561482353391756158383298751635343039543000714060984484259253820014880894925351252696367418407690476800518028436731618120575624202955002299942090226563992505587995777566538436383640224906557040360786167565106577507117979504787341151488430774012900500342278978308110240111348749359769701799340003211364028195954010945235763229992886267962843243264338605425518158293278841388151796168438769064465821704990477284867165358078161334054493223102549137770650680974930513319270314911579020285641524497265616797229985725555846585375833773884738609362685595950746122244334982721346553091026759416646020921200936752231578426259747297249991550621042619438764135617139131875732347974793697322146436624592439173452747690560922527283034681310082465668072129523733992152453747971631553779824477890011422275622001213698446622529661482259650144940485482715597173783583197832474343676973242420921295712526513505747786236881764185208020141695850024220256200522146022507165818210473474173137409660547963353445669557160554442251511007777008584296076890782410753107596155494751549631447801262326453480932385038724039392629105803757620831254534433827166065851324565769025180378294227064340096759368627044791890326445562463297559295066736369946931666490844672433559320575991042007702791562743245001154859984841286748393290543762757275131982765366581536469283511466308458881711642256776015006025382521739323786752501546872257175173754531981867647024304325812589318495800879264699170868478911235016035734627341820915059312241325970389497914254257755685905464527158785344429631817613617497303686258066248746530476709725445460379026724500511186747716354991389436679663035018908363218295927646390472422514702727379544973981038617496956776667426844312713849783532709821827404429854531691644628555121347466766399219101647578100329060353544839216679086439968435517472603335003803482661859173302803503330718139784209254260964622261789801587999380246955379983559228060315177068488842746769844341480701423758034323534477010043772816356390948666745125333892130496646415298209647688542347301850984941354991544886848701512316228087558322597287263590350442538838967895867984)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3109854085711353904159242663474,23204007622672750453357972837709376,2535607095586705448665343505985,642515589602803595958675721652855070471939,4233205324915056273674422221345951211646362512936205835437531682584331,85080734004727866412452671871337379597,696981372966661357008612306674601079781135,6277838131264832360382480859643853125487431536567403853799,696973397761173752458366480077895551170539,615303635695855944480395985720901754664941,70000534797267178908597589284218934035404436520618399590324269213422228541360894582733404801802450943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1583807008077634815889771112177911853089977669295170848492037632071345502154579299050389065451517352607423882660536230209718127682216903844324114668803105781097378149986999042092769527511528146162136855588779196996660927873605295048600086713190865448722135731839249520618260299144608411597196096024887560509531900669160611590666404404863976902078852309447821850491960444690801578025793750341115885399883293531991969226784711086039954440712726685111595252636689567746522841406056461271605140927733369952112722016429858388446145832098172353915876247168696289563598303983504181472967394611292684374683766048187497888337885794120752768100087754686851181187649405958330697148644813437323502650825858695539046658429790877237569269472091132619601177018595733099460890416345923851518125202595575100698841467199269148815562824155372715014034617093998577110178325880142027553636383410184672575376947702266465570552254702323302455244685845684874153254252984567324374407937490132130766837035777279880019708195949048675231734572738014008215084724018703251139760445739717598339443783573722904505994324966371010796279557156415592829375622572842075088665685251437950624308472475037374467599391685971982822418256720765797833954676079084558440381762467206588652416245462813047876847339263353170978533950771087193370249928741221372737481542205490795018115102630614079987151397481922887131452435967348942176427829731281907509634266998014956859368054338506137283547383730170626242124482382283812487953536950092035207823034565522277412751249675434629922762655074569857546051659044352746518355513073828978085944983621361301768866737867333921485084315783695544704867306107022840679188514168600007525662439640093897997010413202400413831089436950922510486991196645566482787715265319191300170598095924702246683787080024827650241915021076795370832667720413943399229039955382049169930391065938262565303297772927744296986376875134813032561640835312593432545306586269946974638811419686271502929285159647471431763079100270790527545245327510799588441368943376043312673376662422911149672978537358473966684220188465559991723052360615409712180650063025324260103439009430371372022905362808059673735743192252166924580464481861150405123293710072720028178317722047407324631021155291104240253225591917954438585650432555744810673601963546179474801724166497197247487136772971885022476243957254268964936373925638767867705788674861095390802771789067069936781763549326216236174998865509232548007173102435792044556327848472474820148708028659359773477679054933403960361753025887993511276921843845445053627769589316819341500713657137246299279765466212380864009751073271177557252111438984221954450421348203675287426597017476995146648839628148191480518547582181237134529240143753413018704)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3387117599499919468162947463312,696962762638974782829834699979535342909649,766337662507914077913518751644376210991238420288682468,4594091680337705445,3387152659234150033340698180070,860318904310137169546452558332527249373677,232516966613326031564840769472444878023650344061060144524672340788223981566463]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 34452953982920835670795296114946073023662270446321297579875388803502407539209470531130890035794819775671445617636636632667542110086179733457180095931010791726909172798543919120885915332493637870329574872845914378325726870794839959252033714626630837685650192387768448147758606824289101517497606143822357364100551845272031062095762897141627929433289874130727341595312308339774244989963521772068032279261834000530381397195678058305933428534748698959574991610879898134304417248312230322794191149096077049837921670048675776415735815257829768472718873503710833243699769395165839685140568240863437606552043602987987387375591822707914393669719165656656057546951767020966653101987582893027182845865036209046300824519221025010276537058305111026789829461179123252646887870786101845947011408783769423323037751088381528546732421484845219093849664080976661846953891000416346519391205330171239870945681714214770323987554532003783055597161678733924102461291330143193844512742016641001451753713373416680507653953912931480707628296459252917013501786182847169341831807628308826584090773857529793904254957322822347708546777803305177797605451907605284709409534332500269613898786135567342241946616434597402023484912450488987158626203603140165181648589020152073093385917631240499136185489387672725775904470881552710438343689969261430578324618867541286154408383736609802757881508175039811178743362612578257180128022523657160496558947940877263907604393378697315007613500083503137500528156750674307730126666672126269701946538946584624978200178855088195610401230042425939496443837103991091658740756439284380723826612581807935359768354779896650528319880142824312909710408154754908033764010807282408897909780868209987880764181958225473042495940676962495444011635926946544236124908759787310768724296078287344333244134341816791694481397220964915653507128894255476648507138835554282987480222821919185839658976912284302077013927475842752144475128874600594602395941643945578043019971859419960592445707397218445352469235076862166786013564352922963921029616017979511528862988794383937941157222961078418260911194232210332274219612316117293169523514558043271021894941605205148903973313567016573032602102029717273779544303562645110413706091896438632193991358680574193157978075621964847345253260704223722055297648501062569258363570273562569290280294155642691817508036743714455624093955357603637358682623232368951265984805662604217121983037499863269496735656932606081760016417251948818481380159088508637089444113902552936211220885368176736709490362770428295949219899979256118452147231526840380929091132186966503267038141166814273880560707376460162699774364824312515741552640936016850231174675739825164599454736570058868261671392967384457185976617677386004440655090260383636)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [85080734004733911041550745017210812978,664302963572076130396118206641637491358259,2436495720376259463441191385652,111947725376,1187045141382431117120606636691421756570383,2535602259293131225981238655780,14005918903577455218296457596034950816995392295,3060338910847023991884305283894,680645826161727545850864105684989585046328,5554170312621685286867684689877903891895074949825476569924260827413341,15300340777683314984155108363726638042134105327134323111593963045101339681266196200325,2505885645898683543110690651015,2938981426952735300254179846432516833679023916915896745859377766775692,110338685837,222564868859686360393780325108119555292926371084048820713680415173283962338240,20771653708129331003238309365988289,3279003203606330307,24990394904452795637423225273498570,3525934928721257513478408780747,308312391536045576582020044,3387157494051966750925712767949,15178923971919206917219342348118963997572787118913835435384154553842720761383100529639,84491104211527863535076736059549560954028487650391547010470239203803484500149887634745337822990744575]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 64316150147433586347791753260865206060531891032323699434820036076602470907704135011287196879919937288172961115133831892894861195364705112461541325459970731248706638028801215664350119719094495934032582277381963909588225171336944622016136000447726262207380596567836342412519767407070173595753592148384093020228295271092159006667820833594857580448223868439828876159273292389262410356087075916093394997625735857266945500065132792364954881622203838978402767318834660056727481872977610240005507329134329732942121657255184682279924972979359751779565645048522414624054931389380306724595874365903238016160694509697075639639423089445346161010969968723354589777122860278332990639754498671951792127570977473678670831213772081640237915189196847440801740022462666321323087133911702039117100335115750606061164429475750584786381249568062229001335331701691101850955771769947954632537142432926751972830822325375429766582000808847934345108154843758458287020179178601359736861953062501972886400885723540193890057352028805988308829727371879428812141999052647493759232307360219780120474306476685945719165678225898634962133097820656865543814190547231049158409440368104080946331424291697438760710812169054863328024318711684244772936702796404914279588528511992216875452478271026945449460823603971224594375454197557055634459276546208112758118855437137341469867165296131831339457407947635278590821189208224182881132296918209535779353774103195867233960355459488890570969028959032801490626762808296024377910004738132339092866356725987496024322511979185331917396609868519200150786409069918868406332569978984832353629970822682158647374889401743376567819049430503746474061379477966758679210727912689853612831381748611309195654274625448276863798656721885597774933613514013240598901733734381064254439212970876290012566981511610072419804508661999361786340181832317165000800077680937951705088528989317213161619688069038865605097331147628224624024609537178470610303242751780327071250055021763796216459445147781898643455846486865105798048097702434911000068707791169667546214221679268417728713919117290355553679290578530630402061093677738522451261985034351442294111481155769026363792087205082373310745605844773102484962266414147191110882242153981083375216901126742625664932935990848316838238971031770593202863552461131562837401400500482915921821318989403687830314341118832898158012786074539304900236897132464308140690447983347937486225645843508154882671666418460350088574694111659266584561412676532440799434153098141982110052537820681250113983573492776533585599524395368202359844305623605269405907033625865448458212228856932902997946064550360255034254929783634306002522041983125104553112371918509106340254071054930571996076723372367627493246750039859254064896501289845370055681299972932413862626304598323305177854707593067314426249959267097130179607575630711805)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [358762381170803401922279941131965660643846032930477390412911656027,1301324186657560040595061271563702801185956,208704454953063711630667060735558728884,20771653708129330138457019615198613,20771713137713992172277761085980056,170161873954822339850827792395515411896,2525695111463248951900774841787,23205285176793292965801668733910460,20771713129250330969517005964524991,20771713129250773691374776335941059,942933098223581972654421611823409420334458030217838029,20203706475218952148428582743358957,401546906222342058711884673769958620978773311122566545902459076086,168831833414648905053782523671779130873,93181658057280000370085538058201819685859993501183]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 66374101352396713410148583878073829477768939852373185204524511879621198196909188876956903466651611385698802286829099179451254984430835387674150008248767935058966560939488578173542993582055581742052214193901074864910073217559806533031961939013342090878968640350231379489825554108903794172319657932186615582938389437579759103166304181827363944951488689666779213025951735641471610064252717870318101733025927929565582236018156895955855665956094386261020420441071808835696517166957904740052125143526777382663912626234844080432091861956897593866132674840224401984086460150171851968181029946464171044065090141452889659431616213980731161347188140491669378385766458430767964931663715280735954325359795074543413195601266790870699223309594388765130624416871838748772694509275547210590520617481503520228819351483264898085722089828354551571287387652060528260040519496711719515393681991431550054506814561841317816907663580557734948187898599297223392765919476474565186246241378204999566626826822958235954940650811276798535602511183795762789210620181993281587243939825062250116194126886122210884043944118591165734021136823805513987612681347884426059188968622107062412140789296511348505761815766342289698835491985391920684065257297649613779262344456513718460569338112331632214156923084155027607474016332074282274714536534138113082363296633900262637276151534136254311528155803805962088171029695145892023225074166087477260681893703343683842278184285746709119493390647983416148634551727063139400744210636383554638256962968003612736927458198911219204313275136714752051049442180226466489174008153916999127215397127864248386312351638219256915497790413190502859329066885506873879408553766813904182787421963143161219625089737454052398963942864994981318815808232908712149809226172356898234175204341500253498864688509262795974292212170735077978514420599868428400260518461839479601867119470766282478769754419622446643662638417147093964621403964272714480402823781903840140740155235952761102148067476575487241000536126846491932675288990952338447566864826080776176957194734713837176706030636242252478396950313030577851721219941037436207957768495022656694687897559102728385531534522312301712703691310939848515391107711564736242471095437635783044657352783410371951560899721417128686890997038567498314147807032582374635881281035354451685621978956873759412247195211059057143071715208107523035744212456057939122412115771275531003857266622877615386684828740973288448468631794647424112775302421286782962187794606147063612500953659424031047228383148954192845686650155991453135750052557981076303605609677688282182292880712842014996835743146452630410914584108609505271885655629681824594994288394314231175239833621064143320454228586499836266679023461824737129569943338472259496304260844488376850265896696884046638926523521304905)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20771713137713992640713696326041102,3555504044162548045752246091282,1252323525821113308850080198654436314693140,305894981753872985900039770,78432646458880715076033638846721900210,165508763147863871301850503231570886332,84413118002231678505266880406065495839,1897362869031197837517898683818798817803670090427260727729281171652256631410835257,33207742636835680075647,305892768721132872779906944,96379584385,34535439789602837741442,5345976056401874569124495696786336732132297643571400327044,27585315141253940307407638193160069,20284846099372637051291845802966918,1251232484871941863373414044082644936309559767019208585,3545741969645007531852361318282,19960169089388443691848181800878024,5345976072845552342735613352532848941723868149763856580602,34831632655246777532412,25962752021863695222973909487763454,3441134987063934975]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 43086891722002662348729533654176281318160047408822641810009729208989766553483505916098377260913731410363699833763775718934624039109676170876408627789646928815738742787426137988145794206564850043713336568379026092092335453571887825625758995508092722476742271329916236358831409931740165888788086369270287078819232842596387864253205562708236953919755240419209902260337935999967479174133069131542869743741525034924938273865358135180794442619684680924590947469043412656105266217163214707711933499457550195126524816621368932154383925693573138376993107044092252160003471810492364603574762601881744739417850048135994429696786163201446175683086409755782850139247086791414983370843153121065165110313461651370642247134940864955753960302739479408579737333465580805108158216712676008314596917525237953620887624996061944383253586504199812525104339630362357342227926788728376440700090037162018158220131220699437582574830269183686775684701933528102357663528592343999252614826763004622854379750037247088569047503206036948579870883660047115126342796534153669356033836098889871937901622582300694877169089841933018273041490372602820979902168678469521778509748147170148155656555900089526063104391062888772298406539801428965240085095896891559957756024925986788613829818994188992594938836866441244221693571168152570313055243533228485285075196503387683051512735577228140226340676858532132615218020666968237554732616803714047092720242492662482112232936452213755625314021350472019234904036696262247407931546215281022639212915778984093022792758264998736245862095520290955653403196672189645045295229872706327984136948772588603280091676167637510286893684848413937299452240674482410331753388023524502400327379949114443245167594331001375698754265647966304184949045696189251840620732172136578270935658346532222569850927390304963709510170919072147453615462210606820255777920648343527832974469667265822342217264293079609369534940530171125010798742945927534078938000252192302303490730234641907316952936912885668067274178277226248982040240361333481945242717860031879525243213949616439664255061217824566795460664051710007294765214281320129758194644946844086247136772366484089255379044590811103566863994558444395954707917154245019532911710571669448089661408554087798512580141808585773563544323022906970428828950251262080668607580190774367774677075272840990090556478966231911931282539802180621218556966230841334509301983537402087075624610817416306262981896442549868745882956706978031954096638468782369731547715914556587675467945887081876894311275099724719624470102809448917967983274112306158254898393205920223562715329379383427524365186778248364733908197100274273306097793524632239022376267762480540026151135699825686894143830781520361790284298702146671515236633035154656838401499976343182310129236417538662323149249753686183263905603347157933)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3440877671008911361,85080896402660028639841881043818790916,302259202013680962824388613,25962752060549764298605005357629446,206051029296172733480382612589713801240,3783299521304672359502078394394,25962752060549764298616001279213595,57850286539813209784348,3179184781838709303914417504285,3477194576313597982,5345976071383782905903536516705396027003960673756395782177,4558164037853528098,25962752060549764298607202233401380,27747505077726246326192145067982885,3188933404174860326,272502124987514570634266953187492839466,23204037333234136150493706547183661,30830530399284500837729454212956206,4129915469156687636049093804082,2080011867345974157466462842796447872041014,302259201455140027139866681,1306829191948001545448288364538441063383099,2812770241374834219821772390460,3763492480381408776066027929662,1099346371967148564908167905345,114741705656808581752764157055650083207239662288963,2535592586705766489045004107845,3783299521305176830842949812295,25962752021863695313052503131996232,25475964287855740921818967542939723,25962128096456822802567501311918157,20771415987368700346638795004624977,30019224103154753232419264168443987,302259201454988289433878612,3109852876785534289526578069590,2232336742553406163182274897551306074865759,113023041633,5709671416650163590299706490205537757142368364,25962752079892577412450065658691693,113022517358,696982703574227486887171208611689052127343,696982703574187865551030903098822479790193,19554580369218378979874963997868148,696982703574168056092550697791762277220469,2535592580064073812629827600503,3070233963514508496958359453816,3763492480381408725488492265593,3909590724255072378,33207742581858219573372,374779844185467209630335101,3763492480381156506317173473406,25151356648454109460826506562879615,305886716783746862508916867,25962128096456822802563098969948293,25475964356764069755843485191028870,2535607094258377719380438401160,4630195248981491849,120899075936034176599933067,120899075990083970003452044,3793195778471064201276532015245,2535592586705838553247386484884,295012731618618168333975701,30992789678531565876379086517944472,302259497341694941020897434,99601334427,1355845141178802269980320596499133914431648,295005647204097169408278689,2525689059749898885415436730531,276871759909884336914481316,255110504194359130083672243,255110504194222790641828020,168831428895608079888427720915545178293,20771653705706608558792301944258742,309521759789248011384406199,20771653705706608558792301944160440,255110504194359130620674233,20690524067296429870383505266753725,308304569161698425573064896,287757700583040547118334145,1355845140690974540594698501302446861041860,280504145665282388561969354,2476113429001218337484919390411,309517775202462680950522061,309517479982376745077555406,6277823170601760645209607330547088672778678560923004682459,20771713134086477095918688901021918,309520579431865049446629600,229719520333741153487634657,19798018802064361204399836962636004,2466267943620287395339479826662,257528946796050262065266928,287758586297000650121363697,2525689059749862854419394511090,178942716926059513140658419,3783299521305122776637540647158,20771653682737017823841799021445368,255111390304719586532737274,255111390304719590827704572,255110504752891269138301182,538792912634112,2535596212597403075311026454788,538787543924998,3909388385120829705,3909460959330713867,14929616473839352025110945042153744,3981454775251779858,538793985327380,538792911585558,3332927624226423065,538787542876443,3333000207026241821,3333035391398330655,3404862071351427362,3332927621542068517,309519250779647856441180459,227305210901750399536611628,295005647095979992025809197,295005056800169633320157486,309521021757351071120638255,295012141034544444907209008,309519250869919995003683121,2972595670350184754,4269801718156771635,4269788524017238324,3044796200899723574,3044796213784625464,24795396734090349035835,24795396734103234199870,4522139652303307071,4522139643713372480,3441027209422127426,4629977526081438021,309521907309153001846817094,4629977527157014857,4305718348078334284,4305896475406319950,4305718350764523857,4017487970315485524,4629977519638987095,4629977526082486618,309513052259448694551626075,309513052259448690256658780,309513052187373504032686429,309521907597383377998528862,302266581504034150681624928,393664624673121,3441027207812301156,3441027207811514727,3441027209423044968,551988661928298,3440890868369670509,3440890868370194799,3440877673156919666,3441027207812039029,2535528505666171383164832268663,302259497161586142177214840,229723652836803212342018425,228505427822304283287535998,228505427822291087000519043,267204780931648221076177286,285334240503047353600983431,309520136421721925729862024,309521907597407572891484553,268409573779986977370620298,309517775202462693835424139,309521022045592449636385164,309521022045581447272350093,4629964325499453840,4629973128035975571,4629964329795469718,3909460959331107224,3909566512447373722,2900529283440001437,3441027206738297247,3441027204590289314,3440890865148445093,3080589700819730855,3188689286016156074,3188867406899855788,3188794839132422575,3441027209422651826,3729294964137345460,3188794843964326327,4305718350762688952,287752387290181791840158137,287750321146750349220463034,287752387290181798282609083,229721881805248148834566588,4305931677227499965,4305958048055640510,4305958048057475520,4305958048057803202,4305687561752756677,4305958044297544135,4305896475404485065,288967806904047753592553932,4305896471648223694,4305896468962034128,4305958044299379154,4305861303111991763,20771554662042018423106774143877588,4305896475406647766,4305896471646388696,288967806904016967266976219,4305953663701500380,194659489946288528196288992,194659490793035626886119907,309517775202445088764477924,309520136601859309996360165,309520136673969689182355942,309517479982482315373724135,24795432762887904936426,24795432762900789838317,30845982844473566052847,24795396734103233937906,281709233787393999862153717,287758586026756085176812022,280504145665352772070097399,287758586297000658711298552,194659490793035636012925435,3405128180814594556,194659490792965258141942271]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3659150116345064519687577446556542825528802310556504992720430693375101150122072449427341997528812422937617185369663091445893169824801554938005080292231929804247864023881994206217099390287054636351261496513080729858850472589590194321621267744334483599924042443496393766693125529090020482857027157236403407478166783310316555787562920204259304269548907157732612959740775388768427502350417706635360219198566925912346334540579173795246955765735402620663849001934664185928440737696309427316564311109122704235245377515334974074106374708902188143497532346118864864956790383727959921110726472868431492236885720745986813768796316482362367776502888815570826611746775449143372197344440596380282594113791314090710939616044871678375495274780519386184872949963291716791946600130838564041954869259282836276123678679331953685684063418121733678599879794510767431357402684182093248312340661441705915866849867156794105935961008378777025895933951846721898792032444524811659464204721759302907666963476109783483122584814475230977409205837675701189821297064918580684676860719941147797706788601718758071887525853166897202170097497927252558135269233672651010016598382005190317094581798622878536514200268860816081394723518166615817092036919439087215755425068899407519146119432882955891722603251351380517476877469406002682598142369813467546585425152642787763889049680058385924849004487282400074068673736864109369352769658388091384451487120829695401012470514554326293548679267574727889129262034788126418480974224941056813921039324339915725754733416588619019553462974117379374622294987027646568849610635425142446089649883796864779068242808661047297018254087827210129056223773343706744731374930179471487870847702653450437588289810781149771845343010541422698178940494090368962189047073438872802249710178324044016320452180620870002991976450094834161379021632540805052594619998578369444743047883415094798518626939343245963567693365582392015493071139849890647322863543109820088665379671075096412665152459858417546822998226336480244247984649386363798828425966110100527569041746981035105478156800508688264594389784485157317921203758063302699130356587810804443050186915635554788974142414506933152940155058281349827128112884718200593250089567283159476277990967815668262736370891172022981329602999465923332856225516276327226438242418740224756713042239063533122078475450305936990487222879057131803638485957651841698737567012372152655397326376180684406445206231724180286895570435409207512000418768940940180416245001276187194811075124994708867054483377307905961013470991876894148444455836146670968910685884713817587024915684208209963988430542754754335056138515057786895012223444557217696893999289788306600474054833579463742905369657655272025073275763691414719159731958284355172697225383789730296990313324902527710846969639486895300006239290512393961692761655115919764289699042727429494415080555902024253154737812861498202822396032202883912578166497400358593963209641066382796550499237673509880867849948075577346470093966626856711014606355905444490643064250170787137657412978505562297663216154843347955293838286353498507936781856068657189755152951971301245788761699727507359955582045406081502047975318633081769839030639619779286104702759885080040557452753522252552617182247043076615926838948220126120457320039586630763113320567550868202384378614912275996526562673435479301342150498216386722597561562678679838834157992612604700190440351662255220055002363647716200241882577251120703735654361469953444982525391761912321343405237197473755659002360695934028945339837884752219993630199707185064253331120431413975361207064244700912204121307813087446438131748773892726595173978089499503939196330409097351562524954260764876816999682470181595927349443410651981614421906048294710861797659394581104586695487659773)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3405110588628550144,2900654627765568002,2900637035579523588,2900637044169458182,3441165773926580743,2900637044170572297,3441156977833558538,4017696894975230475,4017688098882208268,4017564950893380109,3441156982128525838,3405128185109561871,3188794843964260881,3188920188289827347,3188920201174729237,3188867411731694103,3188867424616595993,3188920201175384603,3188867424617251357,3441139385647514142,3188867424616661535,4269924866682536480,2792555040958530082,4017564951967121955,267204780931709796948558374,230923574609438721526710827,230923574609438719379227184,4197796888599216690,4197796888599282228,4197796888599609910,3765460142207812151,3693384928871465529,3693393751003251258,3603312936592523836,269622632606906276981490239,228496573277049315358851652,228505427822304281140052553,19311171596151813776082063695725132,285334240503034159461450317,285334240503047360043434574,309521907561374371651928655,309521022117658833593451088,309521907705524752689807953,309520136673969680592421458,309520136673916904034288211,309519841453954130643534420,34831632582670418068053,267204780931709793727332952,3675247370293920346,3675377153470546523,268405146561409287078232668,229720405651289910344893023,255111390196606807196779105,3441165780369031778,3404994014357373539,3404848875601019494,3404862069740552808,3404994012746760811,228505427714204695943627376,3404862071351165555,3404994014357570166,3404994012746498681,3332927624226488955,3333000207026635389,3333035391398724223,223676071791072987676590722,4197832090420265603,3675377153470022276,538793987555974,538792913158792,538793986900618,4414040065496072843,4414040056906138252,3981659315284624013,262366420385294368247562896,4017688111767110289,3981659301863244434,3981659314748146323,230923574609429923286205080,230914424916282972291711645,4629964329794421407,4269685155697148577,4197618765568098980,4197618765568033447,4629973125887443626,4629977527156753069,4629946733313409712,4629977523935003315,4629977523933954742,4629977526083011257,4197618762883678908,10571740269244897800209887804168170018601616064,295010370147080373776564929,3440890867295929027,230923574609438721527235272,3440890867296453323,3441027209422914252,3440868874915889871,3440890868370457297,3440877673156395732,3441156979443843797,3441027206737773271,551988664091353,552017923556058,551988125057756,4522100060757836509,552017923621598,3332804477581902559,3405110591312249568,4269828108046451425,4233759698275680995,4305817321573139172,34535385691398438568679,34535385691401659859690,464033369703147,2720497445846860525,3333000207026307823,3333035391398396657,3008628865952596724,3044800599483171574,182569493880445273798034167,499205662720761,4522135253719859962,4269898481625088763,3981632903652066045,4017696907860132606,3981632896135480064,3981632903651672834,4017666091199185668,4017666099252249350,4017666099254412040,4017564948745896713,4630212839019922186,4629977527155180301,4629973121592476431,4629973128034927378,4629973125888492309,4629973128036500248,3711280565896332058,2756535063924130587,3765464516363567901,3765460118317056799,3765464525222462240,3765460127175951137,3765460127175426850,3765328176921723684,30846685441210545357605,252695900209068110098514726,252695900209068110097990439,4269924875272471336,4197726519855039274,4197726519855104812,4197726519855432494,4305962474826908463,309512757039468324679861040,309513052259431098070614833,3711405951025922866,3603317335175971636,4269658764196856631,3404994014357111610,3404994011135886141,4269929247278515007,516831403262784,4269929250499740482,4269929250501968708,4269929247280350022,2535581701945684806197514224456,2612402256549462858,3693270590666720075,3729299388222096204,3729299388222620493,4269863279802073935,4269863273359622993,4269863276580848467,4269775323435254612,4269863279804302166,4269863276582683480,3080829420392891225,3333031001673384794,3441117392730276699,255110504194359146458366813,2089872509375704300969138799457,255111389259765711230681958,1881896164923706841170562728810,208701858448072649331527969200734651243,20771663609231055453000540010464108,25476598186909184560250471853769582,25476598186909184488190675033965423,19310735835213356224248912769663858,155538499821398044755369279889471947638,309521906696472112266888057,25152079633250167951996918132884347,20771604148207385953208955064828797,309516151240254724755833728,2535603467923370332534668411779,20771604156672964626491078476645256,20771346656682018535112231422542732,255110504194198596821664657,30993413601521029469472809687663507,2535530924108700968303055029141,282921554708838234358563735,20771544735551080333506119237387162,170160413343996033418212144458203415455,5345976056401874569124495696786336731837113707396005282722,32026574447600938795940,20771604148206500149117485887538087,1851280313515039553050132464147471937749928,282921259560937452515378090,6277832150069693903023977272578068565513503336271034368944,2089795128677705346631693976503,2089795127497077598159337931707,28272694229003252439198567062166345829144986976780988146096104465702503358,25476598182064921902456563477431232,19877969786144016968225667635135425,14005907968678642374657981965327813658442384322,139582818314155704954007421885477630624504588485572,18287651050789317766623762421277597601055032261,17120235577464137922081522735104969,2938981423738148130802947695162978088924931224522407086015273895904202,3008767404686164940,28272532457800098570044339926509146955401422290705791150470694830240351184,942933098223402254382926973892771592694171205027578833,20771346656679214593984233771516885,280501931569512427098751961,2089872509375704204212115031005,667519686652966545288088527018457481931346057219949534,170160169984799816120806516865010516963,2535596209497863682172361327591,20284499476161637090690281101804522,34535385691398438568940,2089872509376262846278978716655,2535596209497863807529840821233,178942716908045115437237237,227305210901609636278191096,276875154110672937621668863]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 246972558611416985784176408430857564409451055780116452898222630704536173720084955302048052601151169651192042475518657743808757804126158272306671554607744859621789857639536354238528377451847597152420266569494401032970027444527845965909406398293768686469897435021074529243608482399276873584434409695111058004935621267786582906653160199906248844403137105511807923756491696135381993535936808573489965115289376335667138636607086623026670818703793944146796663493444602312020184780983043066131657918526003948670002889418886641587638597964608712142413337206373474489736032310689418981655388588656723797065191360888273153357088559726238811583734109375839080957043412249989059672260760254214064528673373193831121234780820950829928162046943310981188827160710577883420442180218252847881628550156250711336425765302168143393605170512145429533934111878048247126751532702195038481237444443125419152717081374370381348058049967355959559949643764093161195175135137206739318963197175114182608307889122102916082271185904078166841239700905382129461053626162679620271558353845894450966588485765857673758324693082852888418894829937894798389281226944971625650522400776577832667440427249343810513290633292679860731360690038027132258844553390848885318465145188571085775130211889307537727671290261134372272120902793013458206612246334137408656098124113704185524948063787014092771541027390714197551413045209711542225743903657365249944405467182651411662029806024148778255938887632707388732923687763664904131455664756120227800781713105114160169220176006495412548946267308041102159702889396620405169671745308070636049989045629706333559947270532045472013456762185201084572838251335277236994314680324170906442554162380491052167199924985731842327391574249766240187522088938132863831064650399038851483711038795242645100188955557646454952999931778148817836826744526446581233939290896098189021293436855191170506479675998694513611346583578183591074337434043006820365813802610038728683859574314664311630522432807146442299448539060324672399885691095427921458390862880038240279208618967095410013764485946744681256455688950479235946015657668720191574717305462122539570394274164568990483210563654690638821991705715822583103270870038354252567471475374119766270889957744392844513810852639545504180236909920517850783982529281157116241126474484340532941642263973136963835383494685555552435294725041293657431993766577876503196525999134968196267282531213951534527534222440557021409273233481774950036463731917665317036923844211327273035082262270119822617770330034525966971503260787214331237610632008193946388667382403436325572686376561939572853678841893486358993335200144076777852411742347132932837806210597005986000265518214838118171436544334386988281345866700959329579327541066386998090682352805031506338925281222588400176402559640636711427355946687513671455780939179175820069086447778486391917480625433668617124685033900893151473300783063843367258739348072619154579300082239589320608884903565737661042918122992552958022422929257525509786856575070275443972177442362527500433331909694805545402182993307543045175398867964323574678002796484889632462976596118290260283474863956953650021874250871816809005149125230810894693564599478708303935859347235702387030256174221114025722885670791926854683991986408713297053301625177681438696285014233155466013513419364505599049774323157909581636166674853045738108906513845519558732805097212500070073592259484582509595720096702667917896197290668105596448246789120144527403553365648435071953165426237539972334039839958979575710783176925043765165716037128582071737479324232041445143273710864212406232459242812482039961371405792642833002205266455843101207914610962723149370374239163026728001815188990)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [255110503816041381376443392,2535523666421118062492677784580,19148892524370049631392208384967687,2535588959040701918089651307531,261159117410834448513123347,2535585328722621186348775064598,20771326846014315668791144641119255,2535603467923658741049421612058,29517817290953390507036,255111389638021889167705137,2535556308008687688594789942336,2535588959633159713592530453569,177730839609255547163624515,2535603463051484207896172676171,1881896164923742905151954240591,206045836355585378224356339145839985744,19797969259068852521725497854608468,227300783124642770018190423,2476107378319372179825831068763,6277796211742201540322300211310819128395495582853535614044,309520136673901510871499871,19797929663123696977594531801908322,29517817290953391621220,227305210361281043676939366,1862084280032356804901777851499,20771277299386423951130445071959149,285334240502981357133284462,631625209071945064482375013997237066996207568201401462,2069015165678318590313056569600022053569656,24989562852800868305889691612628092,14442541503892360494460618329703549,64283799503718012871404023673134514456403941174764341115667584,25962752079892577376419072032883841,309519250869919977822635138,11419348271171733279496980118618595822767457413,5575828793952338749215623386406777285230937222,197231704839455484597905300997050215735308110044719807428703277072960876921999,115168232592,4248723863004630468085158724753,3119722547176363657377157432466,2535581701945684874367235146899,34978954355660457264277,37783183744840985625751,61151384419650298246720495578549929114,2347403937116246814981006705820,2535556302105585362056511210654,156864157617864715606211994794702816415,766339124009551435401078268074289432955816786986452129,23041728536384761700718761183364258,255111390196360486794806436,10571832830706109457870601816817730281077130406,642521572183222312864880513917073539646631,25475320552990240451914939197473961,206049730578229280672846980363557881003,113277796235963652950721712050043951699117758563500,1393962747718828514804064204911329925940398,2367208559893173670125339952304,43794235854044156470267868748073670509627634722201918151509169,309520136601788924071298226,85080896363045942512174709269613954230,2535603463052889469532605990071,227305210361281054684923066,1822403708002953971267475031231,43591823840006126830020490004520160295472923099944453170709710,2416720115803608128319800755409,9724273817478763047375215297942508761210864851,1393952112272071371386643756523262802085081,241809959085463946694444250,1393952112272071371386643143967734192096475,421292759527992565559488662474022207201602446117055776747452024034,229721881805127176785478884,204719042229119257209067372012783977701,34830839625847099540713,154865366161579200798224777933210764524,262367748839148635733116141,31073909402544640094464521235317999,34536232504494134936817,2535486183817751905401205376243,34387469458659610215669,20771524916416027546084911256978678,34014960669507340329242068001784620781152342705204771999148086876286403843,1393954772026156956846030048117371463681383,374782205260624452956702080,5345976069920809413933049330158741358987754089662947182011,5345976072113061869929403788593902183865934317506406565309,51428172630830441552526875064752637401594588468428431632025043,54082117680976271368869934502885758594727944308187,25556747327237568833288220342830556,10616303606146100726259630008132484262358074854,2089865250360171981444479927785,93546453483865478225029094836673526005579864589806,421299388662385531761019177670312463279441015928282945260671649264,162840166001014651733394347946413049332,20771604148206499860887109736351221,1897334821769014534495288674188623110000363428789225699353153803027516713453143551]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 10588271141657440025222291786562728175275571573152334068483317241670639630315855577953262354002246500505171925304998179853799770620529352610355625374604914617748091745150588968995284836418763257179279616765254975977268123716339707809773386997969641411417691807803097575286237535835847381073709701155450984911244594689669569795739149349801211717054585099038059832860952414453845687517058294327379865643959376306153938952655865785441333961143803735790929551060589082441708335885707836190660873963578742469580951284988503330036724450229717506847575571999127247012334711399020942813588362940150331124408350045049442545507963392688905022386467754191981236808278669478776429545850078458474482620767209504443523790542041239354701707633516988800433386958382124102683548318708577092951144863354335190698386216418116774133651671646946773541773593577092447560834788400217181002709770402956304802504562999640523615775337870405954826106924002454632243639060159058976728097785322748211123231938817999303579422392634886077283915289219416612347720929548322486141315655834382448820327248603969377682363567636684838687697549332776556790458180847855504333840424269917913622615824913068098515005518813848361220786195983071571299772446946679581301876074021758037981600131920975554334483392645112585219031885113100788877495736443621967993877628208602303999769425453764893253869215363254247737828011482647424279645856444435087108426706146899092611891042599207481063843681618410643682667799439665240830719305241562713267481568453271412585637832959164341727197791197001631970893480139530191555330892543415813710882995937767152464040398713291439000618226982651607496757636196829527904311965339091995486727291430980949386702673444927969784143899354779720044621651041761208699215049400676848984721258701161129829380067236053657119487676240275812507178664438419730562729159514407054938985321759375340151588296162492804100979699168257478993916237467996689480689846913736758602224150901775743888236666842236748962012966152417419051658738579275775417216207571361848068729976912017148626827892126752544137236129662147581544161727786011123800100539173545670289693199731595453595437116985963687910806923373172478181866174775699635507572010782379739542902922121835465337990943174962997779676223858976926069372043525589398669960266153841044641211809327165091671395503598235089636013139093481393223205421326277266084246119470114034980435839859767198831093454748721019235068829083947068545763085943780742684768912718844115159810713874273357852165573780029603362444459666181654225146502275268846052006553596234797726404509206769019339020643264372126211473324857881918297997124407655161640118774130050278759956157064821898905079475961788753283934352610907221858874464833885939843243434981905056567547466196255784704152141744032738005190759932230082737393591853678822663262510302276286897922841116179645857892613210295907005025889137794104802911182703831390736885238883116657831731479865130804558531981916905960410568628246406715909840657203323082354895922258002035073715050109385218649841432034454552813554632147937334573854572322303568324074493)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [652584967822494454239235808176159814801446699040425598,227305210901715207648331410,170160981400017739494110209199653799654,2938981420524272042287524995028080156327150981827969409785983872714485,20771277306640126298655609104320247,170158303695995914638586787173624432377,652584967822494454239316987341847989949239259718141746,652584967822494454239235808176159814621252134800115584,680641836205902341567658362895533547112322,25622221363115843909800732992965501863136107982946008388840240338487396235,2352130094956529488393974739978278205835150,5345976071747686460596677977913347399882927669667817244610,29046718226213709979128291342665678,255110503707937394911102931,43794235961798115365685850936179262675423257724397661725837311]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1106064129929619678799017393971377975058005192610480242049653262414240493731838931169965316649224194482476610255045357933960790460177494504653930704605199366752579623681875594273494004653909603297746700444440750925587007843326288148444894510378237844244500787077021184996020454737583267933817545765702501612082158530812274249306267875370542853803843406083982484007798624483626723317873311816750186845699571374504727993015776899544547936863003005231477496865320662163726657606961049114236892737313519743498502962495280328593509239399816197210123763457992455908998568632459185525182611269529409487048854672378564598761012485063327053251760582583465176981050412917909686910421323204883670043821028250826213804344188281058213570025793837505023740663441854310520696946800086497363930373154624442752972788780706384566419959622887677917393345131031090538497432741915122997435065789997604831019063565436997760779326088407383848420802941883008961798167073839824847683605884049078833799000856534844691516435122554610544264484201055737608498832122491527467293359563160493776714698810107634963646636128107342548800771914625524416262566129485263176190048384754804728626447866388239169669629770688596707866673853835193438452814640988443957525767042445167959536850361607912386553553738059589443654959233593133464677710137647232693274131233897919586314760612525494397492271729802156393599686603585732545542726813807101269143011922134999717030064514790346815387468686677406106376506390577515764693659197356685060763161106283563202339567184164949625185973390212326526073864612566052619113613886912534797558961153780207369343111650790639683864694183782300326543787830637170742870609333359096310774847074313638602039640226039279210817208476350071199114894089595391253370835770482720321066893502427782590847416749607265293624725096910963670601548105222796928408592507979698961158527419637852518703611148160367664188291068487509711570287886685461357460055355795685485540107195680574788235191788448174322436630840040102261961912871401377398516838152636177920588566559804584441977455697169795087332448977471212782570779556468548768267652853219926946828118277909922926947013851515405917156543419226314126150711691007211479115473218156274774878724929036541301380238381634038336459843935759557748653423722174882298500730503067192676289151128863145056426484670993083564138783150308650426690565305515160349395084035458974169854196654470331007633471986862921010278672715929657905434843152969735152561872434747525440395283505485819434983704307278357215475376102301507347078441502984397489891483668179541272665354163685420755859879874632471879668611692460235956740104310513876101732232077552506345144987242659302270176513191995120858635924693568830008153707091653428635066145425280830122815125096624770155563660847774896346584183601956205)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [130085064852907576836582434837054849330614629451824,2535523668783165995058103535665,79661250954894342558500464865253883620758316304500,1393962745527872657638964865272906065332345,20771604148206499716719142954354810,3377247933536326666019334080718,652584969428153565014687939527321795752991103294294334,6277817181004548950568937086958815845147161379167425743182,20771544757311301427809017472108881,309520136223376589713000789,11419277481803885758288998029340566996860815704,309519250779647867716520281,712450635325332918345071376366766788456394019459484110,661541415186746284275406115769847324830188228242754008,127329927355929073299166005850355816368213998679420340691171983920854578836554344689486301,358763385997536506819998409630621608135546673315566010291220040183,13236032729028057780158227082312440325894532807520192432131955764736253990000697199103]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 277843423159699819916113405594584734020413714764000573486134737651615395643352364874100301995792529390758414130786820105910444602204985104135851066456294767643582899834769968958564673269154427324859351587961225132725538417361568419358045378189047224285726175623475073625129955756547679493332953783614248321960156598959484576027491423052435602914421912988872056294384127099207201808751651413833939465228557560129469014846208485769996541814896531869288038140052134613833657974032058087492228871444397828545907359679826383286177655072005464641634815453143709508395119594698184173553055050007239716587514674384665951879619285675551232077347381307230803804460440375653018399172593089990010654415770158645203974428629978299200093229970669406713592675578576866243770761812067957229851114632929647854571931438969122239599254537889313178227351338202370207712251026194280628452697847719816474518679347016226285763582763900488762494106010224285871469254628766582314203240019035831642235608620611382474937641812884373489636229291326843226192780750556599476818003983541503364462434585287606007474409426984392804655310122836006396635337796275429175692354572363158229690872491097016128645952040803373551540643325042297590245922077727578641679286664512794705402465747464212396293345848732862448101023214580145293572917475260691849009157633102117299890809912573002952283240501239399207592949133547322426875833595975555512127892565487957674057609800833244556112136666274564015817897232241813082335369013913030110091610402103088949530390659677029658948410823457653156868403149272188735756815366332901288872574440458623230920687180784933863331439981093720563295890388622390754539835573720114151212850222852271225387545956131537104199234587415276931784321290884565954957076296047985012898542231327807986523424265162321164355170671057485912484136057495875119578935033484187775161897524031957436906071069008471763156109367442630959180136046909229807148248957811280947701705610242346746910519538006931815240791556205167193066720955574518485994608149689195426020707767229898995022662783708614914555509521800267326462251818740369617994242083607920689589162583625820532477945681062185959235510404001774931677106268867956733004890398402621527312519493062847930015875697581463233107583502845235629601890343420549740871403439210958412318630845973969093928666535232643053074576523580063317812952191902329741558140434800423542958414479463287640067552028308978080382365528388447204715558404307256956089614699983992862851781904214725933216640586411471295979345405912686242551147238856340757297004463758962666689709280928573777723210418181700904119922650325544796578325461298814847478172951971958016341027381000502663436098886903788427509675877552006078681362683475321535594777256054777205886421299025539680326522957460099537507552175542374126912460)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6601821005978548661942610072081109740606638608,79661250954894342558500464865253883620755631950472,6277850105713122067885224160342673334070001017808817474197,237951202477067261623241014717791849141,51427853790909127599335608988700341260461469123319541948926670,170161467959945384217607534426012240592,766336931667892460244635344203592876491955675860257498,158852968940057705940721918409940126551,113277796170622120851677637218921167640960561662811,170160494612290982733039075445945355102,766336931757095447020283817801855997004036779468901231,11419277491108481827818618628033462587456473972,730409567444855053403958255591184474201926126869072864,29665697277200490482658,1393959424161813595319237242521579227433960,2476167837747515523350016707561,1731687988626820908675009276639582226324745783625768434888020269499346866532439884908899552255]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2822959530892049923276023463485207968142001077543331858883192847320315257007209949291074469711965971186978461364912506404142496442085143614390701431346932176067023881312128547987290660045767047518428222767979626456082353915736523374777849311099629849930664917431135157893520556937994482583078342760884381778030289766228954251566323710437765948074391142360531494883512773599512009754978872056216133104613544054277261755579406270919633634293887473111382545594642279235827402141575863831532005774315875860697593648583712017623279288343178350333109322177627648386176150601375071637562883492345004205964239181617378688390033557704241747927225256603840217007121560521978944485062858400852899500642095309455144384920934273230978327940433291532812794364376199534004920315497758440632187607361497102742218119775905134568567246511012764509523162673130071796893739618732424636906014101110277910327834708128650188241180087984913452440050844307879348707674063148987656789596349711838482452710693973787515460847790418275138853569855920967269239603935073620654488826705595922541594680642401990373551963320799205036484581284432773915966138536211298630428210860462128298469646136115324750041834737643422537635217680985355364444221856614055810558295475267742279719797096318444546094134128297797349403589378091160500117699455618924898022482179218495084781001784555039765681756107447780682592565332813674252269671344257575455533295800352842407088548786729987333057296573219722025649469669362311451156291437151210877279327102979378832145152809986902609372656417529690587555496561441266762366290095314143065952603975812468521001127125125179882421994947620504994023007170440072369425124067317547758993320921249952793955754319127623501159789244996312397732780335171474414782149807737077436262515060741350927549916687891098347885229299763193522147410128384961223754677145244297532198426326574471563681812577480308785346311821683486896549096115503619336441535680418274161936310988366408018235512443964776490654664975076699358179587439015152542961750813713273928451706022838271244104091807489690027314924676344270232652619407308337699012502820551595455891689013746291895120711125058128385912560366898165921332747986557163785704967961378984620395758115155286352461016064111233751216911169634390456449813147256020205482176474007935293638314928325125147984840656011738956294770163937884806833364495710400667530832104248665621877127745225199971135722483478583431793055905223287403467101998826440806166969886230547451227212497376248039123882236157622723550827331526364383654366840900926424800328576384794718137162297974972545945789469882174340688446592577903491830668094117511750308327097563803439639996323559393640997362207306877035704936956435006937933219390354069183953707973651714623318406463761744844)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [87330343249949997210080694257227359475344891726859,87330343249949997291230159058227290224380807400471,34536232504485276044432,2535603463052889469528308665489,11419282921662561795457288307768882832317598887,9724273798204875800598201277496811965423471784,158861893953037905714242434320496479436,37044989691937402342605,3119760032732722245079463251152,262363025607921848188030268,9902717913288979105969861623172745641977630084,309516889596584560220589446,54082117680976273072245680520892579825329466199432,9724273822795675030525761631286034608245624232,9724273826783359017880509249997455789086657993,856135977082625560367344863909240141765331410646093267,79661251025673740952426669313559346256957051686376,5581130253061092628040979160809649832371152470011971114614862426066431]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2305302177442580697553692396237694175665041546385410720994107592381923594177716263659571169401901538584545212285531782117339117023859832600830111219398472138863907880187437297659677308476487049204113567853210515934352993849504881388619735331115002430491468931780147737187253613506660110999253157088656047664509002399709013108459532477280066955728336163981581238891884008637245202116817466575810754698159258477761243239109967226259811573603012454060101961537477441151794384948956726332380396157742879659651997396578870358846538197173255356762184195415491558992909160195223178396202645623024085881337166496851136872110588069457783345389738315501741120243023939779613872418622407302899217258741383431697287212347284360998479733289758214669538249258440439933421727370159167268846437837872083229570737247127725515973103285667635484061869272550328898987697303987821075341803404899729862224448528856704213742789667288544498335076906220548141958635394375606389079107600069950951560723559782845571842742770840974177793025638691271193586655668892305583132244239820953632994306070605910030560596504372518740868966858595966978543538771218618966345118026228671381760799319482719252677784451344658943118763171029319455059412410116517952501457201501648917172428632062399437115541907654705608032393471460125376444272480719849737768796760103963304537732836045362391031283459083137269495407835395980897543675063435375314618212026321288127883598732126131135277028706937427819726977331330865567948356477821953869610068952912265874138575400619475373287788428639246290897768404040243750061158758949960287501704393836019012590724798916018209225962055660133011128225786657244486480296483449941308177881651644228002630716433016700549190653780153030962636595605627707566359540937274159784084994823586924009832862164174981254265379984872186442538601644697632777443326584170642828976582925046151199145262699933018401993023046745592575651232094282732907190362949945748640522999579408917665555285657692828989460026298731955665493304379023922788718702583171874533048093850827778137010759798138341890233637547482896326068967340911971306481855073030182108729399804899928091243401006190341851407741796130868989598112904456095523783541833662715538871304829299593888701413376711529801495573636683117044611575211911425098358815366873932070147887221372844729573149513495698535265109651592469146122033896831057470563315396068142562046904616228909824693912250426309893812728681918563930283632707366097141888833332178051267585072688610530533139402353108865843970075981717223830335875199992937539978872576564971483682610313901388463796458015574109148137868302326237254806070378433161046563187455343892828599487374251169435933242489263453434969421074858851188231985345382878663584766007778687618875567306934293074318276042077)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1187045141382431128002710116873133322325559,51427363392359438109462494408022679893501561741576255078059593,421292960910208516992716754190521956065709257608273513526410006109,2535586537648440792181858520670,170161549357012704612460995600067219041,2535588959632709263450243616354,3109852876785516261938761748067,3050406367014830200567182577252,4278475537019274897607071059617,48257979621484242947857,79661251156342169850017515636114090605898137259812,652584969695980288777959139322767517212913308745518892,20771663569331779291605122426949445,79661250954894342152802745518651828850477377703758,51428000931464198854005344544400723928606750964650604713922389,20771366469761225126838818269318998,79661250954894342152802745518651828850475767091034,3119763660248158960297195818845,6277754320356108982735684634249230531351363382806754283358,309519250779788612722249641,652584967822494450915760091288795781943101886185787317,43794235913907629713708491215927945415751435639868372984713159,712450635325332918344665678647420186401623737715576814,28272775052889068514630667765432198567719664090675192425482308772216885239,13952364332249706774091451593879244649214726636727135669010738258187479396762767308817544883654655]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 163438497560097107138896586762472251760378320013041371798815925754184107862354204298819442647171494250792821547022359341611301883520948906494862233237068545579012198659168171371644784363370075220437273424575534277733976496389666290085991963085122085932097177595632895442262472006325229429118090334200695411391803876297556983064340468545368409389098163283871220695465000174199459851231212392917053899252996125615901687720954920840418979258341770580073409238768492311632856431174190303773123223733784510519583631764841603516996089234409221348438889736037114377735300632023326323105905571352436422285940738534779325660298934767784312113485932619604334918144272922724365517964241836810706227085745907237539930564044579264449268018615534000481788234528692870942775502695239072742141193082007210887620677602190750658528316149796967405761164516401108250157828777042257879097424405042553308518669277368060925023600746805102913790008289551672032966941346786189185250735001287659043221729273951959479062398049642855630685102853707948754034510517374016462089118017023138806262229198267284371322084388442572108874363553555969813626680006733289730675375165297293780306504031066999778803905143983861003228101509155236396362390378489007679770017884429145029359267117207117186929365190850354928168138971224191380883262849889928608901194025764377885047958319878269377769811591263552132351034426574840096624603738406500725997166389739074983192153904507619862535622468083745827278019731006369734671727411478735975755710836388840133610674378078749715154271998981127673342957122570135868740867992154180373108509168298036800681286382085853383747946953714121700184873093030638891728813479473821094309106916932671101145036123263796005151701153370159038674679570578070983748960132523487235557563556001314513092508376889324661872154408059963135233608412861698433564713992310016268898181794766640764602217966296228749432709112604840032198724656576797997413753851158368732673468765278475928470728688621941389076507452727244798997453884279479352876829563756035000734922509882717212425268552494887843002149556884501730540256785587882186972574114106498657226171011406013331878825492207418537898504797362923262546287962749084756799200976602155995525278380533095354174237318238217977276306649225540736975618815522301984091346158204727922769250710775322989922169376724860288543934580978736212146695922031188902809876550418695818312619414446929781253633661956210436400262479271871661562479854631283857008825328851717667197100234058486181010390072794145340645102619923805733877517278308266476437680810583918069559423547072227641268406772208316931543967546231114490535452140768279756241768559218100995062700238194442019226813022023122991815227444594004512278423757485329852330225411447601669572434503249178243448918846541717843059813989395577851786586461972208845915688696363677918953580)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [79661250954894342152802745518651828850473888043038,9724273798204875751074553896319803326473359411,288965445720975645976514612,2535588955941865009527309455420,2416686261895405462082718715967,84415876716961412427884176111985217624,28272761653554499064758058833693018869955062693205117112261395104809275576,20771544757311301427809017472176335,51427853811892273944609867785709276513614311707564554402582827,358762381121649804344880391112535964154018120468530504446279340336,84413847951072157462176172469394297148,231611788668611968874241414695929182667863425684307326396040788416121528865171,766336932381516264061832404070222515524852666550178198,1181544793663738140191435904757804546642328,302266285743448088192242074,18778523406624804517959340297076498156054204829,14006555869632711227569907245027196160460476830,3060342529211794655077981507999,696965418741909699177306970215297899221409,125622431453288615953561247110061871531,1747775317402302949560148850773945526768054,19797979134782840746672587764289975,295012731618618142562111928,25962752021863400093087530717991353,5345976056401874552790942409307861597264494079436120838591,255101058830830078192669122,17120235577462956537719516887470533,2060182498991431284111826702790,5836395604586108603330029057392070978841494657348976693704,3070322220855733392577748816329,86603696285692750472554587671369360868287791944139,8631870975360497286130380581360671057534839874160570061265,5345976056401874552793601514336523024367125391747067072980,2089793919752155974379716104662,1676988607523698393455331857067281700606427,652584969606559526602689525840842817166122885036560861,1862039549481018454117145006558,170160981182107650549303619348283675103,16414785903916173145128401536231366474374861282,2476107382894056614918649958884,6130634748433162188963300462307931696872429727868724892139,255110504194207395062698478,2938981417912973143567329435799517455439444440116522297065694668182011,2089865247408657024016686010878,140248970009070351279917391575585903103]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2086347625221248337071217180953890110768099312328879284298284842113627718394732702369747369446071814062030736842157784390034004513043986344257791871767165937699298216947993246807954598823184692991390510794769496170283164249482692885529922850516603022041505419120799316662834451669992359618778904290065953091904413319133979545290298352477620023488841851104150557249486772661891123566176992294456884833794929525342886528733350657998675374003358382650489846629330527550701347941471068556103796503330722724861558438191310523839549169685871193692836348755022702615869830599784217149477038762708439590106640139151268647500711013384429359895133482832048842477970663133901302693562178079861651204563280311758354596188951738474962302525547621748894172545180153499617290823949591786274592849530225226104384661954606223999065817428878698354104834146456304645003047418292847913695423332614576248603838140673470115100158931293435504935141932570765438594992819835429463936182130343886066925767441246830642706322036351195237551637729296397422437900219624288074229617842964519374508306290363702227284661361886098785971574478292953720539370781403832488257001481054639685566076939041706150876386647149032741175024269156515804471749277245284425361716389086407095845277026825620480267199899774827093842924057401668998639956823334755425302455690830029112391025627408287575007534154838618535623331599002423353265761562710828935661185057714155848253837136813804788252745328305601310791606125442669574402850584363950420333322751068361189158314104317829193912851787541876380461966068361371820917799407467909127538671337931081235982645514288492523808690985130439864914206957407117285297112206827673114013863355697525707108209456760711734879486627080042373653086418569230704017171363130416800390766178257092819455306222468663414796878582740065101415038228533218284097795517871792520548440988978056435063425905422913694917118380920965091232899742797640958482984219632136732928447342500489044990924064004394459944351462675849480610085155708928978701909631607815207037340103573923510849425275677096971083291876492414757042213501981080559719760004053868534982266210543415416656185616732986710988129325180256533644734172319468163616110125021361705393703729728506906502128448390785623320813616616642533081706618164130293047892872838354956506335960663551342917021903402110856827538075425086270230788198814546105046320508301964275303245912739893711522752685639708716694824756374665487721196583026310003223407463129507530507603129566270487564101035663343919280908044672911093886140059082061503381871764974517536586817195551264947085885676842006136644047568261237331777506550589691799151567138315071789020735246570100799822444366094028718880307669923059324461887125730528318431254448801331669307718707049215851553109142052303360019274590661073539408006259343343525876716802898394671979197333466060324850562445126267301474244056718972)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2535603463051736517226102477377,116933512021642486810056243310248432502446471631443,2535603463051736517223954469501,255110503780012584357483251,696982703006072368314323423970137694262007,213358213499609948278101526672071054080,5709682303023148663088691133232748903168725762,2060125674902756505697456706308,295005647204031198442181381,11419282936956310804562614545572070960961377031,2347403937116210759795708220168,4697631727795997564793800620411041838882571811308622206388977906014110330871201251720807804836065793520096025,2535586537500866821995699327781,2535603463051736517227176219431,124239058336269022158457361812974870630469565600562,691532202230152467729167702220253923627848,68463436490493846029255085895156421449,9724273822131061032627258327650076010973418411,170160981182088304047273368893250360237,3195138774931180492996745012220797906001278356196234931147360500110258,35274102256438542029749,20771346656669768707947436964795319,5345976056401874558238119385071550533171494015848833536997,20771277247402465701306466747470826,1393954106113985793997142949247594875802604,2347403937116246814985301218285,1301323521556566432948277552972352617534454,1808411021136533680966225306992450551964623773426617853692060224941221667849294847]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 81052130801801115724328551561895262619690961901704968266811608987528586983720361414396321884750152935516879976111844510501131438647736525433968523599228116933735514793527272897590028970024059250591714616403448959296514017628010543766866554849826609997415243020451105703234553605469839834870614024692058735907328488700901534046340266148475482744780612245598391238595333368753284234561160381702039437100421061648012324048667041158121604115990520443974304489943153814223092071534993076946042681491743446572191792710662692096560997730215647629211512931048476920094272463083997159677107333148525148722242573734409844038496815300298214720424251634381531503658023846681441771062874786407464245712964008173154736684600339374430323210276714108503318245288234455345300715912375164901308988647740730585507077914231539300779912100584741492788030561552733086820084491374660446812655926923370065708204394252901449137397380100962061490252324476088714867318889272444585571426817236633199300520490728715045311391967160825950159550952898824374292555835900594774263646253039572854546031603019475532741659761690642927010009905180146583971090865814796523443299549784940710364670741050371889974747307967635495551113377588354579600505883501492066604160173136436549005136816935893991560913568533231970834473752532821716657768099807223202165308912401028009424581579508582359689611633153145014120406394912041145317847840777669323042348583655930715176214238157428087828794147720305963135375892854822029954490533714479805050922046455144328637500730527220570905920596641699336992195572042268282364866537002082791604148868269721922851851339521156545263595376263781738787887593151380628980407903897942314907359478209109375007197858581919687534963718864775045209656648646538538266584538226908276720946853232224927534692276716253759326041592974939438091776119613552780340687645641683028314179972154189580871664433985020665575240485476837687816945765553796171553557240251068248805382490757218206335596556466208227348268822785634482074254353204377394535817497405293781324902406931257853481954857692744078662100221020163469958546562535973746821742720051880986649938435159447236695066820342597934982238093809274233634534759373373873594135014352600659115858374846875416126621558582711011776587603579121705775116269091055504474331323600066374768734658505358776332030094701179311777030958762080160360274131301334195882224045313535954239933024854115955514725132442739277747911723202374210817532695955653840364943062747108453781219465724899090979718839825054727994683436871597037390098784252074508546580493064153173414098007300510643299030817572539357140695649018685877884659759604794494268784995737423231534824114479355101508049453907436718553285803708657491144424107699237384361442195619266423299026187252858606388893055894625725604737603182137166282729530874945657066402381731496087858018506335738337904142166589852764510192994496)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [175304869889358400647156821,19392301272049318647697512009782419,9724273798204875751074553305645613628154369341,5345976056401874558238119385071550533171620116638668346710,10304464451482188981087557903177056,49017397729594284086756544185566579022454636715041506018121110,229718043531108428878304665,285340734117282262688093594,652584967822494452909926682747992008443801283769324958,5345976056401874558238119385071550533171385929457776645629,9679220398863592743897104552811947070984312319]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 62866446822452568667949330738877156381535566854042630828117545875800505568529490870941992573632162964360972030562477758897345222689941528785811135929528854096724452572979198690437666501240289323566700745314300758599698467872741450285930509201845978959951649638750257550863893854044660892811825527479070817587134006913031306141586699562463292087716947202762379202988256628609890473512669865858586274690424319695105912651433987612857591439077190345681885625719565565085969338036933413083273123190938721248922944397046103835481734921028719608654593992161206661110662953548711844256981398495599762837462225644118844979343636800630240907715650672866667014243345666939199682253444820621513365365024818242272159921230957967651726147564586100048976867144637971815375501991148162444953072555828347784066813122599331743475566285705657763573761159899557646702202754542680528940617621994768363224467386410046078589208191687880533877964766667210130847907847351212209540356259685702970866553994124559924556792988986371551900438233553013329093358251412444227003950968773943520480885728974174923919973158033874898677991618656950076102073187561765960872162984343680424708448527803063347430475392636821030847490969422102402520786038344563646144277739164961327417137700570545344516341974717136702354538839435988841162207227079077091651502454503773327293817841560968195284660858725693975861113495460625355607534166520516931949474032633477253620340015968779683134431172139683254322926833718289133018665478002674678658480236066730871648537915354124715803460705193527749192125862520892689224999775860888790851160550864190662871992628019857299282454104059211413476375807698143952952162241106433341525815706281051755592728476561772330148690772159025479423353867397934051669487449183144707208215883897161681039741035144099970928824923344648701012462582040670759179472188191089155730286277516183500413839990307229864502666693542764446186251929810256564190981784572108457734490864589931653343857892278377968096095566099508423072006446046928910750412925027487253798943073207200244415636303497701853296050824251985475313814540013018763764817433637574258758234018540368454949258715090762275767323099806277530818608036164006748146289469894389553381871032536863731572274959542229511327262672332308591023182459492758239937724779973737812872066857843161486591185768735106530819365502444696851703503862487878089536754126619372875506047453207848252347313931188934997220358173400161565952493297987112479509541132373789714688012186292341628375586829005162871075452070008783038442473006383683187729949941754069335735143106008030944049372476873539878565235006544145042326700228510309960796504917078019632680346617728025433200459354088386182547136964341347091247969153999323248459842452620276204554547289458213)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [712450635325332918344827977548002063688338904053634692,9724273798204875751074553305825834579063133936,79661250954894342396231284515135563012675956823858,79661250954894342396231284515135797261429231245126,8544966783031913252263194672742146377236458415555143911678186134844218785262564346468225703139327]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 719275983719680560497837815540803834388592378866626599683187991498658468576413569911430771902907828207629494915839620029710648564053442146939124059345633672361787304299383672952736530152994353487280263167922063857813768209736998409503418744878487273390236388139883482980009077720425713909918395060781118084424322021275923008216162462830040344636429635087841967444628523678097455419033051294726296184600018952280215243319106021290925152032618900124327983908089952892212661029103724164811867318899983960392228240904200325496446643736001434747560126755966331063701655076686648063473877599416295900685944229934216052119631202730673066848852788169835624107283634542903839060139511815868151669177365424265606746505802455827469053810642069178459787086190366709798401466140570543537190756775755542195391059327310936317999328592383068211619650014205411053817386268635799476262754413336520392125161126641419729416797506458020771259038601026337336927413128704280063821827380419386325095979135871422034768353266581496007261146198492175167046443858215807583077359011909264234056394426353913972105722431214268380453853788926250231297845357841653926979823733623339857916099168540218476861243035752881444321803505348409567386957535579617146836435911844705875249827873365180721630301228248016379997791669635394399489584271833682505746750193255849411732646199120209440907956527356205571201433372482787771955052741847645152361562280359726370476448688154145495919103219613401815684799382552174717290579064687977261090844193201570795893179177172173646883118157394635783737819164629361162361859319732039128034794396101078817814772915614420705665897323467922979927815521649604163152321184936089461125041700787276892473726899360731565312610716114483987981110733668907697364432026820018854947449582660404641835590022903666119505326808226639434043023116528379056445884350432226270638409574804978011426766441934394246998651544013046712320649025046797147536955240657010574247822679314483721832511108286706841900237113333584269598744877774450293894213663002879522265176821962668820982890749786101925674136269736111160110853327220154929310155494922286216264609524041869663006266149397887827775502371253455389082694150601209726921363606256474216729976179272487132130520999897742010158400440104590170064153276512197601004909172232857151934605985543319110007619567309556692723356834989408000392402187212078590078059428432807053600529540622929123254192321046850864132700102178859552118472069248490605427377688996673979860117777716499447651066831229494094298673776310416984158515922386267591592858250428168519049108725955725793725637175421380622367651846994191357573820957860578622471561310683711720277834331326504163034118291269600355335927987124442543294916)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1187045141382431121957342932818066190293171,25962752060549764298607204380891316,25962752060549764298613802255964341,302259497341679523966441654,302259201455001486794643639,287750321146486438779934905,1862077025591779228804946745530,2089820517153259101982847523018,766327431684117104902635736137037685750895129532487884,139949308749822101061003533833106374730795984705753,1020149643147435606572920232155,1146424908415172569414543294023179694298453340359055582,31073919300012798323253779356965096,75109252228188723651690083224048458146,79661250954894342396231284515135743218237460896163,652584967822494452909926682760082890133631624803178958,91353576607006221904754499134841218522412118628816,226180500427474557646280166076314853095901392599614585839122028101946909317631]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 929197533615160559402339350532495282977514651900567463844019795294122053946548848402691329655421481879607025719798139328152673283032029769297348975838757659553301825482575212164473874670494597395834709849379585731648230248795717117254468210209619770778908159554793886666285648038121568484190427234069529863039357860069996097462914500444315154326088508427795259717372420605015579473556959247187458052140768061404917049587446750360385579535146738283721041294098024718053291462057383863064677421579528753457401757124928456825097537992963998696340098910374886321733706612944948432793785917484373868618169828715376144381157395067385331656300603475841615027254679955345844380848359450252320988704657080965073704650262094540079040712817682921375193075233247106209705207140758340847030242978017833043613857835161764186331100577865734181628755659017945861110946188034268768241196940279774459772675634618608587854149625350975596846906850399853685643654609053113844449944560071395633968809130240018304734582191268905134601349351906377737311223955138311360901574252245067304652671457709433746837913462728123408688323419076529401501469534429119351350583505872738386107834582764866464358285536216035331822161486591542965231971228250410442938608194576840512089926479116371602054487907400985611749448860318673111640089164630662572894807972909025953107408434841651941544863756382304009145926101197437515822783546097382040970891506135851263470648370303821438557234442091148044321216655954835956728441405710146507030352859968711748989955246665488114563317767536024752013432836825293847115674445177514350248374034066921034472670011112513722532950202550853882420712808791829684632368812595023239835110218175204035131326965228837994866569856470102796178435173991261808596793603875566200356004430224213285123109228684690299594075377551527327498370311041507923004132441818849023294680071447967407859690999589195279093353272418718396790145123707176682171066306532161653732148213310133805426522491695061515309798470098699576239344093579202183105206506029925399536708057533039662841742045936231977220639320339461695765197563047262664885995932135719757109436847002892039235593573201491166027380610439233244186908251915765819308452412534058836113105875759885085767223401225067796596393846783571676213877504094468775218929184778465286709878376087349236971396730655923947139860918218912702667738907252509401555124554507637239463458563724760997302986975346566645412979053379546611725802227131805683765875799059416572757448273575599724580249953434007571181127759644353432083842306595314904019491763500278386173497156766701858094077935547453708792101508832601926806195735734070504952216444654103786081531901598711408722406996739792577552834094167379725739283519046815890914716570253287919334408734312160928069838148028440336011304)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [302259201454988291581368854,2476107378319264084638681160215,9724273798204875780789951723039031154569042552,652584967822494452909926682747990532289935421167557277,50423493014301752060231452898396191166798820119207999473375911,20771495222784769132556326953573033,696982703006230824638909158721163205991149,5345976071016935641929897209686088906600118324967693540256,6130712573762063660590314885310103406987160698297470868387,28272842497185965960096217554531944014797261049176104902071161236724046770,5345976056401874558238119385170603873301302187599653166030,2416724949292538617486069357519,44196142193192153386817889259403004894642645235087028714920951,6277814187483731046465246723706794340310060580263636720639]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 25998442366546259968233340918689349823530943504429702287107605470505386917153397885784228544121133200418229553742100936659403439335347193932435581216828833824261290960663115943127824304143329789245679631044968303971350057356860580815779803229816706134387539687923132607112199545356202726986981410979516453420234235545478109827999899200671117823273968621135570967612457610948582805704265595429826412062959045709091364088446126447833997762360152611104917251440675187765638117726633178630693648528747444577773505924265510058125990701089409955168123998665382413403259924702136613890724222802264391885603919085824285768265781095244893770100640190875570374663358933298742872496718206944368230298192070938767195450738475023106934200829803525289476628260836205360779531120991586423610580967089402863907114760628202137858489514007880560322111419024918095791399971471300224497032374621266898923288456031858725955519078995593818152270575311209416329529198227033542842444949556623823815904468091376082814944729791838795991594651386247070447807400546884750379705355007470903140035259651294281270091222213812946939612457210736040113292663109170655357788225289680238197103828957519540897545569894810550504902899981604665902294978957213265064199252437301053210031924122598132667339893852403740941489255292668642217277732455820057688339424873683928777777031221893338909775200335931651013853632799195205886458180645946125640271269590358577882912454239314099722436878474623750625920967212909791715211150554633715427596688574200131861416433989664584722877407616965300142335645838215315110513302983056340803637701177042349146256170216294039086882248705444936750343997447571597442832418880424970424754263052299067981347811616040399505565397549782544432822231696901196356475244157151792210048965680166077612876095348369415630677439113632168268077838488817651814398747527692589925339146881948236610731521011381738757218009586168984947735429119027288517545700435469417781502473978791518322004984606661589419384599624319004869687660743662291537773011439720264079630018600967916893566956604182822066853747104460110688313662925240533556249075903141974800892657953000998817811027879497799751161442297099944567275969956594646072378170976169299863997754652072138330635950753584233869464358529204515213333588106846557294055310385767974248514792071190596726226349260143261303240404993912806322275534934646373977835243194745622035219800218226255515424933263268737302452573531023734227606738658919069353686467556361249126237263712491945089145568947229569510782104274604340735538698060648171696145212530202584464191804284528945787931575828662214887665068447684443873595806119848924377488357139095928109285632975494191829796822251637181388937631809758711777185930780569100776821981200996323275436133840462209631634013544946703338352)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [85080896363007256885965077524765400125,1393958757843865451113377793431063374486597,84412874365696993871337987966879325258,79661250954894342396231284516611680902516755586276,287752387182086579725753573,3109852876785516261933929290986,85080896363065286210822361660052200685,1257202349135034730322025749144074784172268927602056453,85080896363033853696772495933120109971,3098044531815072952874612313689767199595683999928960379775151209575764156524453273,79661251172675723462252277280182971158625457724888,20771495220366917493327068604161497,766332912716795773154297302028343431908577032249761243,213515740667077278388176578262924894895681427625601817740642511684681935543807]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 26965373163496224102266502068812838706254252663901374126603137291016261203429343743246620198034060648091901033546223119609493861492074867173978241338118775389222646761360061515603271920009857533557880686133647029209257511026518033412640191772966947103382463383068414559484587826412493775533841122798640531618897086973344945956274689950509342419786681118128383839800033908726803857670336660797310475605732099393895770395384210679472738152306545683131931775352116026661071450901825857822103768356872141640755842520418016415323257759646239424336645725092102174224712483598032468766037829679807952087585436609044118617993638623040822403976669506957598019698878080686145624865010386288428593783988954232223994981859719760860205095635431204726086918575319311616734695254738853930888233815061502331308779302852610586187979213435602172042509033745525351028369595821399242563993436769307226262488654692163216451473897106568102127928857614697577073645758903590000434915785377490405227591224157444325528546424191280182750833325320588093982074094581323046742752916897570392272077635975150545917763424061871205037897797024329290980871394720019432178250718309564019956276011153021976047006432067854481579581288951520808748765732259646100950667967342256460847834482673626070637810307794866992174163454382761408255625317683277271880099710243169506987055134043206734307356653374379189207651214401153624871354730856414428551656019561192937432528811413075061012674968985085870122345365958296071784966952635586341625676901701639997824673061633562036192164076474922746348617748281529710305925362972885394670496453091272767979464568289282662429443008811180184905085658224026750187860604065762324479506582828025762451182837795130448286866660985431614957944675355367458600442752968058012807471563829766818316711162481724926640568642370500802093449288148356070779456639994559804432993194843810741370784452022276898035189089588736341262780947407398971785591088383503365873878298357949656293047501177140522152752332291310868343036854000621100982295080450006518166470194879388861897284342529671953745970818516312559495317880359702388417627966342358971440026919385856116498708783007383342818058672169044887138984711259835004098313387016967907424211977307737222153987769683354921018023848484426179199044848152718801106404965692469640220038336189231852422733428721664115156537530517429335254326525789223822174853420721754559457130597554703179131945682316654064215799216856900143104866039319005734979661012130475626719797100873079824149073648131402846932460519602092094561689726341513186284045643723186635847762263425865687943785504320026816972988209139432196573356277238922447584953229210057441159012136327444169595930292638873609700335294060645224695536446123086230517712584874702829777196745132907274408009665316)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3169280050826692272139925970615,1187045141382431125584710903691285296504504,9724273798204875751074553896319803323252137663,652584969606722862805129296602469913510954275896745668,9724273822131061032627258327650076012852469448,79661250954894342152802740681177662938886813179594,35274102256442298293964,35274102256442300128974,86603919331259683943920573226132302901907834199761,3109849250450833332205639360212,9724273826121990215449916412275536753813544666,78433620489962655892943373659790630638,79661250954894342152802740681325236913473701469958,696962762638707356348392195994092699344649,5836452477097276851857753663920494642014033828003655376736,86238320876321477049768479684157017996018016247652,47812194172452238116196984281284198281310141520988373913624440,8544966783033127605618038138677350252055848099153155536834875473330965291734001325224703275491327]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 832239417459843612220338335802406213867272474866445769073660764881906304792880587601104083943099295334652065938920295258314408126492749053358098221026497662776397201409361144683980497929747932884942229262276132350668916387734953696546041473711320887773411136067835748533184110316093515969446384715038587775494888026824619345744502576872980922109367461823610037360371904329448928393641525033826920667087865345942194560929428530775797046198054537249639139089453135815817333593079986736023435167940724236158699003431635671696644346323159115143298642551223615035618634465163667070169303682069159197951217618082238218466482892674703642825158706743419180916226893536772337927474202797994278526497570981108329346993627411039237497415312003073075621115077814477083762019950057910115581762066072438451876621305118141156461423740060320485187493412943986747249218881196314449638078670657884295128918427956223510026443477833433826472513449496201679509637182687242778570796409913339176208619407627993636550538758315028817571191439601710077381483826512267533335554410267055828000941660805759648495157334965216181684586261101268349697535972953785210805734787118010263411551587936858917986674496501453375967601997097999793985519856662493662249093725320497273065761881202712438302840271821551863929209238763025194686444044919833238113124768745126910601014651718409472577760539646981090971620753464249130041041060763990657858233906448621987733675487389863409901107212924388217595063706521175437643364791187342593661564514145634029860273406534287225211952873727136527403467425833104264819601396776521994528262075313278930654087699811306247440053311554980203178515294532082245068740355591846077172804439116398477860790837846951663147626443413051195512128182175142630207534254168665466670832401048154041472059464619408396655192035230257418723857310054540604616090198399600285892103176113319630846616759384554725091773887010349035732391457081369547844956918352219293563951948605849876915231113090521160331199944885725515951360933749868519003317819221584096162677547549312717407806978612771779747967190994209620523685911143115933957139594701930149532431541288542143424142894143151208799923621891398498122620700331070687611838145696249975362553261424887745080780952612953518456917700984415947470348871375822645870772621331343844343610564895604715109046537263879431231562434858534703511861325215479683302252005233111275169823328891986678490501469655804510913419797747670810544659310439020768522362204587201807675088162859829326436366229711998657165548779890487912730765535444387615041669863573135757061818320695563181573132623165448711591335996545637146112086541141887456040545464608378694200163227225977505104965454616588312133646163357990061701380928451624397107003982856932783052515715323741426772448)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [282921259560937452514992140,86603696285654202779319400891745414532636177522792,9724273798204875751074553305645626824709824786,25152396545896978382392518183149899,1187045141382431121957342932818069143085550,9724273825454131022089548009909593664358638066,9724273824789517024197090073457690133413159414,42387651298886784107698982460880834878305714463231]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 22137135957764781704106720798901495632894594833195966950262618495850395490633955330156381153907594443861499379493672212968572657598468301836510947843863253407165952059902349710936504510713317081500620741926515374377952097084001472824287923169988887703676912817965994377304435370987507049990028290343792122200927645582239805077213396957814801210017486376002854982586714083220125488282888471434293526860872068146853756334066197343819371499770234843132075978314345225917366451330279936293394698607392603351158322679291106375194193484453409939003851603441082770431607418048320175953111906459565238011420035470080128473970647485784297644761114113380362403752195661826307738769146789370785909049015356840422279991206384853494994413058179565070215925334586555607823803272702920659099184727312271810861836008310918148027188661994697215844023803838075470298667771035686484584838075063227857622194042784340542532660161915419551856608301620871992241068263874831599632086380148327199411581941683629858727337242518423014805792070699940526542126527427246708595298111026167368230802613122336141702743522511895217933308664012152233413582615253082826005392060777770719780717541602731594849545783159679324397668616437600871730146567033944172295308601655937876617814525491194675061289368067758759887845337925421008967595237509940237776176603324970428517573183961568056755941223869510312357754786066753499265922851314516559219136457728554000389973006017815563190537658991681078026066327280664134838061309212052611141553758269769309391635231154831696024226226547410376612239708413080208102031202111578418061078084166901879384920045052376659646311292571203687800075684635108885892771660239978455547570158194932209399796373162813274133438095466280622213680910064970180707280373595291448276807013481693020357306031232830037444240804783762508120959740980810746600072760249281081882760536472536508491941853143464312982888751475863130847850998235286913683279347506687704258691711275049127418833048236242509911804766071378612654646572817589643571235730810175938732918698131900985571762849799780921825220457646532682789618322546403466334385576191723892858397089440597308613265268786229325618807552792151263359251064651382258990157540775194920775847594244152462898839560769338586191342689065163595297812188532224863217691571851366558937618816702609573151887782236340763949623224966084714557486861577474255342180034363539320212222897633584413263907353509906856993856621318061928109005106792806028962652927010874023853259216599602698879413751538838212341295567970110659858310270467892720354909554746072817062409987909848058672250567968775159956782847796902716151225184968051411218863365982093076953285375222981292640264444263641358969322094309143208929100593596444585328000)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [309521907597383360817652456,144902971360160049067058463478767346502,144902971360160048476546434151480222535,144902971360160049804928226427149411144,302253149427737035877081930,139583130638899433564232686638653703338322763375476,11463770077186122725874943312532941769295192985,1137478695487356781404826227676971471220791886333535142,5345976056401874531012870601740291833113781056244504519596,697484858559064472462503334880485562278056174713496498,76334903078371593522247798380172108229966703539257837385343939,3109852876785516261934466261956,11463770077186122725866479060710027908944421829,93911204472333308169617265380810921944462922802128,2089795128677885413653391074262,286549955481165002611778519,93911204472333308169617265380810921944461043753956,28382919959428143380106780236173991118136605447076620598087159882531660799]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 8417657120634746939565692880719359164651223156868756086048970707868570447361043557743952459402858945217085900556220530941284521835634424351851724142768380409899162132462874763421156720085239256625093389383520873234030570405819083441629759311100343133000915868392959939416361012538014630312002935324611440383933465201596131110641223775296681731690998967277813479186973806240286168607821190849581254783586673848903258058453437122665888013087893731991702119707613718139161965166379775172611688902252355585444155628681823255939136753483023554401111567460479695476707151472901981164403265647253550449462444752419179194174965687786182006779389390891015158114269310215941606361013276149838147314962562903010955163766035178867133649515670776499765805646744422290420412359155934903307255764672145381192786990271913990505349810713848544412380380539914315144168472322259994186877135265323009526313981777816358998931508636992089145276466082693075253652444140299500117514507586340093395169882088326335115439060101343473688654090435240541964555669840023026985122406437406999312752116749794572894251978357510987774407855007333582140059039758984408256014274937557695865457261960378971629587004661110820987113361829905700806907163442987309245836094561267342940609070088304541673753578438010245936662950947378858333772070872422251726395065748251377312745734699405629661355261823834124121026393191822432171479922835492311133530736523441998445749346759678106482346087003178678440275971107736102311349894618356794463429035981079011015089490257412595130887636096312300283751971531413771367373495290699516543843541775508906982251228517337226176273663480432606814513497161651515645193899766059773605904901415249600386840137069807849216466154312442812278377341705377378018866506370133188395290914828053453531351038479829096525672053283013950256232086699089811974311262836407700678092759926184774766254633791046993894016331284181972214839557727712129123649602218248019661765526298891804922628750009615324974569119326537673866413731967193385350300075752972393919802127007587510423435309033789684765942424544666405755149375343014227080488014855870631481402618265622989013648867920711575443837813215993873404854625358249314320595449496819586016404129214649248577555305149843554469055729242532296449115505280795641952187073227807511401459921532432244880187574055961793868377224521388785552437008221411053007781419211020042940332453564565388614443630202362901571976727216566179236939690086784831161204224044561641388965866664324813389617688423938140972332436688627357087222048824905355290323138705193053748749323917053072058488025101266603128381087933589844530994273915114031828089196016927977133528324794643445929322277846050867866463420487567977535734768333744009764752378909233592558384532992458553528676811593018969216849351085063668928)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [222464045981689858835768364,197231704273248876920153638383763450762463278679166836484440939200107049313333,8631667471124508544722466787306027163369622589374265549915,222468621639003626236437680,20284291455080877379758658923422936,1399385995750259121809872932215579577607414,1187045141382431125584563329738695620093184,8631667471124508544722466787306029581959275817716157441281,9367265330740135196739126794366172983954449711636904076546,16949753396024656018686685378650504931224511749,1187045141382431117121196932532578062099718,7552790610354922788438191129338249489208220325258873201927,1187045141382431117119868568783295184037128,1187045141382431120748417113247428754990345,1187045141382431120748417113212244382901514,1187045141382431120748417113203440773686539,1187045141382431117119868496712506469704972,1101560831248312511286890140629084899513806762237945101,1101560831248312511286890140629084899207546594413962510,9023986329586176092462204032033463496817105066626879776015,1101560831248312511286890140626666457272506977358898448,8631667471124508544722466787306029581959275817729042343185,8631667471124508544722466787306029581959257787924485170450,957889374292135430815795057288330201846568235050132757,957889374292135430815795057288330201846550642864088343,8631667471124508544722466787306027163517322748307430106392,850135781575002620462473781947871962557914428752946457,957889374292135430815795057288330201846568239345100059,1187045141382431117121196932501782609716508,1187045141382431117121196932501791199651101,7699910182278048118841921996459017746020801673135525913886,2069061693850666017905794159630304301475105,138852379820233982105081326621904936407601674904868,114737602804274083954700705330067337711323832050982,1017752481357209214345418067289942505459253340829312295,421295974090743846285321801393492578782004426980943195235855295785,1143465006193864159758194188765400499642677481821889834,2069061693850666017905794357823872277865773,2069061693850666017905794159619299521520944,79661250954894341828165331479466962015942276474163,79661250954894341828165331479466962002748136940854,652584967822494448256330296442172358364947878922609977,921971510053091160698021298839497781726462847107392826,7552790610354922788438190480231817530154785463554897012027,1143465006193864159758194168955942314783427388043617597,2069061693850666017905794159619306500842816,5345976056401874558236790157155013125725940211523647366467,76736637589423187531686926699447689084555294759571894387533124,16949753396024656018686685378506343563123418439,939930442172613295757070556208376189699804886102304072,5345976056401874531012871413224868257464578584523842708811,16949753396024656018686685378506374349985867085,79661251178120241332917948705712866342143668446542,79661251178120241332917948705712974441728864871759,51427363392359438109462494407779290978257741696488890210116944,358762380116329729073772830454383874177070267877938843313075316053,7847029754201173449242993515162193609971246822246346319191,1143465006193864159758194188765400499642677481821889880,652584967822494448256330306348113475658195739152934233,7699910182278627943678217013343035422542997275888206144859,9318282345944576338047918352994909933754708940452554270047,89526699560316008615706963516549414478757590132064,6277754320356376722346495899367298929906484425739375404385,28272492027757745282002714389269356605268019981887861422511847906703500643,930950976112852228227627116596167346881068842242467177,7847029754201173449242993109306001012641625284583552378219,43794235854044156381064894601795107059364872453088604398216556,43794235854044156381064894602200963251961759334736511225488750,7847029754201173449247646381104452710033544179052935308655,139583130638899433564232686638653703338322763375984,5149866564130966250570911593753339004898626317403285813341491112633757,652584967822494452909602084966171067452691532005434811,51427363392344090691895577897326511132635025158296307946677754,247853997311197826335270397,4169663749444839190401519937023]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 28443679915476209828776218423286109242447260915143994122858883330296229212526756744355540171561908884529445777338064309867129537214079681853835435936834241000410933551198720080784344690813956698952352213899061204139580335844309112730419494268604059947584833009378477075529528716475104024443018135424341024009587815259882324620639963000811300368107702683997863732136876008627273323492668553832387333110342463727203880746057375737430257391094892057290491154407814328083862754308251577348984236139459647712322830072046913916998049017782530171649496139495301791939150074803650551568981433475956106861475104873101011905782724182291309413797265620296453743324628303701640494038949806489867472025244787012880385814266974350082079910933229949604067476898982747301444516669875443552808791767606038852270579547693988677007517940986484791836759848624117126476638698396492545763885718814519855148724944667066042231539718278861304144485642132310170878333205423683523315048339737888175729939355554090484050486014105437965556010853078483431228201948487058381421035568932415762441257773977127520216016295357034275734899287805527761996345989885041204848761330832334193786686600159800208357969197292491278026420782205271941856204288010106015995965818341926897649349011301333539376459728395365074215847376474713635846556637725746878063764580450788036515780489581096887625286342920697203698438013004246718645744791383017213995697758677476450624880819842938003381215795606625572200176127666783093343647587583007280316420796583504473438902484600187530452910683353271522578471867870706591185919855692558244334156388532392072914004127628848819879337510521465402955593929988826603610036586535461083388803618037907488676370234191867125898873947677018599288927038532267186075256914745267401889359559757058119977822651028474514431199626810723556398826109024081387428514503339542132414151508203417800244526243007236262158794915294895978109796420705513744163814425033643793904060008425206988001285807562891999953094539329903489984889385123626954614902946075917410263151158278421258904468433610967413873059562446841686876408080536499218793035349726883939284295037863790235539660054390239112806265980566175180570722353989962262650390711775882910305635259742820536617174259098965636836430015352010167032886630254827045734877854242798784437320200919884684078095653033766176807585640020220291168543874819846142439209486539695993511787919009548815929640580757841892629074978600468717308546648654149841910897174989884391511964322736052981431646503534975507735477697894154483570831918247519105449716362785995279647470022273616187793910012690937407544502877509982535595027170667973177368364371997816769049933147285431394998038853013966232184872106123188815895562165388867577463116090741340948858095994591765637568171817534654693559576870295079236538809338193173033623935612630489351537272745212964149769557413019306008919785410744361654731661341070478872075780449947551910027511459865716934987828068202572208484547835018287630161842976627313230569272029212120328319866446058353342835392841115007779989)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [51427363392344090691895579227203583658292560045777653051876903,9724273798204875711450800642136748751577867998,79661250954894342396191660762472054132408633452283,9724273798204875711456845861728810439560587005,255111390304658013076285182,255111390304693197448374015,255111389980398839905609472,93546453521995046356604618988317554619301403485954,255105043597809948703975171,295005647204031198442186500,295005646843743228252546821,295005056547932869546895110,1143465006193864159758194168955942019383320629558044423,921971510053091160698021298839493502027787950135109384,921971510053091160698021298839493059251856197372503818,921971510053091160698021298839493502027757161930188556,302259497341730125392996109,302259497017435767850231566,229723652692652838015035151,921971510053091160698021298839493502027787948255766289,939930442172613295756908178063912073325104384273377043,939930442172613295756908178063912073325121976459421461,939930442172613295756908178063912073325121979949180696,1143465006193864159758194168949897390447377070269851418,139583130638899433564232686638653703338322763376411,138852379820233982105061514744392302074582942017310,114737602804274083954700705330067391763314916321055,1143465006193864159758194168949897390159076321347430177,2159222542708020990246105671458,302253149427737036414412579,309516150195402008818050852,222464194402411537434568485,1065642967009268241169116332655393368564089279625488166,1065642967009268241169116332655393368564089271035553575,8337428327278257883917664158043645362840221190356529506088,7699910182279965988390129337648036354998547040742845376298,9367265330740135196739126632087083069483296000148390209324,7699910182278048118840591794699567704679453313938412726061,374782205314667648484763438,124237363446924952923024656742871255760811938735919,2535556311846835452607542748979,19229883526801686524840742319318836,372364058473490014717536053,2416714067189202597157637482294,222460947144871453495027511,697484858559064472462503334880484971603851088331990840,939930442172613295756908178063912073325128574066157369,379620269830417386161760058,939930442172613295756908178063912073325128573529188155,3109936301521596900923434526524,27586226269962689858565980461623101,43794235854044156381064889284883292325491660737546404412450625,3070215826380479234160023037762,3545741970973353268924210734915,5345976056401874520122505632175407032018818452879164794693,19797721619072315586065177366259526,1137478695487356781404826227683018461592229042480670535,20284063674113648869788077484566344,8337428327278257883917664158004030072362067427758906926921,190097696554569056433659781031631087434,18904463642770898426850956665153355,358762380116329726515520451691640316178279096010675977137469450061,139583130638899433564232686638653703338322763376462,19311151821751001351771730061256527,1301380014882746991000552172921741255632720,506859197890785505139799297343307117106080938686412642444368406354,265992607476320882978875219,68301144635329636276343030113062255377874104265995341469247316,20771386279226051804830932150019932,939930442172613295756908178063912073325121976996390749,59916321876068679575390,864225266853728,58293620997097221678945,4090301396164705704361229641571,4169529558678970041954773591909,652584967822494452909602094869692267431701427803580263,177729806159241852248024937,79661250954894342396191655923669038047589720581996,20771277254655430323210273248667502,7871549682855027670981379933489314663825584082502690989938,43794235854044156068843566138780964116859104011444877611722613,18986494617605594630795710344161143,61872460680048353925966122136150554387705444207517739122616188,71515020723845421764875597155259966467757580211080612237207422,3222072389104617785191416611073423939198740908512878326542223084021633,2938981417912973119618797517353252195106916302908722842405555602909059,175076843270471984411657748296535714664403450743542205465029362613087244152042535770482586,9724273798204875780785114248674961179326474182,175076843952262145177829514648210137681434586421925889211473976062355474154430917484570576,255105043579672403549513696,285013458174934956782453500724079166546274147328447386600990472854736906640861838749761653282365387997172175876228526486246221823]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 373248861354867913485525307578354680751446988559775442701242904892465962771724252695765760379712185863511971036060771734129192008343671000295098598229746415243815219388369625185627469556985748352150551256684692683258353602007573181793254775323930304649207499923127145152649105919624704180645720564143347020795362199276399113885521832590821221190497635091289976801955875647574733026465134413958861856597646130913027771540417640780406706189797892000321511361061050379351149026972693881139039467945018958967806652986683956576288456465175562625279847191646509662536283180585473947930889456457594387801499410680884300185426834485606896881444214135436504228886873850098458144299529267427495194226738139932319423568422282535127157046961615133225124810099780984728287550596966539251939362835214613134458584275305037869689670491578794405340944902361384866524955865383694022087865855972188627756680289610812278355094096705030111608212190101712467082289788717006652387856558889639361271005046453605288326643253327462807580719391768362084517553060279236294834939082405389889070696022537946466768869204966576665744975392746828956232669318649223572690086349887960675659748319743486421365199384044485353076210934462857770564869191743143933856856265591413682686129427139077514360840892741585964908323158503621429326069124158643095168289345282326809810870521962381740271828502098419580352356080884412861349261702431586735011693172006876215333813638440017833779158727056185682496844592231487759991997822469256718041811265083282556522216399135760688268969355672736701686053604859039876595253683774966899980305937905984072011065990968949084888992699779700854282166485015788026076814512944120887713147807513617172437210630300173902738005482180294196926552398917698555465551251999962257073019098091400023206438564260405056921447464116889129723629971466666426050794541604560897294174187178325083475639460451709020103751910087651976520731201138926063358024389087386204384916197109348145820660221568647899397050388136631049335045511475240869597094946651511386854891241509283824572477219291458703449179093977264169824092349644235549100699804740207263279729873189286783848729547805944928657385501269845288836877952562163287887198925433491271621006715078158782057452473996040985216906738973836858516589791906640203830351165843454436264151374528992353721291226973227303231258517209679304502834913126100669894935614578414863116959597254591054517147014329902543562508694933482144012397158913030764425243148502980269551349224058979482640116533346425837143942897430582254293609140937406894938921997160798909990450414675260816230891742553281799703254393071759045975266446538634588253214523904253895929298778561052275674808749580190179043913172404304331282085596241882587562551728178911784735391571911259023504464375987338573429205529967797321661620411745802801642328558213197429997410324640391744430546915898951832134614004408971451829615066185851571248078260256932829204233374596439729411256776538241673688142092506665758814866812522626048804769586257820189977057218315701849311983852165086325816807689155434139015985941383974502065461377271426909749)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2535556311845610350360374175775,20771386276808199913386900528588834,6277754320356108917400803867708746381706671249603565643817,1187045141382431117119868568770092454570205,51427363392359438109462494407616912833793920433691157114841315,2089872503914981582828471281934,1187045141382431117119868568770094870489402,4728248040542916658641730137162870908514757021,1187045144384237674623398289762931098708411,9724273826121665696896257395036746267717724671]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 57517783738866733273598033088143935233286404477275814995787587596951515122465118708152236732658202751030836391216109915700028130853319066507421885734629541143562723973501904796837459065044540848410425638318502917085835187264767427521963378342204609555631293237937674564281027028233937455943610639833305052993218255959941429547632609750328624818649632361953663979336262339940742776739700229749472209119358706947884076889436887233062412611113667504123936986178403869968618684302437707233327892372629518296841019234081307224336003889162720047844571304486296708489958657267345550175037069878172030122188726935368238416723455716823154948459223522480688097938636563287498300228887325845702412947157371024077641604790446707818792141477862638080268379555582367858604362980078719236849566148874095827922510411649583710017441525379134376610292919860905518311579038085676431268874311392696102435852381717329153334481382308627899220381244673272655968310005650004635164108324412906368021950058869813677200454045444239430769638205410351043313279362465538089223610847406891296853106179299225974571066648667181813250464044532833316266194452037729921241727559533627762565084529147885890936915843426825776269430363652453979886268223736298091418063950692216730995720561254074880252829273914532643710523667601409353535305823510548670407565438248553185381472917328039847874536044522308999030266258356305790728973312513951485759712680453712597013288276732244342852676624733194234883922898292551416204562437657199854004195160639563690984888977610819275277066315919252956329700351438920168030894510594636853393351445505028958288457450382496263075758711024364177201541667283142713557935789912468557668655689513218354396226985590773537994952525043858881930549911064696762175605208758290368188977878731426697184187596222680559817942272423009177024583538816664627356261915079535359235085806404063103054060435844166030469332547076588527852650743907065704393723605346425042952044005949731962755798509251252523568281460238950379207882241201838184200020043696040743541601690255827475694819670898300570838980283717165383331966740957136014652982267703063749640759744796823718480820307387023247947439534586543973328762601428251896061325453716181311836782952706654843440757481334110370851489891411602665642632703054587506588222488059396176898072104977502252972010442205315708086944275271982440028093410763075681329627450123401957713793641984378024775394178858772598067249434250354666757352816813090510335536072632724805008523911881039599864625587452704523637033675778491423225742422818060370061692702418619133895212716431150413650925990864125042655160557941101319055343673893561017368471909978500601045627059129827581446173121339556354342148287273770239984152548398402115935501081295806149564929071421398403854038000184647305613725637021153414577110226072)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [144902971360160048476546456148692101716,626981030575359259108528455647985823277528114159902270026108824168,5345976056401874558235460361172499706674163507529442585194,16949753396024656018686685378506374349985868395,43794235854044156068789107001394806179593876655823771411606127,43794235854044156068789107001394806179593876619794974392642162,3070196483124697587720091855475,2357250630834178825629524257396,2089865250360172065007364172405,766327431683899323521488575597502457001609416651238037,63077664213234923749026606465085728209771934765017767326182045,17120176130950677004464697103575710,43794235979770201044643456504678409876870121266178704257510058,626981030575233546217424323448952337505478102901388172652694137523,9367265330740135196739126632087077024116328170651204381364,679637176409512139566383337290787553664925650601482560105498995392,939930442172613295756908178063912073325115381000366786,939930442172613295756908178063912073325080195017337540,227303144307734666426673862,62475062446624648836213897516166875802421227731467778720197327,3882267015451154522604995111632,255110504194356928643558107,2198811229291097040759408257756,5345976056401874656240770286297600833991497690990578166498,957889374292135430815795057288330201846550642595654376,5345976069555434004598993966844970687753585805822299925225,24076203279076732313070212241173321328956999713260139424785261947117300459,79661250954894341828165319389913509864887322340079,5689276032662001936678429152869021403166482245323777305333,120899813877867913964776182,170158303695995914638586791572744825592,652584967822494448256330435093873724414976995732941563,5136228602472313210613140057693817549980939152034962963682785217145614,76736637589436341091133288903257458301717663796062081063512848,170161467959945384217607486041595243282,7601944221818505615629477990708736774143179249479629499155,51427755774084393911191711058826213468921947205688332607482648,17083557867215839757535899688286395100260395801,2089872509523674669282069801755,358762380116329729073683562128074511685016991124762722114451991330,43794235854044156381064894602200963251961759388779706753936166,766327431684204245102436765293553473461557840724290344,79661250954894342071673102265242401321036574288682,9342745402086280975005393079553611480837497448144030329655,43794235854044156336463397556889931649531664382057397634394943,79661251183564759203712399753221951121523913714544,25151356629110853625134670737828728,280467980866603562602778577413602845366820118040581063241022276253532117789561,5675427535815326006503922642311449792468937195374300152914285664594812,79661250954894341828165335106244402832239030627218,43794235854044156381064890614111248476977707452737858936171426,5345976056401874520115858843159375135800845884255365950389,43794235854044156381064887955006091020214656822920455325150192,2327238283355363663935949771631099374671596672788965331617979350374911940145802226,43794235854044156381064887955168479076658321554949004344617983]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 228006036024029856263708301699041609764480187635952642983966357293197619720698466628840855502521291388172302199305255058180256019290178212213906197269132962063988380812725263073474070257029418818622858667315564660776736979431855045400911782871731390683872883910509236559596814413968683084196377414206861652510005840217332017647990357573009977200739997962314354368576299282310998346545484870315846892537320291079005921010180105156738300120947918523916880528604104130957977657593109267490853847281356010222551975221784537501385455860363531701427257532690649888522838191628862816618496877986964986837434489288122157188577830232580951183713266388592349625135610512121196870008262803619907098349966910224926408430699954284901988070985264786457615833303812267945300877050696882538307262616514870187511142082375892742705231198901687623271981405986449841445844902689613002125536923658248345959334866812202986562475870543752214904349972181655538524238312773593652015440792409587578665364904320810815642257911529964253727508960829893355034285556408556417655661240038237608956568045084002411182271093625820328389852463671932342588340379278367295953798827204848570863072525081539109408490663160110490297888473634136119084581673442072816656790967732734838586307316508056738059769563282167207775581457944659241982292899220228991195177575722185053710788505999006198398893532660270371629583477652699201295345444993895742241960959394729084785180797741524489522543985020348970381956913097018660901902631362110636735224462587193023334354864060998682818019641812020163295369418443803569886737876435483758848019066538559465058835557987284395398795833016752347307592019342213276519805290865144268557509505232128513030404516806323705699463619133897140146277968554202736890846273745876673960707199128388551638098937288040511955202998260898474271610266029083734610839609987239839132688847437618869488192496512007083835135878572719317444917880516024772768141239575714011481485132800681176443560529286692045633441871153224963801367317006382709907385706626143507700803111377245399783119621328940073896027868752890135223025829846662259284388081149902453718684549613863427422146769436557428000922262891911149191238284866768292920900916957808021716122319888217236546193451150269877019504233753857762426210064722246277622121265492683281862339148070561755125525147991171451083961774116062158655691181530563834038823855499048663338241604905827550226748512032667419221701593395565465710746346307661035515979005116080828121971800147472431505204963867751741575751936972991003591525658364774187191387167178200052775300848247499186218352613562754397020249702489380759521482976685553650733268106721236235300136724472091296803500408400633240928765956899469452103715470421145488074637809110370541086220607470475160183305258346890003076089466506101839583949357719227261030849061321331106201056035088025989168533919911311121310689553357067471382689588493259339034877714135328995460228101297499764321790629463719716837280703927592265452)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [401549718535633848713230652720053711060557485509905874405318126679,268409573888082134455544920,16949753396024656018692730007676520483060116620,9724273798204875711445963758086457362651999502,46606549259567119865275136138660575804395540470800242732625193,2938981420323404786754420236704764302239877484760310906839671197592893,652584967822494452244988087073711654846911147368443278,9724273798204875711445961839066625141357079998,4169637153667247622693760626114,79661250954894342396191655923669128126185780211182,5345976056401874552790942084719967575879188027501574024697,388130475542461163633314560968374168833774782602664694835575788056976122801663]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 11333792288624577004332603350625442190519836112402479006051261137311387262629351515718787608642689365491633157041653449929705129466448496957534311341976380080597177690764451555609266884415744968695325186451677734820127061210861149433926536104706592691291312479454445477572404318553533683559912050056474343134437031870423760500612514495082297618242967467741786367106790139749148019061368740700092526209603266816646206222544337402244348510774725031089516967026413008186981495949434298145028314723027214048201528189669724754990119505814134426723506017695634788547019464284349581145247265540979011185909450263374983909757907766272899433964918839683742634009367773890154995350338875586609453712542033373436325308917175524472784210043450193280604413550676462620536577801232376918895972960649901870717437348786365154616485377658269954726548197767706240807772673868757025635789984638397493117015562690968095191682487918297506889852568631493295754498598306459329081512354563100642407417591751523014811529006713641886419661527258549108101670153352488810012951681117347175066735808378159338487488074925317255093769530069013169126964445301370443078407080113303717869807819156911788150027857839881009837223560671327929444549980790748595739417678754108831524705422152390598631856836050256864121244778476053535505720952960294122019517292060909555678717665354517434835511757229491683356701823894388999578719554314191244643502363047075253733922554093325930996906719912163285396416726355211289764902847555082802165943011344581647650229733368365980852648005739721061359288423765104563253524429587808050961541338938096955355295976981868146138002559334028019146843829100612983588930244104013465373191954831245283495616372412432581295117028850220068607384454172320020594164158489688256503288812543568126615966907595350742949225046657882220472407130878332667188814131591326952541907424618267725205725359259262294589845798392896451147287330488402037630321249919231324424295486862921223212998182843066008093767153215552913684901981740815539163789242876089538385814939988038386333292749710914568348948575642554663390425682289753366651254729226843727075786934072090931621238131647776321069702766938122084399927387353014502297349002885211599490669269339100135858541805289906652562557255480003103410123465290227535320867139944976346449285744075823051794091596828043211927717855083043566469274827328201631369728696383915378859321467991865492771139997251554221232612355863952983085982460241406252239600857046687223864657760161374370780624710443979146911952539950556207483868775492488100704032184899708460160403353634415712230017200712411957000864178870264076658021388595837839176166761894049835337531351063779591459397076261662088030616113173442828089379940790949747918456207906973617732644501865955337457595031777988858296223802083087208561949605155638910706905138046)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [138854074715022569211506561604889454997697469541931,652584969695762507396811978778394223605599873159589803,9724273798204875770881593934211711216653365198,1187045141382431117119868388557937638830075,18421809452861943497002119754176201720062734335]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 956559027272551608281603224106521665147438077734053590838991963885954184749251735613508244084297059191507175550299722635311242176508644234556309418449018445374071191737301804276518641545449279763892973764142876769824415755361761015961350358709374639336751421762616224969449352426847668121460529209819892859289887268230448852030703445581518765486987557395463055115852274542142582194410903276250944875311590687190518609821829232615819490553996567844393613949573619976042109211071247316921679217406598147337814342839945577598074108669840220008335316315850602864585557637309506699244657410367197850365657508579090535170130990811487449887359327934059188931898772912905515744416501126297695779148292550599593963592418349215921970906946062669990847002200919801814640224422401506729782630936069250987232186058641906597415526951350505276412621690809860238762105709399295982212363085984230857589824039356620050549280992983722333304655414099617823707273408769718573163690324027731230998382261707614478943779792953385503945008718349052157487459960907141307880057738485733801954648108222309398455213025563095523575039872109590900918073643049628868758111841488284662008201861639289964748222531809964426643720415325840997679764805258443613635797595434559564750756638374034874584057291215490753582795926436645382615595127237127001761201013392990711962987118926671136269725336304850979586280070582081580603303980071464540889355487555060620220069400083730613015736788106740914871371748980507582799649363735257953723274669486684294211939727080414941816499032776799826281185622032719468615135166040753844435610510481068090644567069874713541557589570744834815228847838802977295923454271694008462427467406633805440814058534535427197709237738990928632517015607589850033252855647030209720764409379957173579613205999314577962866835282566571786299781907655192048387784563548886485648103689206048986175681244708171391711892277418334306994153171535394123910754262735582981519107894766451578277710615384325124461692749064400167948515056475537133562040129752757063407731352660643604383898093889474518583127798620727271108969643227730105628733926426640479106256391300121068845774512301642791197046441214116953305784538656716809063054917293539455220630677000817942188239408424137541829428530218536887534241019403018324048067362857555421814457883288244408755344763160374350344931684602543261591734948939857971724123242437754332922300404959106940413020629525196443608773045024537136157017243925374154894995904738438078145446728888510475685701687223770612674425366508490544282854579788667245290269008443936238692778336370580291419022380933590773375043317638304602887026370891468489384453796644377598948969636836287248759904469722629218821465105815703313249569096854754786707191719698276967047204849534938273582601827626496191759197)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [652584967822494449586532095503879909039294827784499208,5345976056401874558235460766860331251653597060454637563951,5713795961317461817524932242847080691247681187817454497892,652584967822494452909602084966169591190726087428468844,41965907260742400321987994092168547726410603244590147813871610880785838300,79661250954894342396191668016617465788923844161796,358762380116329729073683616577906571933501126377224336758459527444,2938981417912973140572347027082307379616201748537712556666782149964059,5149731614277306574627336215535997366182813847107118005141547026149684,3127712575769590545910447433710855063658939073676914734467097228669261,5345976056401874558235460766820691779707680075064548454734,769320587037153012698050851780573566225246131797815669,652584967822494452244988087073711654846917744975081857,9724273798204875770881593934211724417772220819,652584969428153565014444501084804407061599207837069723,652584967822494452244988146499672343290973802384519638,343791780180564032390919015219549245698429525913683469111250696130698410914267,23071846431135890399688218770031350472919425057645721723672265577133763600144602690034,76338287118888204822379675469505071645195034736617512030368255]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2044894363492342263847416026662708937333645394960532386028542859752419864634772597152581524060856922166630674476254483499000942691634710325315978721382450046914299167110148455827282118137502477524931942334899098661852904636012419644775958326252652016441924797371179631345198862780394900839140807746184760477944858224889186050936715299408955929055829454744870551448713614286786897269493101537550204904092688236073551452481228316867025326876242831870489005717485323618614556586346348497806918397555033634691893007446179946389689756464186708179377022855616815687342958682148856764952474539673274384806308826555386182350372164859683617064683346609231188934007266428664340749690252596206918518079978740154018965376225944757989352371925420693945948559509696802552075754572288457772736434386155928966801806736620408877794595497203608205232793506275767208281766429297036126358993717297160426533154738391872604880382600487917279994268503032281135623882940853023511832116833138721328208869410785062225685608806584095424661457745293857141728613753966459631080478153103566091765815483266832352070615588297834789030061400403811102565581651691680190758662845934483630879213917913978389191224208942422035017555436961345876925214385951320682218633972445693076328198352951242928421272640965783283717580661955114581315223666121463084145280683578754065083171804560976027889984586224514866819659924420168553070581402721443620996927124969976080231004500101330336822612363829867774000854739405255870786913045052476742507255812119992294259530893434584542537889170537870152929115482168142095191846963932619376458396749823081484039612569916379250771422550777664647961375426484326258428610404976445373717554251984864767726767683041102526086657888974563974595365575304107226542454795876835013927571188991154545857570773000064005433225002460455146176639272706793336330951432910802654764954742536490963991415777847180227046229066930989882196270338787500031039276719737729322183751478398652106299403335410534995738728122352035494991955341913303073081771878417294399488712556753610805396216110745048669832167386991251805361788701046153930473270555318711910991674825330348066384332143486562573226022571097853639217753293167815983296581394278761331021968147986658858234521514947347606456423316658454035890215466987200418910325163653018850042990996743462951546511037172263393876869127821526331039754801021940556300630044887170897838100117548777106933617350962899567823862020963870311481447106655189844158747533854369268645492297078264208691096108644010595004477812475609228966564405698818102887730555588880218227735522946826662351594693656223584595951746995894223425593100163478591361554913661509330858860336473578386033060077789957737614952875805578089794301941095139231459122453675833514298786447176731329523414553166119288031067142841348430297133849357450646525309)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [17120176130950529862857671654732490,6277754320356108917400803380812048259458663656516842615591,144902971360160048476546434150138049375,144902971726591513015551549040640324448,9724273798204875711445961839192723731631764352,79661250954894342396191661971397693539278354576267,5345976071747686460595348344200040932040337950628341805988,1143465006193864159758194168949897390159085117440455619,197231704758529567857059072589105949615583261563865896136508537360573312988159]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 2073345022465747463361652215185770017541180205399445951814237744019305245569570899523406568721628741086702557161723709602378731096917552629715555287614987525118681283257541049727691607241171076724324246958803748041727870228097805294006750065582703850253680836683411364250169354599566383038228601686897359660855961361940928928591131300899654282846787782988391481154931637477974191788508870671519528777012466669733149775806617112455046682422270503268762881326155037855783524593686760284179581954106951255608028947094656979989321345176288023835137548973984350082976141589054802875567913171207838416519662262940041974565670323440382369335895859871192012644059058207889453332549797094307316107706367127437445859464365892351897037311249590578308895250802779108512299973475452840963369812502418656634725554117300887071735088296976169300526900020975690231627152701770812329807142388586373375568440754372256566854640973525244664254067031098402023040853284312010470600117487977571112177711597266652638284203768164359548325511096185187902723445527773762271728881372722537175034044298332602461532061428809423577897628573358990722723166545533443009925246939596181291186478247173935712157270065987915587157247666611718651918080717425835254577702811081435137206946795436644843620753773027603076046278662693142154287702462123321346832571658553580630361923924127925354592735055667396558939671891948312515453780023609676210208947626412636428717075678773162301766550832550593961140910781078317834037624103751042575407091180888047852078786555723469157402323387711627030741898758508599687275798037772253974841019198361322050332473500210359496160512818381112552449532723486605664494720901336913781603328827701997163311504141475749370064500310997339825150185786561210730726579174831585826064678460199312966865799155951760482124462265030870365086665684657688023275747945215939363261785281004892106071865362577446889768488020745676323661139242510123633480276357007102093088990049802477249430020471246494536823925276183027623105673819699261010379469165193108462423273740561303801034313179902918417428506292084662348566187517835842980297749290659849644980722111505319833962653604480329473082486853361003238774301125947074746600111076810806124332031918607836973383767031741201638535941564393211449761978869821689837456972980317123225793135197306781736715834711449508711965232815146179626679493682678165228755301968261900515597912039418676151030323119576648354742229986101540281243640128795883680163184862735476684497819764362419360629610473086765995415589727398238604473093188036876293440878359644127082661846956213052833104818044774885197122961073478240318452869021444502091916109103648864202589450055123168045121500056813002798054865220322080045304921967147359312114221512344116543161854788369802929173786176461385758736436049279194760591895870162889)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1187045141382431117120459062767430656783505,144902971360160048476546434149601178922,7552790610354922788438190480231817534434430088655512991164,144902971360160049509780321247796590040,170823485809357802955306754418160891354,144902971360160048476546434157654242781,144902971360160048476708609924533253598,28272492017879293492252288845143733827103153902032345949707250797443479039]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1461938730926056664027649257387452203195934553313182683037047847580804765647150328285243012634725816005794880459517674928746712989422151303083285993144026492327693451067586584387019965453223441367360433963757214691507135581464782090649070836846568748250297599077512773123017107288916574320977730149544887529599105659681220574897906310942240713847360856401348759486228216117735928794732290880742741699931679314767815117547505751054069284730107732417777686869889564320065014855590620220575358745624400060839220422810217115176933690141007462241045618961427069145068974838063250721693881679543565702696819896784691551834364377455721221579446452052198165563924163133216357977880187410183089248165580951789884119618031435123423211556559598873625271678762902341273491897321091026148993477738382899852938011443329531019323825369525341952665225918886777264703733934516881239803781330171150864640623825434067752283034963092076683419652498643917280945589461855181689814671203468551356152872008412247447384196957968125517071773678953253895445941737230212049262089838824513503915034091149213042848558608419177079600602441877976309795298435119259145194393107408487662233941111908358362752684955470832107021945072045206951982814260174076809286702404136536243650710792161964122103982930626832519285467509601199893539725302080566523971676436358354629967419836687712052430583609639262749680326642646753244671621617683495829921400015370469817731286552087020769136341705445627268143326892641439032849740227315473723096240250037791422753765486090610391470332522693400187524428964750092438065428383245042878613839131536833766857722770024403354584576685610034661281846309634084332443712092448386999862418786613040159057782472438995227891037561764820509139683971432100687032082423301220735720143223489151731082463773571752763230072505249096577599673736815757493290268516876508933257480094837202619944289761072339923548327564792931064920897923435242454064316373270039717980374017557215066946148837703217776403697927667187728185690426284799206549332593415471785623879984889361141688400528424365837496796644558571993563272184421903265923196947858928700968342108484653249971738328409074346009970524608705602892617487614715774908609738160250256326754205792283799130594897019564578244968509784666149370692569720953411797504183066640325627863710802251096567529279545909023526995843960326501104787637314617029326938887264311727445285906383388725072982335469489810170620275563349482578078729695619176766403834347553646439612930843191946043015094152938190640130549977341009933484497376732801435997891927259214088859378349628702997889892087569920625135865559427178129626084703590154745100404920925990836041206460013662748483537526297589825401397394334214880088645408333515796877600406905181253336127602734770504296496004032156519936)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [17688350996113287167547172136613484]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 109 s51 30208 (Replay.Compact.unpack 109 30208 27550067506173859058284451137356067724741711043585381224035319884471745494929100862026445274207559247425207704000190764596357439313643159594339809408629234271787632223178743001264102599385396326805445869575675390822869945379653074131441505717241278584244492161318843246583317017322569492412834451301115602551201741162470249864915759428525763232872883282559400939252903556113032038256842055734344492676128020779069840654991755139939269188420981737759892838110545011847169182171615116750052879663336560742873859563391760360967768267067956629354429411684990331637018743919645216661838766915502800134266259887989)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 424540175788871158876517266985890717755436027376548428171284840448 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30316
  rw [show get s52 30316 = 424540175788871158876517266985890717755436027376548428171284840448 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have bit3 : assign z 73 = true := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 54 = false := by
    have eq : assign z 54 = true ↔ Seen z 53 0 := cell (x:=53) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (424540175788871158876517266985890717755436027376548428171284840448 : Nat).testBit i → i=29 ∨ i=87 ∨ i=108 ∨ i=120 ∨ i=147 ∨ i=148 ∨ i=211 ∨ i=218 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (424540175788871158876517266985890717755436027376548428171284840448 : Nat) < 2^k := lt_of_lt_of_le (show (424540175788871158876517266985890717755436027376548428171284840448 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (424540175788871158876517266985890717755436027376548428171284840448 : Nat).testBit i.val → i.val=29 ∨ i.val=87 ∨ i.val=108 ∨ i.val=120 ∨ i.val=147 ∨ i.val=148 ∨ i.val=211 ∨ i.val=218 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
