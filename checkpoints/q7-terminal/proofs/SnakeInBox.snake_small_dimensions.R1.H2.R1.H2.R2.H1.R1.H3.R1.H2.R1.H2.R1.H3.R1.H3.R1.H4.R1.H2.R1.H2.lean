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
def a0 : List Nat := [43759800321,41075380227,45370347524,53960282117,45370609670,53960544263,53961068552,107756703354890,178125447532555,107760998453260,178129742630925,178134037598222,354081671974927,389266044063760,354081671909393,389266043998226,459634788175891,389270339096596,459639083274261,50583172648982,59379265671191,59379802542104,340889143185433,464034445496346,464035519238171,72574479011868,195719781322781,125353184759838,195721928937503,195728371388448,354083819720737,406860377853986,406862525403171,477237712031780,85771840229413,94567933251622,94568470122535,367281180872744,376077273894953,499222576205866,376077810765867,499223113076780,499224186818605,90170423676974,230908448968751,230908448903216,125357480251441,230910596517938,230912744001587,389272487301172,406864673345589,512417789612086,389272487235639,406864673280056,512417789546553,406866820894778,512419937161275,512422084644924,160547758837821,178140481818686,178140481753151,195734815412288,230919187501121,230921334984770,442057099481155,459649822462020,477242008506437,512426380595270,459649822396487,477242008440904,512426380529737,512428528144458,512430675628107,63089053772,63089119309,204530908565583,178141553659984,204529832726609,486040249208914,459650894303315,486039175204948,521223547293781,521227842523222,486039173369943,244113327231064,178142090596441,244117085327450,490438295785563,525622667874396,459651431239773,490437758652510,525622130741343,455251237245024,525626425970785,490437756817506,525622128906339,244120305373284,525630184984677,521231599505510,525629646016615,516831405510760,31947657321,33021399146,31410196587,31408623724,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26576785524,22281818229,3664450022650534889795930886262,66311590007,67385331832,65774129273,65773604986,65772556411,66310475900,67384742013,67384217726,60941766783,56645750912,274910391472257,266113224183938,266113223659651,266113222611076,274909317206149,274909316681862,274909315633287,257312834621576,257308539654281,556418657849482,556418657325195,556418656276620,538822176313485,538822175264910,538817880297615,279308438048912,266113761120401,266113760596114,266113759547539,279307900653716,279307900129429,279307899080854,261711419117719,261711418069144,261707123101849,560817241297050,560817239724187,543220758712477,279309511921822,274910928015519,274910927491232,274910926442657,279308974526626,279308974002339,279308972953764,270508584964261,270504289996966,560818852565159,556420268658856,556420267085993,560818315169962,560818313597099,552017925607596,398071264022701,3723878398533908750322635641007,468448598134960,249915391432600316959178955381265928374,402469310533815,3224900622098403515,221255711304648091763445949,4089534573802983618,411265403556035,3723878398533872721526152499397,2287973139692965937119448633543,2416686262338794028546111672520,2535607095586705459667439325385,3050512761932211677828496658637,208704455230429975258958239301586817234,1393966072005861603024280109615997102526681,35568925878272918294749,34388334222364423721185,3070233960267881539989504987365,124232813446966944188149453422171183266167672803569,567357127332085,38960820608334628917495,3603249178610241785,39551188485081317937403,3098819629918097661,3675280382221521151,3675315566593609985,3675315569814835459,39846372423455736303877,3711313577287061767,3711348761659150601,333675923362456689726525706,336089347386791491111817483,353014013965727887468335372,353021097515452191936155917,353021097659567380012011790,26566410312165589324047,33649960036470057144592,33650104151658133000465,355432160788891122726408466,355439244338615427194229011,355439244482730615270084884,26861594246142497984789,33945143970446965805334,360275537912893099765469463,360275538129070279925764376,27451890065298370400537,34535439789602838221082,34535655962384952004891,120960507810076,129756600832285,116561923903774,116561923379487,129757137703200,120959970414881,120959969890594,129756063437091,129756062912804,47815474015675051315494,3819501138447864106,4107749107859362092,3855534333513404718,4143782301851160880,48701314078768254816563,4215848693592887605,191337842970934,472847183614263,468448598135096,472846644646201,226526510551354,222127925072187,226525971583292,427975384820241810414702909,508035851194686,516831944216895,516832481087808,508035312226625,4305826106662457667,35273327472379380404549,3070233959382329738058779529543,113023684936,101212262729,3644649027093734715112788857164,295012141214655439283818829,128159419940173982030434640,3477198968454582609,2416735828444972180940004954450,128152926073697919178445142,104429883735,309513495017344022600520025,102821106022,691532202960220174630412454347890863542635,115169988972,3060328026086924428792954491246,110876397935,25151356629110853607109273890820464,2846466294286094705,113021522290,83493359987,2476109802223759500190706930036,102822351221,19311171596153290128352630305919352,110339461497,102823268730,3793203041324257920268678074747,35569376273417611514237,38222950845386246852990,87048562582899218348249471,3070233959825051595829419381120,4341894499788001665,115170054530,27747505066844585657975383476113795,58441194949686898069892,25151356648453666738968737533628805,20771554662043051476821303970763146,83493556620,110874169742,84567298447,111947911568,84566577553,29045579300823467150449069700649362,309521907705524744099860897,82361852543539118446030449005393503395583065096555356515897785,309521907705489559727772090,170161711170590016205490883751681823168,27585315141253940271372244104417730,102822547908,691534862065476683527471031932993542492614,4169524721794883800937960509896,642530209001119204771914347996292357755337,110339330506,102823137739,3793203040733890052310565654988,696978715322273219143025261026268733772240,84415795587345972134682132478004564435,3733769827966429944173468783062,85080409585238431989793608843868180953,4449804951267807710,3477185780220891615,111950074336,295012731618618159744029153,30506011840789780536677430304969186,2535573241236033231813224665571,111413072356,102286266853,2416686262338793955978072691174,11062351207135056663171888255168006804626772462,696982703330828670541331043375582245818866,101210362355,48848779914178937917942,295005647204097173703234039,79196951032,1010230405321830141081739137532,25475914766626949163754741696467453,18986563944664614440790683787301375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4911707975888784112895330839587926137446990663907801677048981937339136405380537634260488183510998473244295165246474980058260267572975649984491422740127645075171273973603273894080606414993276095314638960132273225974988521516730442590416374698219948281997330956792729239484855310622140038776017533431214632248031114332754619560240178124230141251550573281822909102075377020261217387921817367725015074937799283217405968996675561361022576852854041289938680303057645826159288324428421453284465416801853579937827880945115710734095127576324748447716735381504823342906216218014958874868183860000483582901947911312426378681729366794337233280925318529498808281686045153762987492021495378040955463537012097212719566524908264601903433439113248408398996059321968137853369476397273339565234433401662304612318880712073671166168827132802884453419988031991241229491426400685768614173027515279186833730314959052724591489701758384383053591142724604850729099859650571668023419939952670400220096157685741060852378901000511945408920254489846989611303930995998890014700776311106803898578662788459256890799643724369447688394343683160769522834690175160745183558752852699942556982453527835956829335625378550988398017130903258610849319855577767998275046486214088046388587777908809263476914639805415575630429345426961562133367579650666150020388010357705210591384661861225273453586693973899432272355628392233867750712867088046999234451802213211135943336503528163752791561234011832489689456049232045045720323881296565352659638081550825778642538252603579547840338269374028212276523277268021836987683555009969810601489110415235534189196989955075774370902106058178508194882753241015943744200741245968080345486652773392124840044688922001788066926536046690608820384718931666440600186515690324141282988560656547991092501560447532806405789705464377337368163691857923012822207296652976482830970432390418405608101949547586179580630260065226219275864819967030553426893765171085899954444746836365584163638463451430275564101442330662713315479735963826773678805108815383502075742653654130104168496049985564063679552617295884432886593532981343691632902561831827894773663950807528407624920921055639542121774432235508109147350198026618075733874815686159498675521989397255260473911214889714593548818832959651627415793169209065454938084981209007686119309222598723584256939628802281037438966777461107427277807392513441690319886922293796244952021649434464297224602520378810426733503585018917779172505070846865351096889101573635747925362860043447878985574009505630159334983052496110516547171826362194877601207113939111886893092059631771216879283752599624472931098360430563871503607018187205599017780980960304863210458983795628950068117115538010074710749013563003189037415562648085348316732821064619963088383086414084561633466415800435389922536306724354618730239543272565343054660142677043560665351323992154326585540841945523907765887137414229027729516045999246475757215942782356209828723748762353189803265835500315925352801573026014774186259021327121263595026222173031519709348757898248106579401692606757943755439070614989441199076366191038994025251421875139743563888041965374444737290532405227918183300697301750707065463619721266749814685989606386610217808419675144047936635638748200410733929605700431451055846761040863801471217000989874723714026348652870410533446065405680997932959494127511802311261033145620981579509975671945723591687427613606828451187451157285355794528605383298455836932019074243918101438248307830351272261890789782323509420153803974642740690466079587776094930820309836720578091237335099741478641239842750936410299951624212534294823093378590865887324484981124038539134207819693227383116444622670967767522312975097664090771789360433082695870636468782975331874742840933833018301500978583305938108786541821678671458950386608412442923789379221707723093419880419511106566619306617707084197662970835574763335134364096786224538645009351821537544400806667439004234603191607343276483546316765292591116735247543892571643333188261648316319079505029535818589059762143895211148082755716704632834)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [168166328030740151380266563952244789760,3477185746129523201,3477185747471667715,3070233965875637697401241178628,85080734143412216745562568103231754761,206039913584936920983415799535447380490,3367337155829698741366789116427,24989077542822864908519858592715276,110873252365,34535439789602837729806,162184314905398927747515689561710268943,114096837136,3080137487223749159026731192850,10750260563047781441628968149718595423750820377,691532202473600847616202951691865775641115,110874038812,113021456925,82955899422,2535592580064145896618587558432,34535439789602838319649,25475914766626949073676149126500899,3387146614605051960202877407780,33426678830970209103177907801330216,110875087401,101211410986,85080896392781895029846871741784101425,696978715322273234860389243648972665885234,696982703249669319146011483929693956575795,3477198972749943349,30830530399284500837703066202313270,2535592586410600569467410289208,170160738040834823332775934248253657659,3477185776999666236,295005647204097169408266813,302259497341747723753034302,302259497341747719458067007,4233768524702356032,112486945345,3733781919438451563085982208579,763341947608462726099483125695995956513456519824970339,291385511383800743386157668,3837508939079094885,3525928891323427243410679108199,2525699940082239386080356143720,3109856503267827205040684044908,84567364206,2416686261895423577639788089967,30830530399284500837729454481379952,696982703330828670541331331641151360602740,25475914766627096899847914417197685,23204007592449161826801109162463862,23204037341696174111842369117295223,3070237594866759871129879515768,3545602941995052142389607207545,25475914766626949163754738206708346,25475914766626949163754738743677563,60064508428173338612349,38223563444901229499006,3387146614605051960193750602367,272501313364277985388503495721095991938,36601673306234560221828,1709746774412153686617185782105441393611401,3119751561396466806824578519690,3477194561013027468,3477194560209851022,5709682305685905000865890118023479454730719889,18554916987880809282425836801972385876824101526,3733781919733707576651456385687,696982703330828670541331331641142769619609,18555559510109817453162122857941545811464327846,89888015743992727047366197773692391187617533563600,2436553755751270367225032512210,163513867845643280026654401710754992896,6204173575730360704418891215299089755096362045723265373080,19960178992909348432845719447638939,112547045433650365432194858340011540241995461989283,226092004878982929274606501,696982703330828670541331277584759812527016,7552895364217268801269878662483996713367533301137853551535,4035504567581643696,4035491371831497650,6204173575730360704418891215299089755096434103317303301118,307102580236693201346827263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 32206899879689375001354921251963463254365005397006729168058599056729932977893522918540474344708540588740219375150784204658793116124391522454748151846193211174243349996781520257372159432761797788692851059991781239405168475291776629588133446905243835723518726223689330355428752411024595721329076724037192095812132130641875703458035591186109477357910156135733740981375932519075532665807636276016770336209029805034073110609624691006262110713982456286603419346182109663621992859830182039079652856436131111671880759773655574633848621572806617960415821972566458364100755258115083420865248808217162789146223802970053008635455604504665445375191046897549879617563549482512019791200119420900593652143259689531424945139114458823451497072501766314218651174438466058668688647044163229560044359754569054651309656505565298667938783809603476666562405244343697769542889850433581123250711615214181986329243619366422255796195896811552425628960688851149086580401217440556709276013958593213010661539089135768801286523927308563193807785694250106663177472767358099022036210384785298827029937099061531760614620367365930629789953656302591891646167505016390337761635351123053487633343544345305517151129047511225893235198632728240236071846082046071716492839071054159616118463296569329677506418362090510215443434904194955201011683718125039272795509730791464159856032098972883771076803519894799337057124952187662222980723753472290831667026454057498738835748945385889963847966915543695706898743431716683912260657854123490059439032716719604920707504104093414777966015691307657464821321129837837213219704731513970490623174716394179545630070844202875095420838774531248612625530257172536112944960716389897923580459973154939985919575140983012600306792062968223511600096044687815765255696573979643230285069137756104446006660193260197903368499712215751710077049189869949035648558021766080093975543202561951526024517563108558286806512142609440603331557612969024002805203614374765956167947243178263515097408339041265160857789705312929598694526017639288346682810691581433783639517284939181592297320481566845969993573798500339811480050289786616424721913649774542456744588106315495456996285467990283104233320743531417210881631373760456015263903934422624364170282752548223665248887571964044048515129761265870125052000165365524106919144818792916511728265268963800680981669131456756822961641670890348450136335154551144195804636599554958485226120955650897459177452926792904040614825640957814677589881459884386981779624657688913217008006111665131083453448443683147975335013038825975941670048273056495751399751040036413429695449407797667425009334753414592718750813592079999785858576974188590184280724031167811022709559655289306614130429623016778934987932841163257061505696043254658205645942621326702461598776385957855189307728676518450048221888545277872372449170744438959959087686067953413618002656862844856122576120191919676569910228979904422259599613547321804384048596166819245923422444627861819944729052578661661129799968232996)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [168831915732862107413519435670656062465,268409573888073368427500547,1383071053683586575675502640647921906947080,11330118071775941227933719255681405331889820683,30506011840789780536587258002904164,454574852247070194982982760,75533787777810098178786153012954214559017003802961232947745907,268409573888082166668006561,233346445456545837335942316,253892933046530587658666920029402666357,757347965624383284553263923334618839940085102532269522,3819318589717714387,939964052963605136430976316860694142766222832213169625,30992789678531565876414271964288475,25075394087155711499067615847039996011154045435023294744351378736310534124050885023231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1979095614434069320006984619365035400834052236617476009292032314529987212126185891272413839601764340238515163242718147814826176827014806213607063701428294823270263603158380511229335430758190061699844349201576939598471655255501733098276424020259709537414906272479769361335657147706932039034671865958963927331453822414713197644838419736862177078379151551281934916906484128912958517559767330864531177117475140347792979613924869036696371972023935258574828310786101582190399566750197173941020240422204576445717192500637227292497853382133346951357445225249451816170548065416261401576521744259150232276275758976386482814479968658947618128419742088421201545259103242681043554597698750103175736707272588408273285075352886183974012705255643813601475623053411317881775430103522948823865985265906869319341805588345172624090644186536635297295507568183442830537988029300314707065375925419017533647768363192733650115253348151249998081390134577427712548761767258909542279099382330358047081082203898272862489871740723610582392755050761636692251146390286921854264502446240055577325391069138687112665157786084410135443043319169800639370983165148498254814390115323089625722109186026724883120351747103168405648689327380879448747426099688488634942808628800122386744053193369673325841295715908197720234128684099434013924795443434622984179375016147778014355399534975609832879773513893417816448174693473293056305062469830639962817469258871261900303280880604603420122047596358837654019586450491673563350091604707046885155776408498533677582959481516961097758250556622664928895431850786648816049893742487616821187427103833251730890329403158367798830561584451397554858503044996001830259876349498231701300136800377997044602341846232004597227910387695075531743768703963754789433347644043754977219844627038713806369089891119906784200295353020016290102909628809227832680446309031303747483946031078923977244231966719124869145616536126049575626967062737614945274577461451982574571292765869743335215909907272956525152312200424888331679901943395376713729317393944793221332605329721203243467418084352592677669759805858013605656428664252838815093303648213974325215847168422180492893758309898336045182537478311668588810285583967919144834404566885470318413688656672559581901355684524037338547281993851676746784188878643737260283272794802368139084080426822775506743727095990434281226551315849751446142093178992415060231373646824436486018004708720424036324595834305121353762458050464107402199801127814940840964855056750972307232719550623201140739101179931898307218877784001670039680371494677058503841954196335468007273270620182051892912810995814095279910209971212269850605006909831269297573976231916835305818153333836081657254336430975488560781338874755276219961862299295815217853977690963876723253285002280249767667791927935070320573059724700828444453167877767234718613)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [167502200899823163720376013073421571601,11240915090981818735418357318105210205590656577,30830530399284500837753639710660174,3316453596209533536524805058237457405781544189378447693445232515061334,89892654331669106768306998249588640821242416764508,13478695875601789686023634099505070467417911830479682748784872022587601505524864947815,760351352782753878340561071966731363163117743478773509,79661251199922903533849371673091003481590984513404,114741705684033830130734413679283952974391093237629,7700185565362701071477117840137249236778696047355537823620,5345976071749336868199832838837498475936528078802518972348,46405682004050093543142355249189907646304547973565741731321800,46405682004050093543185930002970380957536244713819954285025230,25962752021863695240977316370618319,3801361374403794897,17039816676437517644201890550110716361097058263,380155346977178366305422174201363723468243465966409405865147668476,139587233524107020680792820417911189449269786646527]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2846348343578841447806552651865788155685906067962863705314106259627499173741369290392586624431908703770702015237049304716226732998432659975584600847322986329985290965945418022193710576020109041523219192450793088829666655634845156821715781195246244491010809689559068246822839753361215268641839136639071646327980812943546884490986335031497321323883114356664209071018625306184063990143980331499460349464727338323698408591974630715879565650502866730119012302274862513821933989833049284578554103072109584297079262453268375628177500615494553225886355425215818950901035638057259792926548949118353306636945772747977951400525074926845774992143778672262306798681402111538899706235266933688516893615008863204075536583456840409548477111636502283783865518701317913353858884963925757111318536891511224710085874218852692252381841638410646438402122079701523932116151818294072328143469276797269524627169347969710281030037600809647239719356949002912461213909741707737899795398922540578384153566844839766587626519612878348525691803400487763986766911491636637024930502456832432198387002369633878510622586779179734019461234490922636344636033159022691507469590684644931755122736655287723219885055019168995301633544884437853663853765189304035642400143458451580880340986894444732532216453481388634703536208420754985950289728130578602270608720827903936308377427025028949539631478522710898286648950884249675375467732295842357861035172222932787413545298707641199593423834472052612204090260003038969145475635875174477184382638831275125617074591942647907897662539410782361181095419731217014641470973851353744111211968826324187790956939455512053812882516552678058143260686711108301784703234397463453759021415725626844817302928354559926686176300418346247447358324888008141922511935521883818028697925604778856983999490656181642776952397949794903933433963757356121097097064802944890795866153742358912476588797576384798269529869988873239277742958774792567680877110970366752315876581879147471008293282612144644903698561464413354518396063918236540281305318667574172080140055870034086810859686010525988501557723865839887396504949631233229799373426325629636428565187063885834875413006119296258917705566767735246635351566316545271217855269378547517825962507311345800945695224832466404116778139476326606467842410383109093425631897694395740263173152411493721732691589735672367770748875089845649586690074788533934965013755856054198251782089247870394619338865315421603221251347458942255111425097566933841099900975525663054756944785430100267566888818354583362571835334610452518983705317353722091230850911798131147492859068887359700998958557013783442992047548822430408917370920125122590874860410711712404177361706810656843351851659061672203992920778400464210828940732763907388939464099528099055401591535929708015593916896571202326893949)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [302259497341767512012462107,305886274782583806887565341,110337497160,102821304393,13471011355672093955103893530781914388577622098,4071369955120152699313783069570611414886480696500673997789123210385528,36601799413621734381690,115708041339,3179184781248341435964895008893,1227240468551455291454388503581418866857008573644183683,7700185545264243375716757071775595113730694394261810354423,8519902906998279781670700210605095284444240203,25151356629110853625134670737807692,9724273822795593702807267561282927752989546883,2436495720376259463441191377284,297423793991242605182687621,297423793991163412155931015,297422907880871151198378378,305886274800611399536581003,305886717558497965584783756,138851264668665101208209990627986331080456621955471,2436545287220325404174139758992,848832104044949,305894538869810857854867883,2436495720376097265676292430260,736400261452028726599322516206069982657209040989231545,209398279554328643202555189461798920732124760931945622730712018001588586808400180526619135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 115705271416181713501392655858800441277711647458855712928798456837376780052659631809658960797379907485047769181693083087107161916596880731841681441732934072593343660717305062942472978619662804010109710665446090630340087160489397450374336550583737094997342161381656161729768304617760576485548166735101321798154798909822351888636379328862992014549018212889412702737158188630148735356863269896786437698967227290147905509715967321142109187550308582228678503412662037266141769344703042067657907273720489079289288564180510104021991268575903158830977636903592504812079831433455232317954547380911807546171307168928757798399687352021024608290023225781017128250493610142174254104022375068131720798907787294016188408456482519509597705797473990488725565053694691329008390453731579277224265686688261778008750245442109250716191020305039166201278855446691348836623573978942098955278597957228030031229177916174233404611460247082618971578877598133164673201728827228109930148719390202121685007841502144522068121862218571226177610678204598597578491199908613252353953217365118086996747571187330170559288622822188497502864189649276297859594648828661690733837521750375262960838240210799747434078982573168820754922185742018365587618996668835008067534846119399969219785539565424849413087314195917590882614815488795849733808822985207264788652358335236970046496314844169173918362763173692489520698250139206555757450362786972443233419554073023183720621134957249225037803289518358981129695167424263355504859445378636556936571100229367202490293854421484976638866462640047663809915114354233649291364702723046338577160862488400105621106659634590845092048610122316956743586346966252932622409093582224251321912249015414483310566547497634162169098584607569110693095453789459988816961002432190772154442355979255361424027639656360787222916980822052072402365013091260430265792979242754281513629377010541274823262956157467486552551150919128090256146324385607646802690699688101860198032933188904756335659693517537591914828769942040623861207334953446623803416061684086351778691834497263542416891981581203302546195969316973347144181954286540833663742292720871863047462740275070344417701113214458802594627141689371445728072292025613275109416032293552466768754624330367750898181863596425453165776288201042456881655744766450895655877730402136880786478241478302237862240311591353022838023751183612009930454391298229163360607732667387733294941253564334781000611332269245018811296381387978390775949886109465039567478005921175085189271878688533006858355613736912494388105924280602413986345610909194585348736851677076082019876240618456992588747156532323531539287163978761355210180303152017047984327570261945626667939824549123931622470100270043986556961309443747703156289683300718540957229230688998732744961732390707583545450240690096253884694985)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [866424290089500,79661250949436531758651636219686006852145109703208,10304672454430535894237585413511722,2436545287220325404173333535275,295005647204103766481148530,295005647204031198442166899,233349839459354199484701302,2232337407897719323949993558984027379047059,4090296559280619463344416561967,2505817945167341408338848619324,2505817945167341335770809637693,2505885645013239827572632165187,6032555033817165286649894873287697252048295461832297978797,1233259666791469377241991025046234107236085079510784946,111949290419,3733767409819642805337719970741,3179184781248305400570537843639,3109852876785516261938224765881,404837915336996443417607616003408768397402063203001702459275910102,2436521108703987156986538597336,18821428133988376324679113822163737419908586155277880910819525841360933249295527615463,222561997638811725382991361622391105029007650887563316094127355899812080688127]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 49339812226489774656297168059236671396743415808545899475021230866646653283967354618022529252221263658385523109592284277574523399222428154573159259599726985837731862569033351524953056872450667081614262569343592328057643964430135981329610720428490646477105833752538685055386253142390227796177748585082413259496492011169942502834726753208694207491162819166372568953936789241633852540989681345466170042954828997650603838684871771630178525457570553254759844267404337754030962862421181831443529018635965212507904487817892956831882592154815029649351966317130422631828522190828364215351967235768412342194332169514111340571294533744139221933533256795143671557083223351465205421223098377951738218118195021943806648742573227824001246029477095537977545670885178140843911209366404195688959968230125788976167008670817904370844695252387710817898243051684225788123219591438202162692228193566188330424414353324529056445680967911057222959672655272145628841527208146789101384190474478156015685675170762423308119100946857462925385931204305852707432785632642590703333445612775535084357266360689209349834775113568328089438627005807539479303653691103422480973141997332239348226030454579664377469285926171049506408866914872831793975716161707234477729308104376240986467502212881428806810646048279381211643487033961235857136685031669812466209213255123255936502596675333520942552860140904705395906956343862843302219912802967925357452113423426372414176097093113293806115545887481846767692899947169575475281322947104883962308166057600156905419716874261331328716997400681194139328287899301253750170274172121357269954211146677611372502591279429507825651113304274235691911553581968188025280543901373653176063985612226875583075659688383752524550939232848255737764280639024123499327245251379330179836430003258854560360105526686432815039981593822903891483221389496712295860044636543967521287262510718059777914672006251147767030357486100452552156239946269603635235123852572938373260274050573208232281996898325511197712821436505062059999182150858176449108960273432048441899504143931542831202855377123886507134166714518119295390670827371814784840897171858328940688112499456036033150843806998626336079445576839901756152952112548788297286123135125113921972345781791046354320430904554696239291740309798367911501042224765332543136133668978393843474202355999437786573753222594953971790226047407106730815954292746042248072881483357101079903179570269338838176567732515133073123021123460948142355961809511488781874344707548655894336872338656024157039024682509100133659608217670312725326026558442443772549377305458706741010437235376616027652562789426519584955003580041758381746740110173667710566186483072124026797726980631784063998714132796997657086929915742902760226109870695463907691619336431950155370291956269821815095825464758680517807420812690301)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297423793991231611942411271,25962752079892577412450068075027734,79661250954894342396201565491711976577077085117719,3405132584231771480,652584967822494452909683254224713183678105548388998489,27168212602394612096963412661047799823833574873909387218195966753665621399,2505862676308218966950254976433,50621687325201197946718347791945748526965743073150734311595457,27168212602394612121483341314902021557567127308314334156095792708603256316,50824761625761585871511121980914172412322324053347984007405055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6407420698668293331562313519963449538349714670290292251988894527987892479307278351784322973878498674937669290307202910899294320999831252186231927675502918755470230117052856861508627056627702535082085301995611399057846865669901768265739242027286340878179441373556528963812910343789414491503313603797307915854115239461906415397357745451644958524597690652826469404349871364033944728092254180791288323744030398441161533721945203538880849475004404299190274564974102722715210805938810969350663481953029720036132277954376245100651247826325922408841276653169615383028217432510892332039732732798346439257418908818395091000167979866680821427158755463836167903029790319748253018018815349535085151538656114872432093820763731164595900459741882777761752793278639596299161823867075628261203075050576139288869633063023735192134138510589403360320897416038518974565811391400823567192148986313148585383474949866877948734946908306648912378424255396402874657459716145444109304085131250451640614605034082650553941718524663892878233293947837356351988826580742864029441886510410272440135888789844269799494798331645418149550071997659875653393306455345462075072222839136659993310658355341906564291837885530940796619750280348153859889911162045836503228792544140094459557389216591435821391568678990153889386287817626709261540322889892993973665118858710256395773241146449175878059030137849490265577087607467863185299615663275450030007180959895462737426651624597476007704388884160384235841106702753174961992915955177734678995410001215290810573567977316664424192795964475816673728982728195533984520289035610762879674937427158002250062618668788000274037264658756178984932785241991965037118883859568765333252767799984852235930727674823589574846902656448771443373111950067223364276685001213327244593273870367844392590514687502354235263302349008934888447370602491499293243959578723561339453819986868684992386412637534204083508922010859045651455055707913231191180049451357012225224062142632181483279309797443751169863665969770794393547689314950143768271285141865531978508539626798686954593613143677629819557175556682384940744743901348401828500743960434334488385567089671414060031407969550746543554707986968791783937813220969326422558288001780267703295582316334526566901278541244807533460891882727549792875634624105180148989385767912345247947867469824081697996693006430745182399067110276602345539281430781864058096754312622166611060736433479711299533116262541068641564603338512893472162642461836538933057440784937247322371531989347657903446330424225430307676296139010396936860514183166460031399101387832427168971426246349914291988801166055486838538714348817652851788044131858790768896273176124094982147028796774979104309148714260587377221264431735324205327268376415075749651860927484192632937822214513752543741)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1377626531755933831442746854951995897060912,309517775130387494726540979,37339615137756255919834,3441152579250167534,30830530399284500837753643469283055,166173459246060642724182800826098097993,166173459226252392726408574912731717455,27893711090961402863454,9724273798204875780786323912562497137803173812,170161874024153026237185287772205686715,15543226265876760830003718697160702699425232934367305244080223927396467485354505445325,308313424643772492255567824,2525695102902987069333284626390,30587141469531799925735667682156506,1875128070928262646377938211470485035417752010483435795819368580649155669030510581,30506011840789780536677430304972790,75733233200787369447171518763355145391981819339944871030857727]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 81342881068477942335405276437595939358041368482673961648900872269739488775021683480766871235056906055220650588719130078694707535054969473286616402226772431931256348160771290859664718000381896289058672695136949483580753054033862352888338081547568258166982277981871910560345745416592149105018519465431303188567590957881177967855790383583849227953440062254793059442974928638465540466663408926190196971873100453004871746079679686303319139605138351105445484887602599801256165143859979938096716772034311644291615929243406231735871303296893953817321715144419584653098727685878244150013217058279836583111590976369165261827575406672646728639641197371929025029609050219262936951481417894135227170587118337567049278806762206462997867298006226655645743646456812308283462550643631712128276736423078857138459987630890327762422268558278993912294174978213932093887381952431184015526684798851845974527484602632011297776107677527703567957249813722686557175738906166084879603502407751245738015663917028163319463772175176133732108463827018112982455458238451278580655889634129087910270724494391187970350915109097307576815819561929034603360512246859836663091772192409719859948737796598160027055290107075316901685700649465752405028694652460421913124966013259987068917845047263241972452691814420594229021223118337943555713228550624483203906277191163860171109084992427984881088614938608335244560018340678032049626438317224158657754524687416734518583547529175703345154487073598091227430223702919849394495673253708939110279928033513230702738245859286294107614110839315769008665226928346326353670717815049531913735513499943705380935860887876529790345323346180002384687828606215988459188897400610436635707898489375188242895859376384446649000453239279897873415370042290678740630045597964849692756167123439610862706626308133991784467301825923465967281703845104216906983337295094482853370306520496863382483667932607242831452556984354333073556544225680693549651883768202485921055270555353204579460202967811808678266590490064091682166673591219876650368615562405104531133684159193487778983689279978885138370134283286208487472256754633026733886685452106555307570069149687493377529330387562596975109072306205705897269024341509574946983008428141741224728927921020091624623662517100872334246215147013116678048797396063600354522393992582301151302653289755263559136121769409155997527409623693585730337029221986305284060402357419617233873351575087836851000804655896722737829065471809092857053415554549633897158196252403736858683304885306508091996812149053409856911426227501187799169143852156787312597472724613318498477418278629075253383034173233070507549315417521907841587484964628627379782496428764280100597826083076241515030639226076204206108002083849215506559948379701544826585307703132501184328038409293538208708073815554649694565980)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15543226265876760829979028696025812036047604828629103126575458559250378653042427731977,101210693652,4268572015819476077871829360661,3179184781248341435960600043542,170161874024153026236987067785613549592,61873392569053578320622095716912617945227818518568282826383388,33207904792810544177182,231612341010565390871507085634017135007528434908476387473223636547013647966260,19960248367123705682864207402868793,297422907880734811756535875,27941585676922140618654449391629766030365145282953444296085037977309192318,3410838091309892927487331720679326155343601505292725845144005675753774,2436521108703933111590644719956,22828642208927482620424268326461208795235519786129524644422665644436647859494167945634,25475914766627096899854511486968227,3410838091309892930483776879870163702652448878362773650864645683978722,25476548727336052450512877645111780,208709485287821148207919912448893034982,51227354439090384936257383719871592465243916083711721698402808,2436521108703933111590644720121,25477232090797299414222280179229183]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1429629778905176545797782447119115011326834880473959699484160223727597784800437418982865735262441389418522463186054391545327546890436626084763844572593773692249476305813375713065434395766830982754665226305140242074660024633454593787100222685230475511752314298104439594842819634648182140153798854374074245655084527358317669610901086499265782732999281754468831703743519951490048393220467971327788075016929529756167157321873018223653972756525678423491886520869884856868306866720772156687040137087788735035650696227603677181462480275969915788580130120330183943757811554609691528144777417502556190687805571840524392147630037436765115235862836311097574606352772322294818875617322229210883427374965165161616616121888648056973417907150059484938422986107824918020190969258914837895911847276770038563586149848495699533969712135042773144067504684783966017576832478915851476806421419581689734732227522390310933990358466498041036232858314061053661682698968495945441472318192741982097030129838826768692236461877772784051840490168376032430329373738439591179254996472105502773106941738378337475748915181253100741636761726939737623274919442180766511846756875945436317592030082599655510679896210807156914791671274620758659795955167700862200299749611931773688018441026225580778369499665885477626686153674267697800152847196254023917670776173257961884013039977761478982730550937407020496217247426462623990490268286984858898127604473231104316331823131791740242350836244063220145771816334672497483829097297458904733441139589452436734674990516818171280352381211246163759079732250343545265133139130358882118940647732433253399055900959574201960427331091040480300123049068942282258441824864521515062018282896867540163786705185240781980916176372152920729351396771352765138354453306153717010267975845880298937235762989282465961834975162321811095614437191932518982595924920916897516761761497134436697333501170496968392863722581286925286534941674189746353861460625832913055174800139738297611120074729962357784127776407024718076864407202586887754834181227814510261512978001237252371485296653409792590083784007527532735985228856959185159334793259407689436989643204297823253679155605598812032170774891693900569358702557273278813685208054539121484672992998569638258303873999118931120887060628057048646216973786927802703185294564943828068700764535186306729629136016693777855255324897357578887860426420043023868274613193179668932164637503272032359823367777492035165770484204784659150297109497405776371556574808810389248441116048699778907099427354435752623176609345706627869932196994137578782531877691193583964981311201555649965390320228660389369134650336875245647301785489502178594480746542342173671481031873184246379733449100174167960016357303819205767641608611196081404877314510165565820340281106418490672569538593557)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4594091676042732032,25477232090789476877842319741461000,3070311339341756365707754545819,319173093982479522598757077,128623920267084559830782240332973500826088066687707,80427705902265829152585056978344518366,757347965624361481891063011734411963829567858215396063,308308995857713406105330400,163513786309909755584467315408288719589,29856974723800044570508589390013159,1393952112839998643705102818864734529102576,11374719556190340301916719900503023323338875648,2047308216412933740706906900600599051248391,249915553474037176991831218796113961737,2525699947904433569438149092106,374784861645812063100150694,25963385923333662371094558515045287,4594091650541495209,12550227695238518532681865066790378271788161632185286311700531693715350795354284594077524231627775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 484156144126151078605463580178841802953658040334035203831035960326460273642577798451752713785134207183309360679467524327669438275774854255399227962499370591160705479670827468689302378994995201836683650036239159233881671645800759857083585872515963144260088267673508429158553005057732788600344603271426899319729710307641728119479882994249319310360303435655047281596462987770854840166387926220585035796307467282551967955607533908594546711313991524389113636584813155022354204368444008434160836329602586880579595154920414354362357740195757374801664791563402424107373513613245169144994007227491262318578198460973970468680351702603064633022011404961979870333461612673595888728596420063202498496930074313576897496485553725082645212004753964625439841570670323701105622419573075658457734024181911466673484282842882584055139846661171648145572578952845172541808360062936867413413975866717099843050266666872117198477477981927682727033337862422640987272649609001864211924984326734282961051509559048255891413391824954926091992112036935074943207441089828029080007055166861811679073776731154264673790279066376511676796028382793741709563523861587022703975215496974676569021028797810659740206309092145337075891313644761945425827788821865520520777701432606289369605761482196868239459040984268525260353508084025648569548089993392452226740024397589187596097582691686640363597062561538098221429785766682241108751881637107899880970101345286469151687075143823028291851759361271443258965292068267767204519733377639064278782086769814284004271573963306726229469871649572477318772055140359115690593916033139095999554224794565343592656795031961326018310663421976814605706678148683210700239890616485285009520728999821620197102421834573977301886755772053914346184320084136140657781707667735799230325100475831291942491431070186350226027015202542295853729779407774856769195832826582636905863266323821595495134246068381844255837003126045965908981567920156857509256997541324852646705391828311148588735454559636905601297724134415929056382962926535934902987832320556878208093278251665979704667522817280494459627457692146515239279143064913743272504980758003746365725358352270268275711195246892967791900253645774655742780710186976926442102891922799588161121893127494962647560131688066393071744007431689235085557633987925735597889374988477578820829458371602743545301664085587697688554936998654328280722143202139232121202730749379147278239998510193929244849292274889883605687740521735002128368606337800233813492100491178248188455486542930664781476012049853684832818355962700756599933348523435375366534935572500540814543745929371286012969115511448041003403551581307152439570009247503463155207473233417316349835035015074001300124513470097934246455867519338009920601032575663792678471936761204376176080911254916961144315302525016574)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [618760940735528172002861952811942464518336481071743656030428210216,1125519594525730044945767241855949309639208976781157428,19797949477422161223124238654186551,57259990729454504125606,57112416776864827712679,1101574350763281627884464444661924412395944817617806511,79661251178120241332937771466214892964346667640244,101210301877,93180676377967027874406986717901578271597706257852,2794054092551261609407877189791424531096929005537794389733598890374753084223956436,8511591986591084766181193661610168630778956864250118438023036408870893171096997162940128931259883,8344701695661315182829986536320402710144225749018806804539453486617566191494244549117682092254719]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 5081592253631658299738574378447611595044566885199759148054942709034550078697869937623081306385737537237421823342708256298618435960907573448465921648607375461196313349950373105827595867929172370376880974945822847166609649449195546447077162961834396029787991696082965071541897443877669624103471266613826144079351959883020588337461004147722014879581631581907942850627512215390635511658057238217711980499310839274864277414285218529695462967161447457544727922611346782487843095929331703904740403158872859374893284066819598137091568633255796760809443637968768707667909706601492902283585858197785959382238479921094519999526370921657068404827294142845341985373783411489756913987342293420896286933132863785272360625959317874115690218913349735849268525739569871379169610906665147185083887983804279615223466450923314491106175047452330437951337243337715725164473822073334130401096524227982678907502933876732175898260458503182196933626986702296851314390065321998224634590771136813324950587384343590818931180565755546103048936194398428679816228123725738543872996000694467943751683613321300055124154387892169793163373228180059842136182092945498143991583126449568576656856898130336736146330582924247979667516671802535940155592171272624883448595714014206819285592839576466449004973265539496143506008415233974770463269384842593717798215397916060233405941580627896211862447741162471614158619967104474598028252123981292259244700798524693593330924449140994557495244790961425083576231753411086683558899571034340903183857458088529111725589770336348052108275361971245741305017582565497383337698836333007163580647085665958352675514392592933370581631516880547051392172554101425810789914342935399875364297585385884636417265086702125161418282192603095327885088741226143321205794945675982272896449236390099729893183343683153495942138354588508085009800641702351592867291950318824112918356633740323910224267153368482668531250998376375534955239113302833191248469170113444166416013647581277190727550833027160565880679295882025728995198695739423942787519754038073602756261120816665253352533552908007704133576267512830374067769030017291592537974553298137564872246173602189037556755149429027513616594722837285173081397535387746247293330737882105222701782231667040722485834088703569633957206222100570830984048268235948821842231592539711351211849404439122428622354071340427385215212617676768039707136479767186158605418628959730632470970516749360527304021763762018171204504562407750104342863529739555118416719666620443531185054982468217319083768784516734823693529397201910494825900964037822511696045143180757978565410727246548506494900656775842278720425182633573155462972398897438898173992982060956065829361788312571365706781463998949800076905914317780522329434338830379499362094956541)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5709671415985549592419339287725335214142957146,49418690837036796659095208251251352581581264523525468466358110,3733781910583005487027845080927,416362071693102164365695419906025842599028320570118199256080623500,419654286796020260476308765554458082578909546221867034815613118369,8511591986591024109634163267561349922806112900581239925639619314856197217030534822924039268771784,15300340774066247758694541443102951138301148005049079379391764899076459950087544940506,419653885012469340980131162043550726306803762792816764046744201198,8411467594282292157950117365034240028678827167559845899646186335186240593215399864728919902955519]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1819675762158154535522250643797305894892978737240447841978191612027463757482532632277326702260426956365180418638031734864813529950318511071980334556296063460339309939933354430584264969606720093600742343602517569161765247188957773403007601742452828369762910561944565841282542786335931572833864901794582207366465345157680173443350210891463709190364422451943743052457298934015547850174078411695687227464638446681215455337714194802934777623493091528155524858470754412615517410553464284823428226177597005907030473819066583980260999288238633930103167340176090345629517306309231194091891218088643520288620407015733173765903454693057591776307454994596638222999973860706411075886119680642107338620275264557559565213022506156924597134022675928281809888280273958635181180554238433244000973860304586964328945450190204693286456923811207347355405119564228251020950992801162076253072606903647524857558151168977562209424020991158592701832407191170449422364705845113380166406054570800280472469257049393003215389700816535802181888217824897686476304712966727181166305067895618868160209938874208530486283732295642367937938681058137204253660672884492753415440067440229232543632353887871923428826628717407765152126877950022045533899341113055309090439623893615680998393199346080713736134761494530789061925683843399217909162256611399046090295589790411933485643840696838263844254999350802910283351444452790174824611699941811171921747209930627063426635161557749897256685123801748694793449933161956751010674125487474006392514412117212608438163308686397559484471942963825813885858235988307505962561230688392392947811231164686343736630537648026501460190348875085486407043085415494313585904868182626662688891911208314613111091298753728821667160500646718042307833016831269130101963137361197460496267302583991541163552587992547220422733241583186434531219075493880033806642636040806019083294708021297643070127912343497749966832433351276831478555992120092436135596153658374858950568766767408729425609335764216022042457639023054455772653687826870253660039707237247269695566118444189501108990979944455335686952306782060410534098544205089693279437279157364899958529250500293004412566538403936194232641635640146632914065880044797038499978558479428816611042751251240534186967942723422695607072064168483284311704737146706937451341230543825527126332239117205804267267558034463586595941097588969643310073550677844292968547221317342658048969088641409543774662566071199157128261679477083791928401707482036240172887323170417944268343019740293119998520735070269210475219346165383498779791214836739063623383705182718920227987107465416520283597792765884622315966829392365735538249339277297122995831172532920634287463359718680678973353279256221868792470319223384188897424270465127107064037999565156871837987652044)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [468448598140991,113558530461,3555496783818219613773263743403,86178113988,696941492394576847197334737096691457796550,9724273825454131022085920199433081646415260141,2535607095586435228294755265009,205376111140952781382079254139010951673,85080409565421719069190764119618365948,2254235109007755021057329521304414832437759]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 47478967229960065563821845370102061606749078689167844950849739572812669481838906799066546060011583065767349714710897447910275175764248244593957795647078326385442022777715233199056001645125389461355692162277758627883994763994805225832813130889497060894264348434129816997231902361550179785915922852261114405393440003602589095841357855814798831752867386174618880989332017043228342480094491441765777617919854720010533707287572849658902510789011476297286466970746154838512649991705121644144392895179961363246535328901791314817382634614403562106081440573675466581587030432339295667972161341624887911545523975763441040354735295558449430286573006357616236883224328645223179543155493805199153555794312900251033176825385182138877468742520792280814337699444225736490009608724869811328351876354515684529230800066514356655322939298395515752885472182219548582084913495446366441743189534503681458022494470734265873258437941177147187474984112090836192467723661344938253684614288335417181106852771707430197465589242311560505721486119321305442264667110662106514754894276298695574613138965802883694790193940417154175106165608900195330712303344031130486128325750042833388039951900668897394411547956146195978338176790386252754623315810480233392885538100372746553833349107679499681499724979501210911358267071361128367370914873906842451710430000333676215624404355935778470338819834010875526401413257814727478836644678458598114142407658814085072467639465392004920188933512459342754602415175223185437673072523679953864778101506503382419985403994718079617515659875631664177248038682968802067780608643128605995790937579257431657271870222817358367892395125544809606275320094855495181631012214383697664042170416112785978865311396718780832931667433144362007380681507739236725777008631581250575951950938224949813920660139235466912582608433681658336478194183795667830595114163291307547623573367373636999305107118823750783718379187622762657924661085487889947753017732167558074523288300298433973494350195527755576630882744041421532695804110468398681065636314432895596132858746586385083747180784099199865080856811160730096129534216919180469071532446296342643747771307262019091193224239186490680960693938655582000219718822207345417610402181592120885072596608960603998553892000633758785319662015282040111035033299827700928305824584935337463708006397645413658461683365208626443484044096084004559958386482026621585109458252064388769748480306318055664287619299740554038370043758437317343404412308836072317998032474108889609334497811995963225987527457138799609170000254471520201094282557322820523959433067738447201919146602994002839097352119050159920857841198949687343430602354141113077330512631725308417324113945385641121669751494159324323918463920849881133054016571635464055918695212925352)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [275159607235239617200023450577058015744,309522350535444721643170305,20771693327046291377819240342891015,4961051486747840155689907746445903746840889040631940367939779242666580,25962752021863400147132925538183888,6204278345303269689736762331615526389574021373197399534337,102284241716,4110115682525797128192438840123,93181390088923672619565811241153826553245025610615,9024097088395694196314651802946908190005017299537246989301,9220451076743930595881742944282992310273912980111361485817,6032555033817834483231088892093097366914359737053044714490,4961049838430847056800363177492592738379157736336628619948010293865471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 234037859314289417972526792605779391512439765417367872227118481452738081682636263130562077270961372984748425745265938107337302502061721187195869566975851557797152353567659023737841248793150890537894986681782343640808706014631955721273140859518810599603003070693752716714329850001382598229931177211189352192197917534179568822305886665221680666953066419980488425941473527167036751419380109335168999747938071318666228273046093584210618892676800945128936558213694917296101503711244582997377562478741997029973288864605309151582471961531270769793816968016145571882245894034950615801069543504386209575804153550270986862941149397919125014110522601791851339670783173359271734040237070739252704547493575291145933144666085594957420522538789430054552947899716889097331225486598866193401894679324549646062405353626662863169935803723098662007298721351112994427964778858761852482919833908335253028133764460983726513077413914050428821240045356388519164698753910123280105007037108911886629225462260367424618340104769468620924541544729062487800684278932599489055571160695855069999740647442451783245208063848769261489076143000080120699562728907125531175027410975172055889046768933559928219292739107280026588158197765250698293882698473355487299914608648198860737491735928621656831300163227861795887946756669677200408231023726452873309030518532521578324848312238542038541722220178839948104142222147905743248305707446554020029128435083450677973831048039437130456713441050608517879076436591337564423994580528956165421322512832420904393320288852662095080147845773056173346332578211551354977022407259021186563208784797023023084155656799121502778793861260904196188018872120902426292703812234832384875431362186186743797013210980593189810846387886953404688648433409658387265943167480281272354612136723797232976768510066501313370780644324847930128795388203032769233878449951404312770781096087875844407061206888418035783500252296041592784600711836605450596926754245782048353526324890348364464212681998807003733372927685131306013218254079304093574784207754390469371578060248342070403893649931550313517730841833556791459433323126574660317941084775619275288274802088469590234404705326324857524417291474374898710277773449845948493904942936487555682009760316253661371114437743511546288331946690062576601193506781179508329906747529597714876279221480634860236808864493263054017387433061157669951121056077149065313146840444486336841876993445399109463435968072774481510044750255902058026294839881187437909096889364525481168721793796583002238331442406278564033906050339908718667425083659292492443495326047565682603419520460725150296220303014976887512710791519604830431299631934552725423443886169431568876351605263157883987423836454966010903265228755935208259264774212848946192831841575992164462354430526774697525767234490631015698800220)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [102284438601,4594091650541366420,25151356629111296455078831629249685,25152713539559085437913798896757915,2535607095586237043518037175453,4540037459091041444,170161873994442465294372205366151097530,167493113211555399237154079871539162308,37634799062920428170455,393664624471369,37634798794635295501718,116243082647,9724273798204875721355529882059193422445456884,250569051433826873485590679226470313461,4305830515712667126,33131752862770233044099309896238212361604719669413365226034271442609548799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1183863302820994070015732764704015945248023121970755397315371399911475699071060834274463315548339381008564961452303453543139309738214862175847336375159304765871817843116301696612441210881911585583441639047523565087666166219999340070339713436768651831358219940184889007638792430850640607051283535599593665739903429297002162810152270319168857629216132471524218033716547595917166796231913477880044785885659508771423301675272879000960128883668719410542533223316480923373358591034668992033784547542448307697276664471567301805375916325832502708467683198274885787611671148606150919332689217520523035678284810769692382847238394384091366784930193106154600880284690690654828834243558354507503324187843092811707809744845277548870077568964572179122454717328384508983377200718735932019936505024710854661178150626937303658318942706422407668447672577756864077528593061254220800560242587759158439542804856862927379620530214259077940393099529198310652399670287540168112730521845924273874270752847805841941065976851568715935484322568751254428416285169322217067258559434024263190245717427918548652236758751192605215763369404285311510804438155477612380264392025382198710376992908322962033199657819964611891059389312199634986270903162955997799768464710267188960716048730648586597729767800024646350576966503449753635453558059319950362667571293685811718379671478980879292114365426937932209608288315533138636239742747355364051483881715041538938922736346993530335245558376532600187231196621686955028917981985057578111998933312038348947886949804687594524000074263230338902211251399808177629042792334909334794464143196982278720380366778903521591264704628678856359366250692696817805816871524577334878273951455408162916432600597052385353791958160603639593737941478723921848981469060610943239207974519049220245425721032340600054679102637128855034645129953411928585514150543976206256531483512369767711006531703178513473338664525569711365830232548526957939161774615237467819582392582314537882980180011940069824880152700411114249642105087440482724250019042572327075928621204857400657852646489503439991432541463391554276009296030360661372157451422113673438384104447471372909338454078951408733175461277049375639336482145934740051904563560601000854354158032064215195151450668486265599871966118480720342980506944546932809475535387725572485265440493390470875277203170070039039229027927677440024905988476999798523638714542999205318092036189233357904407215256277806213270390453034954990938521142967819076071284518230065514945104941299815226247315951665935358641833424122543246494746283125777040046774531526793065983372377201931903624293092939296706538957299147671841814000637119088904484230837740690603702476017227225952239308278396410851011913069940062092267344742173969872901891964698032704786834297337008741753838614467415392003508274440)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [208707051418449154710689428108804533780,5841918321912274603036713589157397,20771693327045553219814912639544898,108189167180,25477232093217512236695176133127762,2047309545884308549431559734271143017426659,114097172315,1187045141382431118329532456306050931273592,149812393067934484545755346517851862398563823562639,3783299521305122776650426036113,19959772941322316965993508047925141,939944328311675563910648229450047211933729727422836633,3783299521305122741461758979995,3050387024349290319090063159196,25476618072538994457226647624920994,3477198938120859555,295012731510465797989478308,30993433484731068329155527873441707,3477198975971045292,2535573237251068093545417584558,2505820363165887938671947788210,114096779187,1049894059179024959331641765812,302259497341767508787408821,84413118002228051727808036518541373371,114094944188,297430878405763610013020093,297422907880871151735386053,3179184782133857213492353773510,696982703330798934585419080196373282271177,393664624537546,4288366958481865786329352318924,2436495720818999346603846381518,6277865082452712311009648246244630455131629139576640253911,7552904366339548134841564418568367107330819410868487237594,170161874024157863711621393336489619424,3070196483124643542324197961697,102284046306,115170389987,26566410312165588840420,8600761843356843481542505494294502,462825229948708322984861304081945560264681,2991152077334816495582800195562,308310620360366529175760875,3070196483567473486485089398764,170161874024153026237221331964535844846,459410703171527897864089584,459410703171552091414867954,459410703171527889273860084,3050406367162404153156858982390,39699302970797993635831,71786506460144258936858119873542565881,3134635095102959610,24339961226686310250395827816443899,113023102972,3119739471842978618173023203327]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 36647113702486988702945685806819298130602965856156046071634151050778707774028131927592127071108294485969164014889520076466965722557727477279290266765373814919716122421448687141668943053787175677317403156981090406481522841207794930187857027487609247188349832156690047629792553291809963181575018523446605142424018818035831311124317339346427418839283081626247219237631648364066058697441610800698023432074261234241239476735729860957391937032317557696391585492625263357043812514940291931961128740500393293063295548023889274573966650516628568533515257466248751971154789408493449647903373811215759669123811793519948888826603104890289289675049253374483439363401630984760531270320578494901373265049012464213615553414480994854848609708230393428662431768976773471204491275227865381547448715430272132454723730487783726675255943356453695252571812638481834279459776539761390677783329677504685718837081117517487453838662943220828608145647635516352943257590995274316800941733796506233144535199517339093800078574645939596372639881025229200006366513844110553398306637844005861576657644851362481377124617782902266671125963747132894806656770913927404893103898129682245704622289241171853639658206414872798625812554964949201223460135644660331311021826983216204924186775969340425851712970709949555814316955167410508100046142201854680216065620152022516678779303926340462173758984541343590242482377425420860439227286055205120936723790643689854611568589009843330092193421076306934614405440972364919567106003723266278663893705335663078853183229628872186839898874989124076418575275909724210592231289601201310698925993566777975814047549429629900468261952220136167911142928087228472511012503325378116232519108092545729154856521145573446129948511097356616359431440564978924836115781723889528329943634437380238525469959638608094330651492301261768395376101463268193228834872661045124327423702126719700791505672854973559255279069442308003837490337411028206680273892567369918807738364871308652981656276918589137686396146766711736437677648595772229618941258850868301231518325158905249888838252609539135016775621619217390039811631439202537306875051845833345392725814056982158404019306901713330511204925132984155430629682408436779540583855399295948839536301021768459279331049871790720100972204611480713776495532746640748051516750196562649196849310360003048475136723035097501466533889158447937949203086544592394486118880994690815304439619446853806282649604652456739617709070091631453239733871701760191290685014337211986954633569175333759509033095341006208113796606377973227909892644265969729018422056132036201293613795884517254229600059451034544652057555189068041885419967261450320882404049682329956388962867905218643729459704609879656167449375938513138035647663553243920168621620422418942145531414210130314503254529837450797277320945222221744725277955101557453821524361656412186741304340463506800303673639303430001598129822892069601625297139368729624568862355464136826880482964150828582244917292844884898774260733)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [102285619200,56497220452723183958112934563301732353,115168161794,3109854085711353904159242661891,2535607095586705448665343504389,642515589602803595958675721652855070470153,3387117599499919468162947461130,696962762638974782829834699979535342907405,4594091680337702926,664302963572076130396118206641637491355663,2436495720376259463441191383056,111947722769,47857481859109981452440282353535561746,2282725275166091083270186904816613311989264756589625170494637817475655497564467253,14005918903577455218296457596034950816995389495,4575940928966799440,2938981426952735300254179846437961351549758932331310739578286058156136,170161711646019445847478137870106505440,1393964742615557007960996494420223915995365,358762381170803401922279941132630274641738490866929293943051825429,1897368297558551655688500300104408449529421080819600660335422703129998546906820900,156175039473760269819996507588534317575707204146719444624492601822291039089362694300414259,208704454953063711630667060735558725940,3038587986445175287388689496504220274377409467695655789192580552869917338981282111,20771713137713992172277761085976898,11419293827322010605523841900147991065182089540,20771574454571847336582508207616330,228897248739852089830982328444294121555995471716880181890302067797579367625129,170161873954822339850827792395515408814,3119751561396466806824579051951,70000534768738229994740980107693545621828585092206244064786907298205400104710202011941451575023546829,82218076064160385481722957904441019818183888908757,20771713123201273769947311000170969,1233273551681777023901272782107659046585003934486376928,1227286875599762311500907668148751079717304770826777067,4053716906638193132,2525695111463248951900774838767,23205285176793292965801668733907440,1393966071437904609267349888834054372471287,20771713129250330969517005964521978,20771713129250773691374776335938046,4129890081419255752868895306239]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1883097511940657618009782985920167229754911337641227762693180687270324249658023145353595675142424382273605422018396716349900858482166666084349765201474587938947588882227438495626288714654016335367588542188515672845284571050477929718647583582864849862952367196275216888432838129372621805834533037080784509860828273880736399734733548297719213731399395234077527999975500619300559706736261675174697391294743341847445354312556890443696791214958447834707993626493382640355932765984736545169402089626091664333860354559834008655614586869016458754061465671964118732881171933817105323377842081371191417619571633944625659101864188584434940396076414858288518426791664451068048545668892193054450694766717764033262305668136156235534085496670980296628769781908569991607458436066588232319170706140914955709737260389198369309084025630095914822972445296368839033058896590836932236876026372397641377329274508943259958339779954183195601351814421210861648041930626187142810382838968670543415141076645258347602856791761285672313199886672476001598183630240686901909041330877992875109127134910995125209526267517789118293131434912412942924505805429476459588962451545105690349921063946340550276740433058012966886738552492738486960762871966746263153810512250149476674271908228778963072198746654598625134811911567243487063123851077858587198706686784512597125275964268862891660988400431872563160704949957088378031146283650704138645200984075293522096232810231755801130238871280782421948005106962621042954387547250973849776748893741994821704563182511793934474530285374117689315317786385014445131890482046847734751483953190448227200455408465925410749990345475420275468982557655382963325885336809123719420303191938281289153791221475508355641416529781521516394604237153033839959667321179464663078340210708834389634069400491959430159392148466516717791300900095138441505304646916110529288256563729724205979652519408421042610460704052062597397256063454109643270197757429781870482101163505632864692794392094473465281270731730046971194220050518527677417887354463890740525244766012244118769298896531759564257647554164488447557860694211418478647542320829883387462692388093706933697200401019637142234573683071394240102496120895372407592487087077401089852054750089310781949140421952542560731391829879940481877057684232216166476346534432584609178995075011664555758976810387292071081804953065608174129352526542618330205108374301721142561032523253789880745330725302100396945316891197962674690714425142195600919661123866751893121802588527404377050204058312306275276857173228453646601058916603674690007605191169717837619734956000686262923412393473556828730603675124122426017932369109090997920491586172101327156479512180470690631864444908839061619489886483976682104456359693861446613806982151383424125730269693066870191520498104983968076273549902435544101840397477501663216027256830971178778859511227104536089691265449172671165081367079615404752360331227325570112985107134)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [43794235967784426072193226629711760878217844424962775538643667,20771713137713992640713696326038230,78432646458880715076033638846721897177,33207742636835680072433,305892768721132872779903805,9817726239907819556344849301517119,358762381219846252385341638289273860657083369543475990374478951232,96379581249,1339514246184451907822981564523818503615328,1897360154601858768996689324410466829806571456227457271722347149788174508061340538,2416686262338794028546111681403,358762381219858239257912171158904532072463340372166837435383067627,34535439789602837738476,401546906222363026146908984318098714628261350381884184797662589949,2525689066538012438976537408511]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 69944643803482926704839822770187370763789752007119062299747920422467359113088660090236512758456283860373646509159281004930512814025556284972319465953202529366018354864137490278186885230214469295301032288987776227072783061441686975731254658237913604088971803846910021835215165187437933168025283976297206406782993027276638171068965931637597583913403370250483967130510843452206018725405395689703182321667378202422308723046584966642247410124223603800126864085332993398677106501305646114661852283156167773300359253287312331667607622520663998379171120199913585242348857100371847219199767314111517415283218458483182141348198670068354544287322599158817764976444246252947217783998401621161292693308906118423719861121061351122770547722304045637793497152502918483614798594489576883985728598386765246656717707131697229500353114681583491728972842218006769149017430638403332481635246792310387562650781883454698725591502406723848884452896705365306825637020622964180302044451922539464658640940751846460837440135405464526625676761246594878941587572733152526557079463423101798168573256017129041190404463059646732766389743902527325288885154965293466007086442422478134982862666911667285405626151136755816156732428308121462174659452321482707170966363348933590141804485559113881073046652743308088231647014456051144337076306347601313727300320000468275517566042846460399174628553763364477079833380203598998671195096522759857820277075325209272768951605964529045832708079594371723254547407753625881417375091562683273401095906357443868176995820587138687646285649959797077783963747374168257164387071712289105993413397424074113868990232252964791629314467225887712779330582104604304799183254087254518760228896453228486748662769746712433494622179722674492205036220315814532728709277614981186075125484219035809329351616433306650990383957505125192927544922656151396913173253420626199472859928011905536499864505887805600197462490771375362686753826719759739714868414757586018733606682930682232033973203892494049818988208313756683329727009150804482461528902769171381757025113734064556844125533159315118821721374889234954008737239187715505449853322664997857643048875146308007965588879040742416284300335246423243489972871196198275816835952817318721677098707240948221184281781204878722342643778549313188917749640545966502280515311853736989654019381464376136832457198372273295365678402014362493497999006180668124798638161462770838903560365799268979682312108145187029454258773185170251292189977513065197944517289680254898470579790676500838943143744159261461306436032487699770547199324457674576029938342552668308781161444460952011571547798244627161566517655928818633819009037894284723028752101720255406654920553916952878869965067457921334864685348830738401024429273062647470385712602771990772842501469)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [5345976056401874569125160310784229190068749547101540496402,27585315141253940307407638193157139,20284846099372637051291845802963988,4522025277860918296,19960169089388443691848181800875036,5345976072845552342735613352532850150649687764393031283835,1393964742534427373173167217498737822545021,34831632655246777529471,25962752021863695222973909487760513,27585275527174011430884148840641666,3793203040733890052314861679749,3440877671008908424,302259202013680962824385674,25962752060549764298605005357626507,696978715322273208258412699375977609835664,25962752060549764298616001279210647,57850286539813209781400,696981374102832854185859927442766586459292,3477194576313595037,5345976071383782905903536516715299547318243715955588773024,5841967860068536845107952072799408,4558164037853525169,25962752060549764298607202233398451,15416364615533355892062609932006583,30830530399284500837729454212953274,30831174205477067134524202970690749,2080011867345974157466462842796447872038081,302259201455140027139863748,1306829191948001545448288382552839572862150,69064293539572116587848361849604149212712532882635,114741705656808581752764157055650083207239662286029,152007945772857442984475133914417482723233639609559,4053725705953752280,3783299521305176830842949809369,25962752021863695313052503131993306,25475964287855740921818967542936797,3723985993964926174641589597406,14050166457777623407835621710897416852616066271,302259201454988289433875680,3109852876785534289526578066658,113023038692,2535592580064145889987690706150,111948772583,696982703574227486887171208611689052124392,16815458861065705349108223685051515636670182647,696981374102832885623687071989062169441532,2535592580064073812629827597566,3763492480381408725488492262655,374779844185467209630332160,3763492480381156506317173470465,25151356648454109460826506562876674,305886716783746862508913926,25962128096456822802563098969945352,25475964356764069755843485191025929,2535607094258377719380438398219,11285489356787245741018326030697051124475016464,35569520432581857260818,4630195248981488915,302267467199971058545210644,103894136085,120899075936034176599930135,120899075990083970003449112,5709682305685904842409565089494804263347336475,4594091676043064604,30506011840789780536692826153137437,295012731618618168333972766,3369077396246770979,30992789678531565876379086517941541,302259497341694941020894503,295005647204097169408275752,2525689059749898885415436727594,276871759909884336914478385,5665069925588082618707564952325067735538578755,255110356620402141822891336,3793203041324257920268679132489,309522645683343303389427019,309522645683378487761515852,309522645467170521275643213,309522645683378490714993998,287758586387072651260802383,287758586387105640100345169,255110504194359130083669330,255110504194222790641825107,168831428895608079888427720915545175380,2357317127804789675433737368917,255110504194359130620671318,308304569161698425573061977,140245480879959723438897024426461607266,1911606726310196729210108228978,168831428895606870224468045977959511412,2476113429001218337484919387509,309517775202462680950519158,3675253993133487479,85080896392779479539679114294409540984,309520579305700488205841790,4341982467162584447,930964861716930720564104907504117656496488217524843911,20771574467876229206003297687877003,160191365525838453668683377124073616782,169496124072522344049376725302693574038,309520579431865049446626712,3723874771756449871246980298138,85080409565427763549958279939491345821,137389539974872246658763234726692145134779389195683,17120186034470696607976080068752805,229719520333741153487631782,766340952314009142561337162370511397337004487390770600,4125660111468639660,257528946796050262065264052,287758586297000650121360858,721420965974238749390357405695016379415521362728367589,396608986038236997665290565858126901781088867505461900983382488575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2643596019346193154115501725589714143516924222077862650660867295747709446555342906627387551755847678749598677709293602777237902653639938439135965433822042211292152672524315596820313833390375039271840237977431225833830595763905439878924522424896309596917287176004866831359299298086328818963142274786487995414172134168861169532337395301018085631408522184303003170837645644280012894222988161226460840636523605309566350041398752511697282868044376481441261154158318941404084472526404379790002425612373722630870172168791224973125091447905181611125726116278375719540806630036865322372427011655372795312229612192760085763472679386714921156775293981985376573097308734208603467661077591510959251838873606036550383601122402859089728951117540666331790546362607082603712726120593921798646378298140901870787140115669561584820544067272232996293261240840528527478118419726328144410929112164673803443608526796130666133159130184614696735020141050148684142223747839220461219201240693967007045025803425984717759530814599850207176393543993834606224012926077517381049874109116435893972398506634600763575519075075243438397519124724009942547740779325786683757020436330736076176250571447766794562730268412386364037837948956289783216488253600667308205671733479844952074070524355089862673818034033570518095100687456258568995798308146184164424687133100918697792169901949564178094660711356149857607239188341862511080880298904093969567232538388689359166788173043973931097645520798022537973221356455407552628582478942042054300264922398737077568179522652224340418286699085094461372973146047325746914223069382054586928987812761486849818478797430699224406514314142981258423736183804910291780461461815565522349021223096107138134450812541509479429233640233990023652051402709696912533232392188809027085853314167560962022735508329347676590607790172592716091357231507371040809791580159207033150807128071546801060279199142479116290713929386795501324240030803681663577624724242453121010627850440190787265234254271193457854847843875955316389391054438750478967530083186550720523748970526934311388275687868257473369281634116866203697035908385961577054344608975659518586590258334207566662088419123804759351826870162620610793835982538660474656918696766377840656687421663738956000811636901967852019418253976743680412155963260824335423478240576109645155479893225113512852452040673003361233689981163949899131934891164706564953644817356210301026410941213579499020849044542612899988783304380335724429172230920649012743305777887136259176256258233786866234102985161891049920405905085571783683851029411624815183253264516456600659638270627783064235361083976701083272669469726544151807931073734142448813951612130668757420405139734973816046542734009416581174431521399874422259928105956594065737048042942979294991764847374533963868949762517768136826982449832546783941779223189648922508239115884382806193490469700740925591788823759880322810071263526125027228366255994466767376996284943974338310784842796187274557966003528345368734845251407568768775230349628354568229714480023199956973976158483365591534769240666064052857389661298520776179410423237875488388447090689475980885540612617864975484211268369793453940967767114087636089817685777524497692416189790505255708986385876574107291724860692420987214619098897060788)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [33264419554140552963861178661975567,2525689059749862854419394508304,3783299521305122776637540644383,1911606726310358863199840777782,1125539690530365676012400427145822247933263171578148440,1187045141382431123166416326385289336370867,255111390304719586532734645,255111390304719590827701943,255110504752891269138298553,538783247906491,538787543922365,2535603467922793871792566580928,3981454775251777218,538793985324740,538787542873798,3404862071351424713,3332804476239754954,3333035376365942476,3333035373681587918,227305210901750399536608975,3333000191993853649,3333000189309499091,295005647095979992025806548,295005056800169633320154837,2535567196016494986795332613848,2972595670350182105,3188924613448316634,3044796213784884956,24795396734090349033183,24795396734103234197218,4522139643713369827,3441027209422124773,309521907309153001846814438,4305718348078331625,4305718350764521196,4017487970315482863,4629977519638984434,4629977527156225781,309513052259448694551623414,309513052259448690256656119,309513052187373504032683768,309521907597383377998526201,302266581504034150681622267,393664624670460,3441027207812298495,3441027207811512066,3441027209423042307,551988661925637,3440890868369667848,3440890868370192138,3440877673156917005,3441027207812036368,4233759698275743505,2535528505666171383164832266003,302259497161586142177212180,229723652836803212342015765,228505427822304283287533338,228505427822291087000516383,285334240503047353600980768,309520136421721925729859361,309521907597407572891481890,268409573888082164520531747,268409573779986977370617636,309517775202462693835421477,2900529283439998760,3441027206738294570,3441027204590286637,3440890865148442416,3080589700819728178,3188689286016153397,3188794839132419896,155537607316069944116486389462314465085,3441027209422649152,3729294964137342786,3188794843964323653,4305718350762686278,35272498801250775021383,287752387290181791840155464,287750321146750349220460361,287752387290181798282606410,229721881805248148834563915,4305931677227497292,4305861304722601805,4305958048057472847,4305958048057800529,4305687561752754004,4305958044297541462,4305896475404482392,4305896471648221018,4305896468962031452,4305958044299376478,20771554662042018423106774143874911,4305896475406645089,4305896471646386019,4305953672291432292,4305953663701497701,194659490793035626886117224,309517775202445088764475241,309520136601859309996357482,309520136673969689182353259,309517479982482315373721452,24795432762900789835631,170160331798357776193913308014047147890,30845982844473566050164,223676071791196132978898807,24795396734103233935226,281709233787411594732615549,287758586026756085176809342,287758586297000658711295871,3405110588628547456,2900637035579520898,2900637044169455492,3441165773926578053,3333052994590619526,2900637044170569608,2900654636356614026,4017696894975227787,4017564950893377420,3441156982128523149,3405128185109559182,3441165778221545359,3188794843964258193,3188867424616593299,3188920201175381909,3188867424617248663,4305962459794519960,3188924613985253273,29517979400753062623131,2792555040958527389,3765451322224031647,3621327334833534880,4197796886451730338,3693384928871462820,269622632606906276981487527,228496573277049315358848940,228505427822304281140049841,19311171596151813776082063695722420,34535385730980857165750,214004665090040764055336889,2594383459724998587,285334240503034159461447612,285334240503047360043431869,309521907561374371651925950,309521022117658833593448383,309521907705524752689805248,2535586532924921348221964859332,309520136673969680592418757,309520136673916904034285510,309519841453954130643531719,287759176700890805498820552,34831632582670418065353,3675247370293917643,286549955228785299640727502,255111390196606807196776400,285332469507516692287600593,3441165780369029074,3404994014357370835,3404848875601016790,3404862069740550104,3404994012746758107,228505427714204695943624672,3404862071351162851,3404994014357567462,3404994012746495977,223676071791196135663253484,27303361114261061023728,4630116081994840049,3675377153470019570,262366420385347144805693429,538793986897911,538793986373625,4630239228372858874,249914741236776287631330993246945687547,3981659314748143612,310731128312503674628782079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 401240510142287717014949259822365186800088935995643400482577233824288468213205096614157600957187831568193360146154758068995685859450142629494164936496802250413527081961037502926945612871500155398700643527514991628543698829186077831309167339705724480679834006300906883527743820605694479609261493974264217446731570258565934241204891353683171367869028138132444645284804599650026827536505510843856089024379488591347150634725928651424718910599800711878726765168608706784040121959387501802896842057368039012450809607009190124324923138965015627796406993651659499935704247375285994992054963072698487263046365745395273527880580773928114128367349548526942199656074488197035656829635595340619195122214412008532197077638557018258037931976587254462185098126586423811771290141929350511733256453770418404325996041119339225377711965241182500152260926483737788311002449253897271168645969227680970315134638942590656740921205202908191597905219544324873432728379653030439024901304601145419570541393899931609651509550195566765419850277316183631099890757948680384916578897452959264028124571373364491443663437142667886127280110189347688553368277265594524032302939427600602988649406122546682043895469102090489016697466593450106749461474829902445922539081346700271356396504904108281443183162700036381931922101548377614121593993910207980722389171315382364062850696948689483860299911082708188537962312282231464945616918730204125395256096085125558303016707527787520140123846152966328622531597059398414992233858260055826888809212613327005504154957557095878734982337098716629690378289385924831670663082873137149819854890572356233263161016576824066043552338195782579961892796505891206822811245974697050840115073301602439872618644759007524697355809557275149782600519045580554359001335802474267356528078388239850933532735454939535880932898888732166999820409950181623846229012152703360100135963840833327198247311712987180641996604110206606291461136251732978583460511598216531868628320695335663550324006668548589017446885474714364777527786677996205648384439718398891888693667638000130641029425383458445419852182045804773897693580688326339456412077071645490919057550301464753402951489742134011057695491845948605859662856514162855031346677571447022707635205518306706560406124713621982244129662564358915166850907654749307727989410742873513270390456963006375133981813827431662725582590196396624540139607726677424813380413899475741564849216812382407302183822423883878292249429246929559427949964846769710597152027896899280038872900765805856631090616185456123088183454320826512818666933147590884282393299895536567766292173524935164296494384316247719669017769502630527417328845954004651848712566738757820704589705491247306239403559575757565714453694504996204205888592909110307770809626900084917632792695829517215474492061441469610054634057082923102697618005717025717591351777709006291339497177136391499696957405160514118908284771048829561296113976096233212924817527849563800880285324845862129753053544783037848624787725655321417312997551251946182227863267000280315444357294448772251825565091651321322090330864376867944819289813904819253801328527502975063326833898355214369505743718081118432627816673528497600585511204066244315239564483233784393486728442711778838672672414739747781636718028664901108850783808085804984366306129412921614249802827620221263578846543039701818445437930307421982850501515848590412340488758777037509584733455180115612727397089389771852847490304916491843670742157019690025300301594665317666182804)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [310712384565024142766684161,4269685155697145859,4629973125887440902,4629977527156750345,4629946733313406988,4629977523935000591,4629977523933952018,10571740269244897800209887951742122608278026262,3440890867295926296,3440890867296450587,3441027209422911516,3440868874915887135,3440890868370454561,3440877673156392996,3441027206737770534,551988664088616,552017923553321,551988125055019,4522135245129922604,4522100060757833773,552017921390638,552017923618863,3332804477581899824,4233759698275678258,4233759695054452788,4305817321573136437,34535385691398438565944,25237794139170550495292,464033369700413,2720497445846857791,3008628865952593986,3333000191993919556,3333035376366008389,3044800599483168839,182569493880445273798031432,499205662718026,4197601170697631821,4197796886451796046,4630186451814725711,4414048862662965328,4522135253719857233,4269898481625086034,4630221644776749139,3981632903652063317,4017696907860129878,3981641709677197399,3981632896135477337,3981632903651670107,4017666091199182941,4017666099252246623,4017666099254409313,4017564948745893986,310712679712929322119510119,310712679785004508343482476,4629977527155177583,4629973121592473713,4630221636186814578,4629973125888489589,3711282790689912950,2756535063924127863,2756535038958844025,3765464516363565179,3765460118317054077,3765328176921720959,252695900209068110097987712,4305962468384454785,4197726517707552899,4197854075820390532,281709233787411592048195719,309512757039468324679858312,309513052259431098070612105,229723652944902799149250698,3711405951025920139,3603317335175968909,4269658764196853904,3404994014357108883,3404994011135883414,4269929247278512280,516831403260057,516831403194522,4269929250499737756,4269929250501965982,4269929247280347296,2612402256549460130,3729299388222617763,4269863279802071205,4269863273359620263,4269863276580845737,4269863279804299435,4269863276582680749,3080829420392888494,3333031001673382063,255110504194359146458364081,2089795128825477468600090966197,2089872509375704300969138796729,17120235561746920864723737079396542,255111389259765711230679235,249912956384733584135972857961570580677,1881896164923706841170562726089,269609054272026561259452619,208701858448072649331527969200734648524,20771663609231055453000540010461389,2535603464086195504379155593422,166170619688904249254385619692288653520,187405197699265369252542673,25476598186909184560250471853766867,140248970009070348180053651299866720470,7552904358665103296103050998165940062040187457517845919961,1709704233517105578662106442995171943430363,25476598186909184488190675033962716,170160169955080789598167083479466653921,155538499821398044755369279889471944933,1393952112271992137175072472907318647568614,309521906696472112266885353,27303793582970590902508,3404987431515076845,25152079633250167951996918132881647,2357292942646758850787544348912,2535603467923370332534668409075,20771604156672964626491078476642552,2938981425948595182021542070208537692415145865405956275945886440143275,20771346656682018535112231422540207,255110504194198596821662132,229717601331723198111103416,30993413601521029469472809687660986,282921554708838234358561212,4521897732362549693,20771544735551080333506119237384640,170160413343996033418212144458203412933,5345976056401874569125160310784229189773565610926145452488,282921259560937452515375562,1393962747394131666345547475811231301908941,6277832150069693903023977272578068565513503336271034366419,2089795127497077598159337929175,1393954771863897686063511962193208269748699,24795396734090349033949,25476598182064921902456563477428703,14005907968678642374657981965327813658442381792,17120235577464137922081522735102436,2416686261895423577639788100070,20771346656679214593984233771514346,2089872509375704204212115028462,1393963410953444261827167907325766538377714,170160169984799816120806516865010514423,20284499476161637090690281101801978,34535385691398438566396,17120235596805770084028907463064062,2089872509376352986469436602879]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 451100596891175393419550998575955069880550049293177041092369928319808840487629431497825443565679552598807154465005748444624841926698583469532069313887874802154584540116790299343203105862526746143819363671911682934688644393879731303297691831917258287033898348115987440350976127649010623986843719180527868984202348853443415329081074219729003809858969244283098582439785521839396194192378501539753184302290886436118268047934948897147799060790638850685112521074037963228448989680975578277991249582507087282586169635741601332573166043689458594872733594818850553133184723448355433599084465728535915071864175198742967827290958568097008420799487510402467439414516732034007151737324439449057156633310679405426298018761658435585624907296641143984143330139761161128171993203565294360462373061525884338190220910294739697843327209695845473968956111527405153923082816857089017404719504141412534975537876398659307262545915512901180756794546358210328962614865441195293124952496970957174119927270366824005135507529562478927576061228683255779719542838548173691171898536765962826178878534191083911718268237842100695643872822503555611605467319187423867359179862314836323082564001786658783661771991188916953067814996504809496740786397970600395193159246932059403163606155760138676213964294711959102768680712174052314236530245629321534305575743541047382348691929592371684131061417052328753551583610624792333012249540934289160912476981890281468822440316174837405556307269366642724734000737006129831635308741413942450840323337808257463536966852818563654317376734718120637446808510254849830929069256130781465594677999450011297239166351137963852643654480598381684156185702541831814643899670513043369826730870308630701158703745244795640386840980726110526739730712316744353924647048612690218632319125800339828379635371793710165774436210760938883855428194388084452699636348379719398640523420770741840483085981465516273165124064761031058751344808897859502771207812924994330919814583399730887671045080176361213580960587990284366220721268441454331611299757409717898049736625991961736411140406990750339060852925930002986742926806181063841087599756278155669411676043920813817059641447381209372766363790381824095458514626432079701486286528929701593190696012737249184710954477396078411037834823203196791175893940910933634095058593216866052621953964287393274156896532478206123584967953937188367184322123947640510010975284254841703633028197145897667618460892493009090688061584600224988073777211224957328576112153082499468064592448987103773433116590554012390105875085793695776532519768635623108179109401418770833219685692181055430538689461594434273505059052400120176843773611796513297429594868355172774474220127101887336338565796563717506851291220207608690702108414835668049452184204856308738797807958860919824662393832858685508655052618413321417061747380095671558544157612321893337666485065657980863032791204640431932669654702425288254145301348427379691792475560423065170579241025120773416738228622380431020591352344711089958616179256574172161690373733412010313498200664207203361143045542556506320694099459877727488685727852590453119826302930102065053071450469973140415626837748421740824144980562466143097705399807330590333893933210012084254750403547704252723061726240538467428205867852455340660932148174307954193788858709938349680814797853190930964159436)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2089872509376262846278978714113,20771247579154222137088989876894211,227305210901609636278188550,2535523666421118062492677782026,69061662046190184176186545216447507796380005349899,285337635226361268057815568,2535585328722621186348775062035,2535603467923658741049421609494,30831134517649563776085810977094167,34387469458657462336036,177730839609255547163621926,2535603463051484207896172673582,1881896164923742905151954238002,227300783124642770018187829,1862048015355956666083925441081,2476107378319372179825831066173,309515561250812290309241407,930964861493596565605001497168629137781083881967729216,20771524949057024117163172409031233,158859540529910643021247144022458841666,158852969029199059879975741917513628228,309520136673901510871497285,766339123697226627867739125675267390525291000254413383,29517817290953391618633,227305210361281043676936779,1862084280032356804901777848912,1862084285049006488624959994452,1125539689638177906597024994908893337644234161650121303,631625209071945064482375013997237066996207568201398878,1137478695487356781405313055041989924223791269493520992,24989562852800868305889691612625508,2416732204175910064960669366886,25962752079892577376419072032881255,1137478695487356781405313055041989924367921850732165736,1455963780982328879242848647820,3119722547176363657377157430028,11419255707056040417981591512534637116551576354,20770930647160613069199925780560677,421298183998353645359572318372423740631000033664226447168956709771,1187045141382431128002710134887531831802770,1203320871385814162893594057709058897394585,34978954355660457261979,37783183744840985623453,2347403937116246814981006703522,170159277529030419351172668227700800420,5345976071748935307784276940034811446043315580513891040172,2938981426350403336680967271142251014383324340394074622371043241540529,2535556302105585362056511208371,766317199611255151611095519476518909070344191833193405,4697573487597141815281231670734357933632746664818457189675085027264407369670551979791660657542051247426550783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3115943924327071278940308826974243054791685085555470469419779932419013484154083028086573923619052727893053817019978818108346342020596706490479206913692039161911756061424724525428754318714723472146300851234459220263566864583536265630715786571254926579008583276333998338277721181350834406368397349518074607812142226115051753363004633236895075296768182472458933851453937621346060512675783776374763670322398932399257072456720429679221317032774982214731038867723794162464133528491333209882378573594951783671668586314032641798913903652645413507041458159713245582141573009653955820507946202016720169264484502581167499925763633719197799230784599248393835891491666423061822463616616271800093180174559795523502175919249114708604144002342145927920109874604450973162741428365845656995062948686975748613290676381691093121833986818319880653513258207816124134525097230621622883713902907507680313824055855830920463447607871825720932244317701439498267682738434289256734597802070335151670424076058060520563937258469548891149221434381823482080040020090137960810339702829244818633860190019484712472006181837658285069697214533766826183451060419411794173687335593837831115282403017039428914902010654359522532177929097308660569778577221782626277171535495771810689933039040199024430336776101337532175258415215595616784137688764209092979300009282476382649050227064540821344086124595103791982678717911838953429008966996027761622988236956669523637043690051420590309616439652044617133758816934200304728799496288717278059892450087879569313824167889608115320221429866023151870901175417586891005196016220107701896781710727568250307032948083341767222368311715536751032038257276226743893578215872734724124469961878941921973141236016387321690841234228721656218939111209127392408391979564693861356706250598995754722939408535453532561667081986998883579174146770234697622884759976429268203336942645746477866061905032694523056575108913127835184429166905613494802515786388780782517498176971883896692316616780335651618616949378587854588937734867532133378041320601298256574053706883834000786027510845426556073209732459421947806699578815548516715051062530215544660319800842100238438550008544018400058214326180632544505245363329849295068369498132557631682797248301432519867076961348761843885540826416604682743764521315123724052838500727626220782662517155096714807046882542820416051966150044998263656152435975641923695743311119030600927488512366768050051950183823451789497996871374095210173772103989351052440081229279056325136355223898102076774939891187214006756574465578287051039896154123960017827759992030706504338073363125912521728129277478691857539111071774044314845472877005166109980943766877522027792599050039090767647966050842184604952747434625345150524776118117535327145166086032446601489528072356400879035413503681902413676856131060291701112906956805198625012113603938784413202820536441450020309888260685486531416408124655026008884719324270936181629398622284889797842854941190064330781604059645)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766339124009551435401078268074289580529769376662862992,5345976056401874569125160310784229190068659470710946577564,20771544752477517619692218925726939,213996399507535068545334666,1187045144789885866697760098026553091210746,69792368203451611510477689035543366693315469557247]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 454831071627741829451169692069644858594787914689864327731735177933568169126608322267646933634927750837260984490837835720392236297212599604679255332778689108712062260155199027784475760032819182110197949823520056333719523463903582294381611361368093916747253245160982202776352708801085049051664650582743737560825783189810311952496402618660286635325423163609996213570130012243579930720680916249975981610000245530293558546756877359195028582830389286928096260131887578393986223448689786777971430948277729652242323120577896131377359132522045489887786571506023653279487036098214832076634448731020337646827640080502784712010897526568191033165827652642898854629246001581906515065236232803782163080767311557383680064479953794953430652868145908688139104794760840390334454145261474976665905186305628495459158953274690640415198241964672310693633405120144643921306205273453507339233380949217406842932656336249953412714923863747093754433288530395671751105033931520528422592934294613019641095768947739123101940278149419953532561946794303828068543541956661660553070403869010647403956780120165857166677299287307480616152920183965028568217748283030615170780976580161245430811281982120356473491065004589845324435809707256312566259255462918302261277620750408037102607650819327833066257817350999550756851789215082571040663461796459590026231502238616380782240462175170896130983791151855378271231947660037254065842467662896430532387776896934379444048931871529425156919818024554715641594597937522570992929170679144316772300439825531238884738106644841387808855141035680218111465333067047077443857330455973230298459660437317646242013900507739749490953958029885597955260581448711791345093516998721571822883622559679995514974974744383542220356047434322167841712261406272071637809540228443254715891731924745805725161538947936317246125743716922631098735461497281283712308919091387029767295355516502878378061826636875508540518501822796459528431308253809202944628297905076928526536705523107099700611702015385944698691017336082001503949997033517939630330349281759997893405176202793789352498885408264116928666884298098646760037807630846654385143886777695139251300634434486777187062816535806625006260423284326068855993442353712177877972323376060441702283826034275070627207592435459149431543037008419800316650937503071942161847259170039445245222893284104520212075512959403326560782435556911645810889715935100552227496820491367229410722952007244933361859640294341096539236530221929080569978775982152914213075764934681036847275702008324398722841374334012610438466112262442172938436277385317494879853321510593035944986364664373821214856428497985679614012960805665076333409920390087511904446970699998487003424299717928456605413264278081549891230982625496920721144805290997808445487325408270958451268838557226633832)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [358762380116329729804746662015008632984642446713925436206752906812,10571832830706109457870601816835744679586610750,25475320552990240451914939197472482,9813514932494856613403718159570142666855202627,5345976071382311051263952167242686458608712462700353863493,206049730578229280672846980363557879623,113277796235963652950721712050043951699117758562120,2367208559893173670125339950924,9724273825454131022095592786581639199707807660,79661250954894342558510369593903474294446133002183,79661250954894342558510369594493986297384067317723,81488440554996042565656028834283596641020196863980,8544966771593478814840815780259852622685286242916177562845086391397542918450860656594454682976255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 206771257394105700866028598995683945186916229086801867913844558332682152110820014564626379667691112358159811273313729667884167951693657352520696505873590071025685254927573316352647243052456033574919387150259204478177878138069855958581506787605966799471287666929298410283006750817484607575247294470994567702965579041363316857852507105481401397051726744572543229249970796145460872830446829003704143055988472609625864546565941428720234677234405808094610959668043092463042980312413348220650879541848202539211077634615149379761681837021540331169664619050174624851115170704459059531322012616522733328037409628939407615099335103852814340150707893274874425048488600107386161707049647648785448838869469064853825628012450085183204956910750774788915463147755574628009899456382301085822301003965983817445056535761099537112275355017493551720766743368208735203008368335746752581030359669857604887546745182887387237378641281736373237874925441729910740619573983528936530323977827936924728060062520361382230470132673207207377008844543613237783372019902737261111041808701579671238237310483780257369336701443017371849397716042283735081568542358823727916018635559437490793383965964754736707448211035016508265416179106643919240791511430175339961400033114256863506290133701395348133629660891582178200244184619184113877196729105202281719699795351670518706388399312681978662825440334500628266104765842176433119622344531384312626860824246194035455391272158397591694295674894123755733941360342206720730953352618393177016335426855893485298806243933083905144628412550067194300846278874937090239550056639866251077566707730551775901152869156303019428108947047802040055109203888256585925081707074355955534157298961333551087265359234994667327460879243759140952106267391882788936401428467907476127298233624484017175501309872617508181723971878970408162608449331159550720489997402972078200756615540969788380121944933080665811784817199310922106965050956038729237031958921352024438150617542916956221783381516688996887785930096830342201073837050563558082645566410144163395885057351909489764916294740598803490481301853802028540317759461792509413602785427781401059584747280792835989072769789883979317552700585235981168274974226402656201141167664748739519285802865746352184688704455805550030109804175523273076463468373711218473505639507951431820397078983543454854301580677821423805312377759891627984225355668259446129161036708207148428566300976328571174975442570947111817988155502989791707830604066584123813712994671150315334917722548819249234610097188280768266555097459462405457599499430862213308014413842919830739648965178076319300978555071019241686484702188875582676433287590381222561082574920203166789398148019502897841044614330404162422454838348929526824225591862298701619560018458820938331099081558694252176737104)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2337458096429535996100436443166,43794235854044156470273313265944405525043048715920826442891371,144902971360160049804946240825658884244,9244779436511348947555292360749444049354013621153892319415,20771168367925819923103115392270572,162181069323680416065919126275647521025,49016956325955605278571746387687295096523458230152181226324236,3723878398533872699535383085328,2535603463052889469532605989137,62073524115964238269414562509292014415109689169083440674292008,4139814153767620153341456892201,19311151832637680957696536193253674,222465963794555176677163307,9724273817478763047376424223762123390385570093,204719042229119257209067372012783976757,618761140916165831286772216023202518438286843560850136271583887670,34830839625847099539770,208698694075220725545703741108014203195,112547045232173291310914938691307573117677523091774,288965445720975649736769855,20771277306640126298655609104318785,170158303695995914638586787173624430915,2535523668783165995058103533892,309520136223376589712998726,237951202477067261623241014717791846728,11419277491108481827818618628033462587456471373,2476167837747515523350016704846,34536232504485276041552,37044989691937402339665,51427363392359438109462494408022689797021876024618454271050112,15254125139700584808552659764789633,421292960910208516992716754190521956075612777922556555725602996630,127329077319707673176359950266947376038776318526645757851936036655896898507195019686756768,2535588959632709263450243613089,3109852876785516261938761744802,3050406367014830200567182573987,4278475537019274897607071056292,1615722126044940629839786358123366173518255856104297422363570514460266068817396145,1393962747394131666343037565689105126048196,390822377311813150533558494607513533526472469874780729242199185060435854279123,1897352917044047367528171494911482975073024752607718902879763803021405857350861269,46773449806562797548835063150554871227122862670294,1615722127922283096917357563443835446198061502802243153630994000171704102849266152,38483109161720513157374380630051924726818775393638075770236259218218962763360970969798234429614352932132878991871]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 22673903794748553729598494755163699181956528228706718540631993555252235835949913904465720168206399383714367881800222575308242979603908558673424867640842222239329880424990289504759606224310487246552537423315802942396065660331997731308811815836519049363588900774040267634276701480336277593606698759294187984728251560537976728244215548880336245626512129156534814462077132803837923412010989136255328878762178456853541898041523605725930415403629681434694797776726329975704309284554365298225617332167288800482521928590005083625794142372337190461276069994608461162245329533564298812936670863669982722694472835251039585840223621685059353600340069801837850397663635170577454516321414302671307460068503508735220327428667392669943961723360687486118105599064373974364220226750186159872349780703890556999944218239589325381518034864407935404088926312036493182132468266427629192863373204657573735687159997796393122942922534737274345804413113410261593693548566735426582673870953663206529359759428297418439306435956187502498393877960156258252893432399479421941513088081594553441488889448524089088356056683332518956583824112979415663908591724112426901963687782228168539935714039156487711708198530233609343714408475388329734274558243840178497083864448250006852617515071840997318422130771733532341610659206166585014126681163768042148776447746817220750049130622273748961557976377104316944633785625749010274357653974793941853842087082254097529139291937121082172737027342133721642828298954835569087175727308504897076579726737795269741595897763428087552730682200040795800117768737135093993349040240504561203609677246579340137728705052582030556638351723312776552086416150826660042825740155102015686316275615383190809129815211801658992589266775602163038522016072334164591421172212774956799027131382623607690221060873557328189330144472403020171555227053663872808249218832618345504194163665769228825614641431452595411999447306238432205703823261471524760591098665437827986693317315371599566717114507624954765065591472009234397477130181720649469679115821002901376715630414796166799367599881676395276721152071518393237248744121179443970686591853457194167254888159622997869595194033609778827410046988087478920449870982797370579667728207817090276920223997462872151069311862829914598155329858736899085679073185041927563032035099739044403371189415408540728912846499751902868554228586934288182586909289561461220942293706195986849830960266751078091884282953058685700140506284802906329131176807689647841622940558881191097920833942479897651419474744483782517017442130146973382787907359705493147022688544210090216916069265087537394456887464845754893485402605456700114703407192629908225511127862161844386494152655765183831546470581782274450947468131635317161461728716899525603499313432576675372964317011759489550415435522437321864944079336747175621154801928325199040146688183072022029619414123632787201238536015774448896177674573912743281420632890098800941116574052049241644852)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [712455751250428917811063412607836472606701178112623141,2476165419748140088784600646229,85080409565421719069226891874026013359,79661250954894342152812649038966111892676570694352,170161468227393639018188268871512769434,51428000931464198854005344544400723929815676784265233888625568,30587141486458532467913337511330721,652584967822494450915841220927210388624793277144417189,279557613159127551267879489257329047702005426942287583610614772916291399238582,208698693768209177803554084115024888759,309517479838261557001503672,153191099781074218875951761821618400733794660492929179689736086225574045551019577006015429,1615722121406454811249635833051005934682848560613010674827158311978018378794058751]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30622619233515640508458778380575996953609954797117628297812310365961894805484751191918280035122201927768145462986829934708336628032774113682552112017443201293595162737848290534089043489989323294481685019239614798603600812215546086621944381134218568824440186421725794936238374063180472438430756880249854326826463189379265532647884421187580366276910904640234443142747581776093029445448849360801062699847205135188994308800710329822444780964589999853436171876133737252963308187567979403432870524955541786669643032685983159574096287051326137072158540230403801555471697559078167179827455332052904519036652756180312394089313691641360947145139975956673478929663953837644606928539366649023376668791676905584880096352562863109620528282282237497232846315046674444927456657363526194422916799835693068670013563277427573528085623650950512910319080498027545885522548634511954576850662486512632462500847511250150101631882283050489077009374673644941307038731784513931114993941076472183535655670565673691062677136755574064106049933726942547269959847777913775327308309296074273177873033681595658026125600336818371739812991938062593033264508198943757126627500967917215768311888324271089726114723901888217663930887393297475844072094724323417685945067929957732141888480366107806607350361895626890523631168506750167019494956312829774620757466534911705300857031794890316602489918693974662326871979188097761933149294744060354566866932515774085827259951207060729226969149871671706048812638799569640779948453298025647767127174069775409783162191703023157120434337706986333134876845570714704881992839975984886012633969569005456834057219263734875966781130783724763838743396361504985998216226508091414111909370658489831826215596864004935577313984981069588517895068047135253837879344522125590330227977301541206687326032446314014794132203178339956003804870198374711167927165747893344658836473966807669508908711103604986941173391258725838349018919074577112056126461061189864078140245375471312799610591865257799372063244347447062099926028424481759890063027037696551428887537804135105714144152796929028539456196456578431277136789318288854687264589464110042769982448750983376085661299281810995037240648012239408476448485972645558752187149858480811627512408529048825679836408673219395603400930481069109459874180772277479568069199376215667305990718051380270438811957792105899574150128711421631841194036116269233299905551183222051415640862835415530264129756540673657850599355272922107650260003694599755421630038535447303064121624197830245308657808849485008212696637322115173169324531481069346501135255126992929762751440943189361164624759860753596473839847873222992034286937187989666660308153392549559147416288011949172387309964925839408806591151238684884759244792971159897947305840172395589029582107017846766100496581258441167892748117669047952333756624407881)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3119763660248158960297195815948,6277754320356108982735684634259134051665646425005947274258,43794235854044156113434167501399200858502967273026622990501066,631625209071776291739622983170510951710878864265397521,3060342537476944929574579094846,79661250954894342152812649038966111892673081034178,3765457927076234691,9724273798204875751075762822139417955648062921,652584967822494448920944462713821697423414029422872015,652584967822494448920944462716241615494302905104516561,24339961183164980852353369560466899,358762380116329726881341946711722655183930562028466573560846927317,1897358344466946542078482688070945138280546735253651533904303475282968137293546974,2535588955941865009527309452769,3188858610537907682,84415876716961412427884176111985214947,943037259630222440578214393378184299915996064932459126590969924748453639910421587009501927481451471619583]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 69352831970491871802994684710411486072759977095389208161789391448406966397090521518475443833671996998836820034225728665672199903336666721172965445183267518101740233993439825238762698087841884111057710259876005126840883842499179359992008290393605090839418984761136841535030673255625085943934753412757661154594902826437654984631776734295027416144274027961221688697778999682655034960747474946176540377053530952360874595441836330739096232605767121984455012423927133705306353778992809679802478584332578598022250644056511211879727604881901776940864753616703013840177595630405649394405290646361078080986278554721574719387633847474679753714941759800825298802746160993188951330507128475206017107997370721268814590171715365592689160117962403175987640277477560823588740914898876499407884207175123917911232605078262973609772530405871027193623723431824649283837256772265392698315192421251632623160489574867635070812153904411484147861607876998271444247261123589457648161005266323077538272643924769135120047680944759625729416179782491737144768232199354973547339243256992733586620151286513534346332016432626417107346040250255036761930094556936314208401977223738909806072617623937615963218524727971124570283244863213633932720440226388686880318148116430506392180927682949364600422896362137221823998057459479693163018577952331442050858913469070615226857974689409316125038002616659014461141952279859648939068419332019096258077902470734686769015719517635327951809074059529757692756782232489297693913526576849064490233437267062084594988323548535460760195692093087096050392460104317956805971275906244425014792182225945334100258823171478563087775303327485284914127116095812612670987192315572771342526461555844289074737842346401961084931201985978509091478106269909344554658384490746864287146756746985602137863635068535454686595402013656895582179594167680998745386503480166509968816353818467784097769635947338816335696989310658510703888020123528914560036754291546874573821647425599311222989770027060659169705998350433108570862292247673910677088992432703482188942839869380121355382214999640371553411658453093842337042487680083153239610108318752408991184732522696840678793183786597868116491406311426270149892539095739036480048227023721720422415630261871155392527819528399909289099302868745989122413427181507886370379422273003755436166448354783995882905171657026437080176130550236277186488994229095288728088929835832438753829539279402981436394840706237153942881678072277192409254123641729660363085419300001503165043383502744710318820232429522766642138114245214501782205307374738766720022843680522372052122504716411415051783904258496340827069487207263552593797584391766383639550644958097761628698111983683219938330946934769436140659187325373745055308216879384762542886600623594773189921495821698776541588712865801588336255991395800306926142949434606708)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28272761651908391733842171323015988617928011357242272331121389423005976081,696941492394576847197334719088890018088467,309521907561374354470749716,363700301403840579472629276021171864570707329678258805741208913482,49016956325955605278571746387687295084429920227227007384995421,14006555869632711227569907245027196160460473950,2938981426148555197193260163999344454024999308489725831842108967667313,27610274862710444374313346255423025042031500042048701667101541767175915147,76736637589423187531686926699528818722968720849662358607087259,378175728259677168521876010212172118606387751658622136740678728920575945656002,93546632004177224145041513880043073560875596596932,3451261559077358957932371569904472587646802496704895670132574935500516,696965418741909699177306970215297899218663,3138931043004267146539885868558419523968323892216165484276,393322999218049940690040680751050301228464606160893883240065976108,125622431453288615953561247110061868846,1747775317402302949560148850773945526765369,6277850113386407578247482576880189622232155559254998042426,528258390263499483622436992290435386501050524927991435707907229508,25962752021863400093087530717988677,5345976056401874525560375658991218549969419106654348035920,5345976056401874552791607023305754055200945982966261008214,30507051718885703715301507660007258,2786710343902362235041869806497073545650472742431125260480685237919675761325688674,652584967822494452910007822302017810936240024268490603,14318265462598042487991515989535906360321820530,285341175325743610146015093,3451261559077408018742862788148781672698920953698596568935692608915322,25151386377154547522457341328344955,5345976056401874558236790238284647913555054977032460879741,2089872508490602957958806456190,17120235577462956537719516887467904,41634785195776457635264531737803259843047240605178360841504619518275536781,231608254677911479631514954959518535897294638399367735823645975485371128924055,24076135808454171965263782730411549652083647738101720447516607683134146469,43794235854044156381092119185802280210578324968977403286046639,1328619228268290530752143922775737203050417,253892933046530587659297551529978939314,268412673481456925527787444,652584967822494451580455258433751058362738062654359481,3060342537476944929570284128186,3070322220855733392577748813755,86603696285692750472554587671516934820877468354493,5787364724550333973612140017004199885478034094836012632017,1333989300283622904798868892691269325703126,8631870975360497286130380581360671057534839874160570058716,5345976056401874552793601595466161438973807087536072214495,704319744769330230198752481957415710865565861001091066349610780653,25962752021863695313032711385401326,43794235854044156425671822869694683404667055714190532551821308,281703477394408096768477182,3763492480381408804666215385087]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 602156896582814293968715317288044468626551089695246164153261519767094981000152159909750248976550512620230983923853448559870891458703039239058199253613546073483016107802830275759353248603437102210004121935594241476836274668580083256645659738631357882718856914849461743202810936099542247806683605361160062981970946650178840145578014043650692772192736822117375831461605430066558131511649441681459395847844122992958801682598769584948616171853910858172962904065023277492832277890845279107093919103409969248084722705209868949292254452687222084982882233817832751577936729829052079646002215054520887630342949297039557783471059924483609051647843323799519192488683302168786126144297604280956765794211314928121652923595352813540210370140195411070023513872346112513328718904312370745239544724354105218484643994773372439417848980645459993099878978893881292131941390037312991396566916843752205484327597526916847205192991590550710026561513415717106097680406746310329716422433462231407031288197743387951910570833020611640603403525331915773443267980131011758375836565922613385126336772387083443812764726305732811796306751210992184143652271589258734572097209453863324368072007824331138259114914679892449033008724803867092296947926485664468412316084740453562797424243260153647590772905393122303174815145884509519224707461772083150119870644712553619934902583435495028774058176116934203795665607387679683339289879928030138502659022093972265624048231650770897998451824664783135265609529625304203363429374323321153318738381248861216961798292076054173722208089642589429117539208917960915495685889499950624393748583549722149492285748105061579875570807931667877545868933143493536576043767385996690472577543921216313719363446213303474421101903480246678556004703857828490494183913628908824471619731629073216964468392960280341711546309854447447860682463247285340850673821670863289000012762031306038261263849163692572252263516673008002022797417039632472537522330740310245466041529328888018495945785330778584593505661663804109713630362523128895064686748425102346043113862989029825365432432871650581331480568805433409592876590211515438346676780562340593404729667288406153796606965925444929458225620766495123723136488474183334523958146587499960288889237789364018583570864581949767271041002467494325725988552887281119900005612998494789539127700588482274118476660030596490457041970404754524537711450287900641316752266288177736472951278130247125512705003556905643697975218468756096479694118901792897975076270445568771807070877061984041313683666197312878764624174925035253985557580976187608871109211659403846959407505770834238012089363831283479598462555734048961425926161395143977862969453242247084839276114626371591694208277955771673801278655611758004750430577683065841112704417221727889904715984954268821011713224079007119469002636274774574839744049430418120652237347998846635738973802116126898232592462559242934299488190201080071857485030473998205)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [43794235854044156425671822868883159239553760387262061061523464,1676988607523698393455331857067281700603917,652584969606559526602689525842051742985737514211264527,19797969284453195590540939729455120,1862039549481018454117145004049,2476107382894056614918649956371,25962752021863695240970715811203092,79661250954894342152812644200163257996823239772186,2971186667866800910915966486555,2535603463051736517226102474781,9367265330740135196739126713216715436361376258441285126198,5163251083536907286667667408210219935629223132520225882163284125075541,421296777559765988934019045958667542198611830416799033679661680731,2535603463051736517223954466968,115098963622114290957009255160314224250896265267407,2938981417912973140571981562415544027622790040948337235322957158336800,43794235854044156247265861281693087190042981325411058730322253,3451256619751373588769356286223909870586302653584867227096079263517033,696982703330798934585419080196375429761388,696982703006072368314323423970137694259565,652584969428153565014282251706656705145372773318576541,3179184782133406785351305775521,696982701302250926404440259915578124192166,358762380116329729439371252676965099074079035416216804503061449157,34075715863324363482611611899808198,769320587037349016007633942613986574675952224804194775,116929542902835010237985702746328350932016431024604,3194393501607886346051671167867113263979286541985326374089612623386571339918658047]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 126401523927117282576110050441216554255253886163401839927912643211414289418021337844597607026916063660679772009163187258733000325034395348826049293181493680625621373996352922862193906590944012701960014127139926894135951851430184941167411865008945025661518942001573937903573852356858636267904798017215355029501135396718482466179905405077955396221520778246074391806147015008497435484935997247593669011647487386550889160504117020150910818811009285336136229800290054789176780703685261895369677317163286829563024799639446391760593026350592189974147168250180778843389695996857958343730204398869170076639386099911807960847838055838445500515406541497920117368284556840423551635163961593716386574660509379021103481968988719663709979659847862072791969380896888097117577063323520433841162329503375153147204342733050609854570235761977130704291940215696788556781045953409653016042252966102387497407931883225424296885636526338739906263979529295772819805598590937696282379589567086873945592426144057197065696313545928919488310066833060789428398122167628071106022645759567799376955304931800655581165451280726353775687200323956923028747306983101444272399578819072191931841191492919799570809829510058171239609230248570894326273022189246340149236571891947176430470442167210756396847886696322845125707303547677444849302524630364178879587845856135929891694336322378120801254375277975466478245901737516678728486451597849093163961831502196873250999628265090569223982919623308461645814180290774721236107165518701554510352195391105178976262029174984983970384622384430739281375730039075336083283367715431913409099138230626093517938228277167319975511908737216515877043036615615279936487361413981123098160319658390875368795627781986040416021460820439370312945717980776711263932160114403621893429953103686741584825175560878213353363904165770965426818385725415301034527315501077987858033153785956335432501158863177700439084974615628359813559476899229568397478960248633429918569540169172541085845316726047888490466890948397734076554927569211823310358507878738114527131196722909177389476202246416204124540213650448475216795510122029609745594724030883430010958608985489063732694484525296756022344053694684899150554042425011821712713903689997895706604377201269349707172957813395787335306205774350198023154732980584319175043985712247598949808351989785110741923967604941343817270798837970838826575799248275659318601769514636743438398365781995725754170628156470101174174165100039586868461963140410613114857705239546750546238245573023532306586571692059026394288781679254974351654617933353430734511931271884456105852731318255589405693495727828090267062202179258196207018168809892008532225380968698438931932987174292837055107239250100468108640296879160767875116758161387606550279114137166525395364412686448537961962650975449924424648617667869191514434320725865714546298453827928708)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10660442288594556740127899727095594896500017678,43794235854044156425699056094819644101682656830413247945296402,652584969428153565014282251706658181389315022487734821,216231495128046684075262846820280961162459944850297999173154034073757648079402,5709682303023148663088691133232748903168723532,5345976069555434004598994291492295501840364771687772637883,295005647204031198442179260,652584969606755529912353706696171323292884553574566591,1897351105804855721834274299630753838079673233655866385358639686032559527299041988,231610021592387643818224152783103210044378843254458532748350967866522470370028,5082308709138011931021979195074605057047156540220423010240529922181889,15543115096424836034818750446247978132017504465237700052870713412620306970901551696649,15543204008465334452411906915283968322114699289467168665043584975061681331645660973885,358762380116329726881341946711721357109715928321559440941059590975,231610242407819301981722936966644755624960111530257127118974354876114312022896,28272734668923254636440788203936127395625013614528504418812846331327859570,5345976069555434004598994291492295503759330589301915175854,5811875675932878704459866452624320604885510748973013322712,15543100258753378073317385703852092828489977906503086909454313904221237349456070757337,37549814234721556105357595103925468382923684615417247802481556478418144220,421298183630554702396950693372099730240758221927632850687206804460,26043228021892487259820856322214895,1897358342810432955360389192673085076353282853744138875592893096688363628456233971,4697613809564720551357112198625484465837653445937288805891972079424683941212016094617417578273617596113669114,46164501392543478578263197859310927307733338997515762407546966979631827967]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3752356839324002894906730558064988933169812651709174020928303032478106589628932718322835190530113432520131801750902465945547532307457544263474128314947947035408260470460443779654271107723461631852421880506807815451965874666023521192785479130886073003839812324938854724149574027369642573136870469000077359367943246666500308755671489304066148617331953679344233013106761473996268439300109551405709540324973705054364355560713581257509770594540542776438076880875631989802797307858519039820318264253670589525757134222316778239717267567215670068744952313069753140356790048724405279630619753958947860374259141913395427650003137919729668296530699554713427111146355946141194207223764648358048725234567920819274560040537720842455124788762166816709651897195533005114487225062082603719030733263971645609332622928153527244452882470487914260433063297837897509906641108639840311284308285616180880787149086028047169434085650827325558116618740211204793535233721197460513714847371522771358622334627441261601437637574631687887067702146099355003511365814183223976712102031882110507580866098722708487279859424770799421363420092859421366040987526274308106504881132519010096606279446179419082047972185046347085487789908324113447733679440481566468179347305755266307839900970323008817206709290331696907833132682525414962641536223805283805532187316793284005265217862538519182162982894203040275073574789888283389940354732891258423683964442349547526173169130664791802946582471942946076209909676186376247667029736756521300925579179825126837994457755880438783414987734565817757687919333200454185502182672619879266225409974556823367402184412034889733762489527888542236081639899769315206092621745773280790536753673755301160831984465809757546456739267882328060889157301175981107724311311571782328083607722618254894556863781389712357398160187086561020554892074492855275053890451388451529758025550197375875500781064726230475677729801641529356637862578119331153242812998852602835782019489767869518037696102880336078856449401573483386734945198901788674406447888751874313288346170258476487332970831975180433064191816439701420820490750389027853784092945852842908915498124980550206434759529215180985576146579542320550588677693884676072350113030286687855372556246210701293583664733104017662907978786820348172489202199989030716490323508363759748609351180817377902417104737474139946698193584062220286105611916248793177681221075129021641295849526342062072645741240285811884856131675044700563419611779826451809205487863653539901536666790589808559398508419463161513680031018775334772763405511145734562445589395903290409791016726008538598227694335808588134039738416537795196572846890770307866047398613492024891379514606276954406047555549869184862655318742665824121097091593866940999771338200355891084959005334559085220340765045086501018142461619041115577724)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2347403937116210759795708218471,2535586537500866821995699326144,2535603463051736517227176217945,1017785366259543738484093783423574178015738270973578590,9724273822131061032627258475224028600649829841,69999299758630122626323193185750377230725469427201003806218598974056150790759504622139488606507421156,2476057808966458970881913736677,358762380116329729073862038873048185734752323811171709443801796078,85080896363007256885965077529060888048,936317751797124098836425687189001480963974998794628655517974975233279545646087680254821811152927826300409,1756531641255885301063252012997728817795861918403927100419864546184896566623391231]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 41775931513704157617964588898958124674485556029000712721618572016072549588281552620700330603811456033620574649006387101555818211171285196358320361684840079402645240075351963929227349488726467956360677154990218777819009307612262253167478742422271791932830468422105429987298854930063037796883745150435635277662998789118513312501342918069302278995249720350637946071229456884074182688709856162502996270165929640872594359242205423754065894077330814898786656609304608087673731939277722511332786569576350851590305852532833858560925295372248670697540631806096112600794997622588349267256056279717992219631701545559923974483285523150341407086230303441083631499264251400210321818617198954476677392573035726253537394656216363943845678995855737463697335726977453082490013863037462485734359451787384586565512611214617969425788895924814210369809544542997514518999058183439359222756848823225850870029712261849481252228218333492463331206387896766722479811222035377179230989067232431740451478301372646636028507409841508602782398630107886908151135185594309205047374318048249843797153108910326359788096481523816870111220692506135473902390550416923450630066242051674113848367388366157704277413907672672527255119489900618755126080640436721704025085670187911715337554659694107464367880971441334278249257914454734344837362759434362707896884488776820038850016807308718575435169941467157231748080183298056848257811221510542373254879320357466760441075319553833611335461347219094100427507635470996283272221771997855013939287539674645359535611109365454058543790842616168609278238902146598623711708822103350674427825999635358394462533174193496834290430553269663594300224550008611363673549400208635696286152618366752537423284651779173040848102168267617434397063398638905398461276709294691091746943008155206993080675401633542824841531656053818944375823317581946415643145947705462602740371584042850116428833181411720814112156414773235884161049750007391154483739921041100097119671561094682519927200329968564799298207485233608395487948260736450142873825478270907623254844584475090328974387160829216587540717786164600354381593586549121644833755491717865842388254024567932241686243383907948262893934392067696729182367552536780324839608340728870419849437881011516831093439520515822412413124688643404399424586426084372551277365765311896065847740388163886219416433195594275731978652915343225002287603654510854663246542791928236783700118513762749261809244367689989251972933748716337642056631824527257858170120050765646273220528319155927504242768540531681489387580763329253576625448181295429859049224149758182371536589553150760033914838969481814269096753518311268830786361283444134668095367767875608490550909796076939568436401675102792626427089955005491984443228575102240831125358619521464886543794928276619287132260686507933155340521841677804024180620375373566751415932)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20771346656669768707947436964793909,6277850113386318337113192596017867712261692681639336791711,358762380116329726881341946711722087345818946816214749511221694239,9724273798204875751075762231465228257329074129,25475964284228668315065507451949010,2297889961289020529775912374228,67600115774685823802200672611229626131037276786682,141415537764008206803251993633529557178327644000255]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 72220445972782905944454780465250668700509548042124214086407509241072923641727150772282720052724123675866639731773476345586149452194286547632912945342773472411515929898752287642786358713139389617408332594608447391327019127914268985283522736378698136431603071861896415677377397257090437586309262931545650533907051502088224074179232494309071320260690678967726608603720792964406273918859888408379055978920354207472187898257192033636775432606209987097610612770296527387646732350669263674120452063019905929824479134406322085576650136334137982255178961699458644012466359890277520017673199354628579181797821856071900705876899194505012822183055482435410882392977850847146955698800594064905589357486224982465253748801625798327488334972462175104757298720340478662168362919904360639097176037079570052416954011905650843245997903339824490015696331953977879181256947738100165427032540916734348308015758204538573423191697837903982993804466524212199053752587072818736684203164129518172927456777539713425721111543635349054361607572034492091601879598021450327931591013495166569555568002504781094947267337909838045570024180749588133666549082333152763700540035643150889197878730514149022979161120118560945653630212333599733246549824599067587936288593848158513703571378848598245641012573393588461138484243052532848504523960608943332357969457504195058730869058055818950669636104046055007460125140405226531027792463820182127443072347341702630322441808831785176014441342190947444636142250035305532696081062152832443338447127861554988099569806630328258939473383187540659373320270112250897309441135266179443396098671977811541464773682574379427863920212801885557956359866873352665088844457471921584396700352842672881176990905056887781291374173468585061501000145308770295421499049594454111284373322087759958990935331634270170218676149096156751624565101841401903115498726993423786345282070926111232238246572384674899282288122218688006962049942322961778591182130486757827970109761765198604891257997069909062111301715012431007726826120721418800587378862532606312385880453970416116878779626834500106509604723459205840037878419394988634322696502132370624010906282665663970337225655108571474787135694575743211680427248123356403878055945636278519174101339230005781926479407603396186012376600441057927330576341784871644329747067916798062135648030149853661741055895789714527184094149100613282061767344061853854559424506777086540907442928620132636239223131353049899343089884473489265956609354031332763093865369775543322704550246206743408485299824138122927649786171396417670163358608623860173868475192629277469217284771337762307168618002579297590035631076119101570544062358236854218275969669106250397810607519806226471382114944118109676826882665594483888656408333406155352357806664050218783727424413011833667221403584)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [140248969642571181581739013107149131949,1187045141382431121957490506770655866704206,25962752060549764298607204380889428,25962752060549764298613802255962495,79661250954894342396231285724652056823606694302135,19797493813925832399701285155525050,79661251150917590480576698177660289691085060362717,79661250954894342396231285724061562832866635600365,302259497341679523966439918,302259201455001486794641903,1125506074074342024698820492091578213396343333621518833,124344045098101407355243527963063536759981326058381583661602894854640556855299237785555455]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 70273804856457207193050992957644033468540905841500778879923769249771166464615181065835831660480931003107292921437576347696839181429695710681085231117367866189602288112037599542657417072246512500155413855853658784656608759208608689460760287764953525712094320955624462463922588017296750949506069946471330765139764061054165718456907319858216077867038294375235138954575122392464241445864303528796731296921409966171733349129525164775361472294436146321690208591073485417862835205113338497094070900346686913954479481926330846360212541509470511094845438456561693426534802214512175134545395636846706356677685825745623951162570487780390757312835934547657250001295965615212411853957423306338416261917494952022214350266399896413194115808827660884745466563896684771170428518115396875919202409504657515690672338797785107981905599837230193549836120695897180799071072835759656926665891775419253019049725132463270217256195076574899029845329063549411154748155668100349884814065986644116688502621409249774711159784784154753585926535908679913440483926117696981879009349679954165854787606218542817284546514303897368985037068666129026688092205379754026503681428828978223317256535911452197924225753939690711038406694857679395085920989693044573697109869058291416155502593755522105879070788630476859098186728736382719564183510802163358563076215969119452070968688545029925611689719702211484037727085050192265511090766127430812106492077501226271932325078291241175668498959671921135361299310131451176636030810541442817727851895132385985143216082421008270431195791840730758031460238311883790936866187900929544693981963552710177014338128268480655956625172597951859597466431989049021113033553507902938207560775560246754887086122268145900868118581188947784871640644184742283749817032127611952964916741679623101640232690009425071934357839371768530390812068291420325215802830084861404754472724188231464726897262100904409172949231910269046278993960626102744292948716856685423518285768944798106102238698051414116460769745489675151003246115090560010797042813584194514610250321251129077939557698649730674795468914744755448149382115424985536645877243289073068861136266790566803318411554671182755929966277001516384729600475081124620239791793003427165788461937188877982521312125699255205205545255363067512903257897664302198669894614812251324937946554514008295336384453782063696201943551497112767477963093922956924580553317733863181756463048628575790117045989497855294641696513881352545780164370861320820600970791829726386757495342518271693106281604039282802145486576076553339299172109930518099737830556102968898840439193334083373040365901853494557874686386868351858987596825150158030716224791915141249846205735862300163538310350859999495297920985396297977626146492196444435564536895383068986680738788605173896132193423059643816367241861981147629)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [9724273798204875780789951870612983744245453362,139949308749822101061003533833106374730795984704063,1020149643147435606572920230465,31073919300012798323253779356963394,3367464096582533139582367191619,302259201454988291581366852,2476107378319264084638681158213,6277754320356287388697272879244266337411827594301514109511,1328587322901396548891771162440377717641861,6130712573031000506268172970578926144977166191146893759147,24076135775543075967565672959531182247202678244225764775722030585032397513,6130712573762063660590314885310104615912980312926645572361,79661250954894342396231285725537500517145930290122,5345976056401874558238119466300237449105238091522059981793,3783299521305050661869971297253,1897363770564616020377433298551413248778975319297419866427608576275968637377893357,28272936868523257775756866413306286596357120934474318217764293330011608063]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1084158387061540978501884873015114797276321582982089169504337427472634327215351797159570048522708805624191944922773188791581906781382930478001879789151355446029584271486178374020352547776095522860135565241076284478812023901372385577988257852015057517857727756688702933450067581205019705936276629454773435656293485568135651323284198214630107676358650329204070315453172862441941345010214281989557676071812335451677375182243851177326424917949395638979314484667762206808234071059975092834485574469004205888026503489416566535323763304625269756635074963267697808954854702636006463097016776064891193495714087940574836431656214882098166849570332200996664520019022367587890825539998702607819589754984638506408448575095041177336905456765138501937731263820940409208873434052292648873885628044149069884096402079992914903855608046002569362386972203063576202879819774121437668735885738197709740298409053125566871178243889758721880966341876605775444678024776937091427568185401450933768854424438220188025727599700934125778864113355927746510895509144773209400979928748617030664730168994253722431546774472691169024028920598631875617510203435637317030804111356117053167170375313324661673787981068592274087767884326724842045479238003770507840442021471298073392497230251263532296728626686408387483275436330679787317110169070435583991879780139113285970931818510438091090300529275912367293276888961559471984509931971536910502922984483530632094462194720390905652805307921024350322115124577199305677037680762191804050613992578538974692683185882014389992890087331396368332184788087459082801683923017024724439632312120473363645593236046690658505063567282261421691757101901407724556657981300496090725907069931908474446733971430582556757897431810097544844910167927632729147615436806471785632997276735466110246742856061701011838856222007413560564193069750995711650789321574497960468873347422970155378586619695465205762656652954842140852802382137316079462835953674175616597019282208090034668018418110363321102577997818083011005365047208045964591881673955903186329445218524246621076143458491017985857843703603985462568134844163200258321795094958280975215512839068248161704220403954435729836594395096781379724847567645500196495883347876685859238841923917193738014959369769936945057222537087595529573642857050891501892717859908484030434150201605179175936404549134531262714030490624264179893645352454131555773802510521740507189385333765230084530153262138470302352072660635774191714594769270404636162446358095687706343938148027152309003353987700750793232300836154159784475220722575290431881650013816888644330560975870822035691384863002153091483919740511290261865713902639084068110610200093015403179944342556406889820260385942861832749168677565019375331851188342912446003589176146834324987580692793513907725980543812561210311094908193478284048)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3109852876785516261933929288722,255105043147304845867701342,85080896363065286210822361660052198497,85080896363033853696772495933120107853,3169280050826692272139925968208,1187045141382431125584710921705683805984081,9724273798204875751075762822139417952426841432,2535603466741049270196113429850,79661250954894342152812656293111703765754575771083,358762380116329726881341930378168799589969071966440329468957349325,51628230647876464476327434788228462156109678095151961067148762,18778556076390971846002538734449151002207999453,159653994883160073809651013814756794786091946051441197099553124903270195109974334849865188,2938981425947687941659790119507790952693209485982952744760577983698418,358762380116329726881341930378168475071415413244475562547993302519,51628230647876464476327434788228462156109678023087764053874173,153833931377721060284396804363777724551629213423103]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 105579125017460042695864681242563041729347689022486859909918570787331084977468836041907537330468938177337617909510809574228938617309576398813589348138356686468730953543158346869390830547723465381926697290037649036387817245915977771901791574083358681718196480738320962579851716893787209655668495322659133107978444433663418534332689513167560474124446257899322074519119324629378109032359478960053376577888648310197289096521534407916214802596658226352664068402758526002253967911372402942392473531580401055423474232789629234625505177015171745332553343190371702151076329808977346825792622382654503566203110223732239522834747275683579672349566900925674436509610170609056623951188771374632975344620204134389292408125901991093588417956787262708290832287144411893607311010493412796904339940987151364745536689995235103651371028555440887273487980964851257956764939126027421598222900520415013876459898923606807150910693716578168814736289409002114200304056244764317373937907269511054386210249274378597918310611559542112189303391385873388353392192502218398669990199713711070471945888884891637296295570843176780385861170010835591264820602774529582366728142095420520346188995175157908393560738783696504947291837820316770506667415884652328309455030721701729885086036091985375418154023234466575138329422946990673326367536563130915810203937628192545986087546894558799615964437492598932203234244516652457491502558277030053387099345211960049103838162503271141648986585392945334948399918070016085600990459520799307571179603444510000681346421282128765568552949595458687923685209287741611973752041048029893008193984501874179779382622459904096771157172572837553958820199312526900829228622256071269877795732738085692486294375530272840018749357442132279359755205680839572104677099237155755271390606489759633704480875018372440138901796462607925030471070357544578147405542048688328820252865598634406535783812963944079157884406289816069349785604252318942176918098479319164814932803308428181678436293384664385660738474703900218004954213152149067603558988376470412931765571552388335131345525201809514308029804843412866633589854954539873319128208234422243086864778551008612327772226512523725189697687327042140400897722059073707230090920028514044552858434018339282584618093153174217809183409872482498049933774973057972795951908124161721526709316824141858074281900778609329461304369784836612652000160245653460902043323834995306062592558264734286530054048303653178718403916444327168220137813080357101173665786954662649202822796641755508376048825045104913188363963353446123932310704556274306106338961260050090940669313291914334476813284601930077146496454660999579361937348261668838137335297020889593771798444496284991643827227924356866276956595123637581464910034015144233371701786104453842520346398393727849966061089178252891456617572496306251895261772588835404)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [226180500427408737262654174677269364469977363044461284289729719116598768228109,93911204472308717370337826265728767168383779002173,25962752079892577358398074037131070,79661250954894342152812656292521209775013443327978,79661250954894342152812656292521209775012638021630,33588868769854905876372535221311487]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1746439761878306767111709991533661945950391857852095386636467154265317017351095149583966849010649839357542958561849010669253338879600544248482399972637959933000600226181983766268054350513060316994356599887193750428262246161050587442029859005948631798086220494482942886522178721294326428956775673399280383895824215092302829599907975726089246747326192232732870828064936829814507886297886348369040829847792077312187582420963982370994486645501790031162438847938069817924608566018921454766627277520768689788138410282780148590296068414901201249428706996184833775569956884575758625202872213914455309516262123342866997512724371512377393161471813047944399599388098980956242104293146033778714638758209859141117523171942679422277680520357353524230212721824254046465979854772937508758172175264730868271931716399493713035100215487686671422034070654967968485784258133416995046937691347814845674742280827587258632093031562014053240165971759813989226288221758976942029487885721730891201485706440678189764874601809891439266507134304402426106109716574959617963739071982481090275774107657977132253626670464206436845979096081825664245827514427466771953395876884867145422689606833468657675469199155132847015904922594433633560884887265090732610937449524789363689453795564804796711014404949002589250612522998866226613901136585362281680180826097281112124622454565699173341630693799498965352566734077925638743576731049047249896703997424134574351889085568953702921218626071318378099978495537041823547263406421364526953571014577353100620606124017566078704128103554212712532598432368933399863011965546767923351421027133574831972250204506972177161036617077616114706122001192217100509613437070403352164829473006162409667029120990778859723817209898596538339440117165746425239372951798553413671569963066952208527726759771573175118598568362288146928575172916892232227398795609576458649678530964150924075062645870102873735156657244925728001253291123083430026032724703515991115579241691979888158650454857732925466813655824461458681982872143993805907048475435637313318653229301542578868852299055571898051839728350781136044578712991501667274465464875212320917652878662507406027482888302548180905429281559092452676444633621489841697390944879451845688481745832616595264901292111340703896534168312465182911749884709324666516872347602241720643198070463102889709748348395629668054421934260525679733234784026503299239725768066914629501425403085390450962708462012150000134517606474909119755168343066755986230051820084446299485967946131505372588318556884829372414559725630998038124386211668009409983774604918680956715969901880141639835934014859424795739288241766762190743320499514485704072662838628598528108902764372363914922765751819478071839415650521686463756097767931089715105203011135405418399763971677986979584733)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [103893621094,144902971360160049067076477877276825959,25152396545896978382392518183147880,144902971360160048624120386741156632937,144902971360160049804946240825658890602,302253149427737035877079410,652584969115943132234610010038757907190825387761260928,79661250954894342396201559445459565032044525181319,79661251150897651979312211989978271659471605258670,11463770077186122725874943460106894358971603387,139217755229566707834622329799855605264020390468035,373573328747767815725291422274466108099298546415876576229093988812,9724273798204875721349483629647641792815749586,3109852876785516261934466259411,139217755229566707834622329799855605264020390468059,43794235973770736778657043522796289753045667992003007319300583,93911204472333308169617266589736741559092634376685,51628230647889618035790130545893825328718956339768741415803388,255111390304651391041231358,28558900489821163078034899139025407]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 87547203920742591568067118825679424942231258843924017298717483417134438592631868414396517622623008464441821750239663578148869057829954132217836113403865072381849874555187246160126702804463647780582922964557136035791440473547172143279045082120006489894919109452417581611353889339809773856312721074402304679371198083318237624536023455955276878969173230338643361916898220777644836040078039823309901049074146017773616304732877301773478736675601562899521115416874566067809928082757237765901863235795287628263302576648177507385955302223458367991117171393710752134325289935825053385511926005810279203071307631633133947565639536752747770407471748295564021440494394933696261453158653251747743517650384309224140813636703931521625277989232346831640614671906628213295586843748052974001793776028670864356475856381564730184459436112233707945139564443271749265077455157522774788753467015078090225865932630622784907311328673933026106365967060243836432960541256286552295303243182881855172297984902083704609861716582094548635725515586653559471532351902085930481563212325077253646698304349239142062884865049170501535080756780354167155797341248388926775945037283782458292844282614657650910486071077800424350975790487502142131096910835761592381368683538943401293148413881941152912925782486932319108265822700483168347312467493776412836983030817958511470177087496950931159695132268295424098089171348476146077309728046592229770945905455680481341362341888424580115192598328584715097892665243514059652423364951084520797725289417109086314434438675219456333925726719947778536303670024234948108992728369518628481829042667793674343583027094491779981657708223902444992869716577319357153197578765007443960044886010526238773943084416680548775357870782431322171283562040346768856747314334102159349656100363633456316730951679324254480911700900537721691212144030427327382762851774414706764462927584467536483574886380555295654272396092496516207581394243573727912941550033656903123079529658120993668045557634601646845094524545044207952637345673054408953792218934997626146245462972707679624423850489951188392979428435767086788595665806141947693691974634321594812619378669051756455054447324139065408635095040679028082159785750454117107652692446813490841015802530579806860204648390569906289470720419261579035639797299148238316234155462421526178829045384786227920410652611762224210319503225202516477965235114135892074683482199895501559689540459004763906310953099285655875635946297331182260851820105141352894175682833663345766349489201174802431997286123673365072829518876914832055198520602891551852814341895156105523612252330816380087160742212402474497792961034382896714435410063393237294193195040372290108647591385101259832282373374791389247207470003154648460464205766803784646502148189854477888042561992559236109671888906138221478452884806854461768610094460)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [626981030575359272262087902007531177154243294679484111584052042244,2069061693850666017905941733582893977885261,652584967822494452245069216712126261546638927874415210,286549955481165002611776115,222464045981689858835765924,197231704273248877121020893916137235205208540221812161799716313422956153723565,222468621639003626236435119,652584967822494448920944393372251289286520251796609821,1399385995750259121810020506168169254017841,1881891320660922889298553232187,79661250954894341909334597274990927488512873651134,144902971360160048624282562514209659839,1187045141382431125584563347753094129572800,8631667471124508544723131401303922039895727721246297611201,1125506074074342024698820492087951436009559247480085442,1125506074074342024698820492091578213234213747036183491,9367265330740135196739126794376076504268732753836097067972,16949753396024656018686685526224457520900922311,1187045141382431118330122752147207236803528,7552790610354922788438855743336141947144672228789013371849,1187045141382431118328794388397924358740938,1187045141382431120748564687200018431400907,1187045141382431120748564687164834059312076,1187045141382431120748564687156030450097101,1125506074074342024698820492091578213522444123187895246,1187045141382431118328794316327135644408783,1101560831248312511286971270267499506195502551243086800,1101560831248312511286971270267499506195502559833021393,898026267227061647286253256178683346979687442682928082,898026267227061647286253256178683346979687440803322835,8631667471124508544723131401303922039895727721259182513108,9367265330740135196739126794376076504564132875994456316885,957889374292135430815876186926744808528264024055274455,957889374292135430815876186926744808528246431869230041,957889374292135430815876186926744808420160040812338139,850135781575002620462554911586286569239610217758088156,850135781575002620462554911580233823520094845472758749,957889374292135430815876186926744808528264028350241759,1187045141382431118330122752116411784420320,1187045141382431118330122752116420374354913,7699910182278048118841922077588656160627483368924531055586,2069061693850666017905941733582893977885669,138852379820233982105081327830830756022230849608680,114737602804274083954710608850381620753523025042410,1017752481357209214345499196928357112140949129834453995,1143465006193864159758194188766609425462292110996593644,2069061693850666017905941931776461954276335,2069061693850666017905941733571889197931506,921971510053091160698102428477912388408158636112534515,7552790610354922788438855094229709988091237367085037181940,1143465006193864159758194178859462629066469587236609014,2069061693850666017905941733571896177253369,358762380116329729073728190845714360634344325981851181540564720634,5345976056401874558236790238284651540332621907312652508157,43794235854044156291872804837256127745625461704178332569885695]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 163823559226943664675160095481482522991501068411646713446973386306939970683916091564773513802842837200881894111383571860920987826532643756922575028725107005874952914614573140732887093478542663303304523163110439488651850409245884052764418701757104395350984371890129730521061988566124029833432587386634715085223299700325610902365277136307520484997036020434203473097502335732061137966777362562181172432036637511581728759817139518951435661151708685256183480856847555587350831054578235226357470615467011836003422345316678405389181754173781020088773347497837776491587189927458962749372843897769836482930797646591974169527954697475831921818022415704133070563371868580322491400526490547102974959861507387904718447401017124164619931699830452277709911889044905013381230530013358677759771135789682198653245137900674810234820486099530635091379268310649737742998789640489651117268803361157350109999896545467492484655913946484469737806282732814137491768837010605597837431628543353560479035720101656481018170096134200785059479662170692751693059849162467712895748114755988771753035759165749909765038925595832794677577162321642812179485923960113261382476730148970013128514159422861302565763539561751414631402262497914263613736454239871604954801419817670074214452500132683726362693538014452864477083059270828440675762917167657782221956352102145838223176632915953248889542364194428594645844127602358968988643957251012148655721975898000471422754704195335960147599361145664986792036201171818074845831408592212967540874148693246031973993762134333068045888244437026056961709358568749644102296330831241302400444982200458610329143961808589733090197220268567075451421652993319953366571686678316640943896863490291128830294793305781339260087989004775338883149916256961737848488488511775576523477570155756020942060921722654597280383066231927484276622225664999783249684981970779036970648890125197821389077111300199635371825546871818037204104996773390370840302566443851101239147737252682890616250943636826323161502387913389457211605445833393380571723748766990725345835787014513561837434758962446217560629620501516090312477973624023688278213021970347774285880113805148639914102946347107434333483633175429981556516687707872188820180979461647834519597093998887972783001513128806084782492247316141225726055208245756155922663558126145946652954888472714514084536533997372640106009649461311940876240389460541651410265215991032906241682423012267390213097344511053104467169287892935472154489095303516785463922637047353195105777446689548315047168246868077343895531858114250008212129130300613095772677793233172346336782049021711883002899713619411436623000789952642965129775710610727604562695505736348843840181293794228916386846114980708910655224656314617353569218135942905350357206180218520919191848043846498394130061432604044131894261549612051621034710653176302819111959254620660977063964318859425706875288217631145492922642317260748665360037421148775975559022359924322097824058509905073928239486078958977601249084)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [7847029754201173449243657723303893471463538913647918636033,16949753396024656018686685526080296152799828996,75732301311761318609440529295852202288644816423894727902813192,16949753396024656018686685526080326939662277642,79661251178120241332927852226027149384342861437963,79661251178120241332927852226027257483928057863180,51427363392359438109462494407779300881778055979531089403108365,79661250954894342396201559443983267050991431638030,7699910182278048118841256408697460162615761091281602665487,7847029754201173449243658129160086067907698725776486489105,28272923388549924249476826387462568726734658766095950451355514618533305362,7699910182278627943678217094472673837149678971677211286548,16949753396024656018686685526224457520900922390,9318282345944576338047918353004813454068991982651747261466,6277754320356376722346495899377202450220767467938568395803,63077664213221770189553025659606330719205817830853630541618204,79661251178120241332927852226027257483930205346845,358762380116329726880895850126023923436629940609233389079912963105,7847029754201173449243657723303893470578077188113692548131,41525220035051736757783141829029810647318056221995140057481249117621378085,5082371239718805863679752409399811992234929346298704931250494151515174,28272492026112241165956415400331830746459737161545913127328837612398894119,7847029754201173449243657723303893471463376784062138997801,652584967822494448920944294309241966891006083623476267,43794235854044156381070339120071698267377173328455419516869677,7847029754201173449247646462234091124640225874841940450350,309516149943092677814508592,459633710783563,255111390304658013076282444,255111390304693197448371277,255111389980398839905606734,295005647204031198442183759,295005646843743228252544080,137390878182903079186867735849842067429380657699922,137390878182903079186867735849841779196797161233491,1143465006193864159758194178859462333666362828751035476,921971510053091160698102428477908108709483739140250709,302259497341730125392993366,302259497017435767850228823,229723652692652838015032408,137390878182903079186867729805212951339628929932378,137390878182903079186867735849842067427173312945243,921971510053091160698102428477908108709483737260907613,1143465006193864159758194178859462629066484987110284382,939930442172613295756989307702326680006800173278518368,939930442172613295756989307702326680006817765464562786,939930442172613295756989307702326680006817768954322019,114737602804274083954710608850381674805514109312104,227305210343163282484255849,287755486162934430027799658,1143465006193864159758194178853417704442118520540421228,2159222542708020990246105668717,302253149427737036414409839,1862084283279614344994307595376,186196270744732635642616945,137390878182903079186867723759845947474737655372916,309516150195402008818048117,222464194402411537434565750,79661250954894341909334597273514791643649877662839,34681896691124915362936,1065642967009268241169197462293807975245785068630629497,1065642967009268241169197462293807975245785060040694906,1065642967009268241169197462293807975047584894994537595,8337428327278257883918328772041537820776673093886669675644,20284499473737733784302026583891069,7699910182279965988390129337648037563924366655372020079743,9367265330740135196739126713216721484089977695937395350657,7699910182278048118841256408697460162615905217468552895618,124237363446924952923034560263185538803011131726979,9724273798204875731268721603205465610155646087,19229883526801686524840742319316104,372364058473490014717533321,273247490847768357578890378,222460947144871453495024779,1125507901263942126399476724375735099529678808874409101,939930442172613295756989307702326680006824363071298702,7699910182278048118845245147578118449866912935818881326224,295005647204031198442183825,9220190658707746436356277731853691129021671887642349722772,3109936301521596900923434523797,7699910182278048118845245147578118449866858888221548272790,7577334486812040804371894837550141113957503066529774623895,2535552683002224381966991678616,2535513995014723259655119068313,5345976056401874525567023503078816144026864827863669857434,3070237592653150582284733635739,19391231570947150864254851308313756,43794235854044156381070339119828309352133353283368054112050339,506859197890785505139843898833704178352364010122957939167380364453,11419255707056040893391670814019452604722699430,652584967822494448921106761607152085989863280423656620,20771386279226051804830932150017199,939930442172613295756989307702326680006817766001532080,884016476150961,892812569173170,59326026065709973920947,108191341748,103893359797,864225266850999,58293620997097221676216,4090301396164705704361229638842,4169529558678970041954773589180,2089865250359739633682572074174,652584967822494452909683224508106873861140660483972288,79661250954894342396201559443983321089788913573059,17119809669263730702979816680807620,9220259501280871271207337203921756232618729264028591250630,10200942904971178735686067495887423037975471101780605983945,220754402757996257892887227476828003733664499497778998370848647022106899307726,5345976056401874525563700432920967412190914105829179186402,144902971360160048624120408738368511487]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2380063856383606139052956664342461902087596207649025665571693536262719720871768205023741680069296758751517668973569452023983890156658961953779882956717550567945899019532325687432797174791568992801061373346919704288045579204798764048970984256965440435019631257387725281935967280081787672073369060995519194181077441788789309625367611802816069677693938487673755928698862900226322627045520855151665141178209411697223657271711620527778369004869249813760365986086689293386893207963677940799681829276240615562416334642465594238206052975007866008384148725918901929319336893962767976496905112408178974065624338134760859531515396510539803548607533041639356004865277963330895785701589363963636392292564348117604997615979151488141586432741406193837952125552335188889891603962296803064754199675968909194461648616178676545426139785080782702761923730711136194638728825513179435283009029031675331786746847550237551212651369584786050162060462351640471938533659721194233376644442350519712751777969011613272384308076075602409855859427384042652557318854872422916227703486042801568191444584173183787758700563426185870739054612110807180947594089068430398900086923306859154111422218786966493497139361621728995390217488308213692908613630408278614540348386616058444518588533918957258042532474677871618525718516582305554683263659767444284623169530140556171923189206237987754993351067944282942439090189034211700465437842228209242557892116555355179331443267643272849585513171845463281228238977106833412390658433520237667702803208443184266919184872784681986830404859524371641788918052968277294770813674990753883513250781424180656698999308014730295951278835181166545457447234555279592706758977536938984520710594435233771335061115915967904820766141402181292527288669266689303244071920434426544496245250563817833771572924067043150949180485273427516716746474842625777189911967253601977592649483927700463474461456615964296295457755349016318224799789882341203398506401896901293894190354873409140074805666710510956038768661269781238696344764858573372431372765745683345109955180084390143697111770354784770747936198294463186414403344241503151000026407525850537200208962154488423183801352534981652734050286589219459327886246781723153724260259896821831085539340500015646480423714247768821663684391178554831198655540226057844946425310978672723154027778496953783169917252108125281815943532493716634822658906592572704490957276844873158785748407998616788198395837486367889039009359112375566544400481987460066599105504185883975435181666495934343311425871974073900137376876092276053160725393505672064220399078090166962099998892387780087700140184380323241247593183281426119675391378170838689777331730866500715854662329829525011368969968441205478290187771024485855433611187380701649194627674706353322003375844406625616569096905847069406164701861465839057462843331904563599401743967544081502742265950328644737327593631323092855505976357559247132402884118021852749449197043142928154521886655686093344160901843676107519963341958188123752729149235148478368815615951580995321102949379004084319531670617408593520755783568458140199959266175437464828737078824923134064500855611780498638181570273319184866728005320732001460358357679963664122534709661904763810667330737537761414443846686800740824831566747906033836040790028265208552665028132162202442699579563795869)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1146458161547117848934188418783130066080436908467346944,5345976056401874558236125380818592703519520563720761564675,16949753396024656018686685526080326939662278148,618759935712632637044065559551633262536624390965755672579378437651,5136228602472313210612774726831516082709284401524670242759304922717719,280504145485134002467266073,2089865250360172065007364169243,20284727257123847419544352668966428,255113603553575312533642781,9342745402086280975005393160683249895149031238753682644511,51427363392359437039026724878633908646560808365044127457271332,2938981417912973137578826209161854186527635707567138930187067496259120,1393954771863937306192054685680561054309941,42075984711465242788494940754110607626918544115312909721237627780698398275,5345976071747686460594683811321883366330195332225689378374,652584967822494448920944294309241966891006083623476829,618753507788747242587047069688410305348313053546746497962840350382,34157469497271952342087266733907660,766327431683899323521488585501022771284651615844228821,79661250954894342396201565491712228846828891594472,9724273798204875721349482153493784729528229648,17120176130950677004464697103572854,9724273798204875780786323174314381245066174391,358762381587636202727095186894194091528501536231166703801126019043,9724273798204875721349482153493775931556159476,652584969695762507396406211729570308947222395289001983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 6419877740673133161841688916626847437053909773535839065033983899941993194996538656649144291796823426769928343334858321541242558011097497573448181832311388156715536600743688774521882881011776021276324497191585572126388329524251556706711815918577496327721540011526031861741044262011300982145199411801185361485831498483161751078028109907929975406220618443536126600823027267103777093841908224743688145091221437391117166872320326302633469238165013520732064709799554893017709070322133719703718327424868611664133973903742721778971510355600762189339771013132206421584374612824105292358607136079752056696605655802604266325126171976085677451013711782516473112958459748579592144509303045199271732876879297631621213981819188162559171602904474394750058253202239042071207005668469066993776144323561994880087657290156098125766682457731117094607128027770096127113881327728674999175174654525844948073091493863022702861619319565236183666756525870913667140381130841726413085260300010413056010746549925048804451335289190141848597814289444974294720612508292113559024724446964453729942060167185868148255166590119305595406137806595496511591883333792801712762535204581094493862557411439002648585648201754751405474782157720035030938045188268787329620582898288473036403635239003981192640184056894594380833914954746198141899620679959245715465817816287938847056434122658257770548994433764994265517853711165492151999022253506840387236412023268267068661634053551592799046480017355280964318701129466009139241943308760214726364028731185176298342227257303805555500000250324675843739961174963571861921132597277022331617467629243730963220709064568748362197494094700091223875105484406783268797110995544157856063705564760486750584265839755049663753863342545281128553435296046916993584425385042310021758218094606234113883863584095382092989947978164869888909705298484428817894616975382072776395568267062472696890969838296988248376003922009656380134069701633137181939033908597981128242418263482778725549830820323079921365911331772493419609718761208468591266140478502421375358251915545490559454951999736874920548834728077144078862144935841685214253758946986680006548695534114645534575975748326951187464203854828584195415234032073332454725635252742091098293588099860143395707461719241583736703907339282421098893872080336678979431374260625690269968404113664981528355862958003909045956222809859807531891488890012110641257550398804587979324362488486043106738595296111388294792777952367032141002444953816524231740568381000608781064854807743141906684030462246715037134459850679325815738126379145223055800206240555727481030851600274617702329969613937424248981866459728483590793853329138578198890493376956696188079032427576067792755679875152010342685789929770515817359902282557041721604073233135232489593144367248038996702584821238193535462160750912123314629320822125479403324701632389609749733864838467741968604878291667864554104553051056133997121736046605232809012479122764390741907708741546830295438)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1187045141382431118328794208190158194270222,76535770333890813747211511671250779374821790824593183258632225,5345976056401874525567023503078816144026864827863401422882,9342745402086280975005393160683249895591699051125475827798,652584967822494452909683174965115203452502674087272541,1236252822144728524229109721518954005418385432525070430,255110504194207395062177953,1125506074074342024698820492081905773641609793911054638,939930442172613295756989307702326680006811170005508400,1187045141382431125584267965614545269875120,957889374292336878643816879759507611044326839837188529,62475062446624648836219342034037610817836641725186687011578298,137390878182903079186867723757484007558195616604625,43794235854044156113390597398456052462665313111015512769225191,137390878182903079186867723757484007560394639860206,137390878182903079186867723759402973353815768490484,35341174500889590674437323498083456680493727726765851912570575520231514619,1393941478285796272231987937834152250794495]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1619056626727540808095333201028843993808298708166108335554656529627762648272997679803195054619409939056574099715933356332746970717221430461827023388164529720604193294476228631814726124797246315783131092726007952590166324091908542291363339988572046768305263430777510488120568565527139211403754644401693088997918967658832299037283665301722362333089230466595343462732638662304735302312553676855816479905712114592595239512547071847705525477223935362565615807065287628905781928932507065822680813097538677756808177446769532409195576064994313808686187304431465124807683105432011866093286259097218357337567511681341483513509152520432307987554479421017900558841894324138276008903345362940771185330377473922924777167608242910204938523610222411092677639308518725395352478560903174757370975290269715668019972075168330920747603023319439922788341654957801830542988399941589355194355780286135093422836917192951507564197635878076501315870828277664668883341011745704803500484221758193308322764829813406131911509474988318653699191719376205571125394731605453536334164562271256206845812996338168431915519720252280588969493506284343530029382999119245904248304914458366937460901735500199904943369050460329651148436676430244696993381583694709544348389988831321698247110443602174449879845998685188114780532515559032420613056380492876300485156539969255887846698215044828572492771733588676446419304649681329245520756943296728439781566928781652832941038727477330086292675222294233956538514618065064561098091706932849889666880760270824966282996586848388200676984883080627577147542977221409253955505008207315409813490037454189236671385935455485884766353687157147495875432097109893467907878072951142126727430870429133422463873598653003621916263542875984295150538973752323850315463780126089827406036877411217757702775026360077751180358642535271339545385939685053304014482034877771929248224022179622942465567967947140414903888498980100005897079347485183336060070128206420919135723314266793265076254549622135697635601544240154395660203797981599227473508480946798610091492509008356764909789942175005030346201855777540916826522489362867839529239132052533425593404292455302927706290885285518726608935098698454498889636931071367743896750462918745573914169783250018109672351352866557226042041804772787638798997808859168933981120311357392145591774603038009380042693535521083141777891250932329328479992672916232265909094297464420390594167261422624311611965686234460983140637222186958759874509255362493373592772250407086375207554381726951394023011389316816689636664358689867954994178307082088293396457039155137055666288880157194816981910583700990238125218096130169900738623938513037170964623540394026482016864794365287328698514844112111375046549878745130223274337448737713547937789926774745668477282318967467259709013674463821015424470172720624402195095410253329918107917341930178692971314865023071320501672632447877958986202177)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5345991045197336325027806537623915752828802440178342748674,766327431684204245102436765293553621107614214932849228,5345976056401874552791607023305738337394007222949942059601,75531434056228944825025009946733350275059993597792677291549336,20284727257123404697686583639728827,9220145758817009866336060784513349631173885606199970161351,144902971360160048624120386738740716433,16771347438429206198063011079330773069693117331,2535567194835038740928753787796,1272170686383772794346396573354051800011606173684786069,91353576607018849570714458253633017871332807730073,652584970543392272768510583934645629512187382497993628,5345976069555434004598994047974609102360267501611305067437,280501930254419549094142906,652584967822494452909683214604586116856245091113559028,215326980047552857805135083754445971502537031581075083912747683994723765117949,14318265462598042487985470770051950863195235327]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 56084382937234064682380776267629023553820618431670229222662323502337993259364733529335955499379303022007566287663837490114025763697225032362402082456017912804743891798833766011267774332838363309712979497250192080311883826091405789355259440203269553120680059948267382246582501667271347615441494663218173528641324966451337197674587299878164959141901928112084067776308237792284717912618303006256124242561465725394696832951408303719947251226949978755866972170156037899198959151804070767302174693651136274267541672445283976347210883999693474585375069487719505627006777951078537630997315823729495900999874253751720453739861948172074421113361869550535848295160010433658174005190706753816439801358828215638643536462824696225858850813544646704565553464265799678643548465152311545466378040924832159105089138784974236173314451758956159820399393556230918150632034730379691242765948437039587073818186949755192582547884398595214993370771558230825580569052730566008097828661390039560826535638506101926578607483470207162549858163929240486153082571750516145874707989183849719374757233212389380095369289619766508129473182149799100161066631474012477605007833545678299758060712481938338807854736626460236042888005377571338132172122223049074791085325734787062706196355442110957448536817716455567081306792932734226300875889963833110046811410141134125340250133764981694741098094014432325170243136716880981300183795023565176591482593978956660666549580955856987371943042464658872467892790323881999677649368384867059981096035124700424970827995939402442031650102858524471382409457478310634953162351909987043343167818423297257218428633876846930850836043299180218362729839426347919729805904952454094808962247430509302631463369195353958750976901076894395159975475633755957256557633960361105536335662549880760825379566588154185750355966839677372350996818401626303687246946808631738534326147185537166441270818902223125995877509563537807832991547475814239280565029656506080353946939575561454739321280208904262593727749784234013026691252529760208645578896082157848399409750193450058125757072619676258509082418828681371587314395206023218389189185189773501430552589583907688381320178794076083355632650717026004921539760442929912509514720458524225816112266109747985925614743885031234150747229419616949910147132908431955597083965347011248080869668496170674679655018572325069027517207736745483539027481149166059080099653028572071388979640966392283559889012366615575315390127614989707563347571057284860228613658911325101967480582747237401754087344952945933303367610184620381238685638310518363965790390776008075189434198113648680865942996459426008960177705955760994852169116947612601008279162631056153611122798782460612630001272396821071540267280627062317237335052454051242261210768862902925493620952885226037949405650732381859031912175313279905255784401397264710648311972477067416)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5068891266385230543788265443628968363456573770013682781940069656618015,692801212868081787903355470913181459741030009081662223684958348325,18733813011907105870008333324202787488742171687,3451261556265045731992517765343014232815847774003164688416810279560270,79661250954894341909294957804520191560676327482492,2052728140238460971659699752415166471267479,5068891266385230447997063048110426560472693215113771850743557609415853,5345976056401874531013535215807525863082079650999306216720,1187045141382431118329384882353465012970893,79661250954894342396201564282786156980044659877344,82963522510926774849384806553139662875671915438216274850538978,1140471850840610470581713032314805831232506094911677951]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 54423931292877647644170069058364889014851640731411616903510924788538416827887712446676428154379564205690219809827127056590697217028564818669710637089669735575832510868323267526278456057097628773671356048206842346138056351614733223937754402532762877746524559601485337494392116077528352898736980298470287956006820145704956360487966447406898089240815839420046996947876445359621804789950566263202272138847500104971819925484293522656978286211399800794842569325014005366739887288876462607688953666542007078350467404891338120699870707810420881237145062340656373177444603915176693389673639423233287279438861468782162974569277122841485190915014325380934970538614026127717891621041624403898835094297223789932771338303841564865721066409702489944024718586184168279685623632333547300835038626139050193498318416646720302919944643140056923546296695701982974111408876612711390152625884838551649195255810345498614522415587433276236160003089320850441124966209095881462581736221242948820968561628630050847654797594033701207899053852279676842838310554986368620719351017016476890844657663836726973348420743536996719108124313694961882804121976754491805139868964821595997225134617511781861455295542448197272237584389068261924418568873861441915224814063117786643015117080353996812931420245746255581741278484592905610305889467971372845980790882104509968397325741527410283283528908292174980755817643902699167186563229192063173937255193517945207164139904170381362504968761804640700110331350186836401856301938357261651356120819026219529251098724473360101657228584942308538603554686355137721219171527594335858374174525401733098612207470168791557458095416483429996546974707696603054904227863147682195710428238959517980757525871471046343361360714818504678285660442668009534610083090331403565415912964402835393249596812429439967947929652033629559535426384675676032577390936628375610719819121425926065491175167576673063216886332032495110161898503039520762095238132588560390890575189311070025521506325432084200128204169547520778531929020135259051021480121158660485499708589288024244522347130602743223766441769227214350364399191467813190581238431694209570222108599929873450765713451005718358006789321709380873501438336382417965454348088700818256884118205019623486661964558776033338019666291487763683365915560293428611603014185865908647034166612198607258223213545685942946954233736648532291014444098726181462991640204376813609254633376517750639572461441854729312672512584856431102636128150125235320633290964009497761451777181755939176275093636195745961405617424434212292598639563221667293799105567921225960973185580117889049698285799186645587380916617271871862962125469620145636261347826377858716472994203036750778183016132863299598454280907741096786966164454862892969356866516876672840228312930763623418128434062477270636840229620739256548497025582329725)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5345976056401874552791607023305738334442402070369800218172,1187045141382431118329384882353465818277651,1187045141382431125584268037718328191412196,37548439107967016426097797159226197741154289399338802068371848737925818359,373648071796827552461812453070347600345631935629343290763505296440492204943359]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 290614875273784401012946620872947463667619914791622766807682201208548126985108505116644181729308353025666200976143169686348914469604667148682905133966075814878568132940198508267090918018151226233161996155036816637994047279442788779202602765833261968283775864484301943371272155710306733087701544162587985566392416069878226570800352311405628961808390505003616840275453246420350092625723658304224584718690807237614792737870303541818268086199703946638707652768630649723392866222020046414470258161543578899254608711579056468354979995624027045648461484814320049711728916885236125911207760095256020133724846084103232964000472555656785557285333895518317165427046255499074162973126777134041979717923092356690341059954164757340006603999784796066388934083141841884028563186421786871322837526294084917950719157197359064798633201907099454842289578136339975184865213252753655480034229249442381248382350396391037416013301043740827449077895061486360465081904321210584555516626793174476391967234599538458218283614078700110157160373287738645822852147941846775431717921049616946044393573501148338354318727928762678405212435014617703942808211930984994914492369879358274214753246537721934610589216127682591934182990513817448905842695983550909168734587348616029670748122456135136181461905739432747389717662355423374561710896326969175083985169861068152718973665479990140084995050583898777775942102410176008530324198321774526131163920732982783032077659830930735157393309228158148593608137213562246247771785055052159281970092168015163548966574248127918259180954519984114221177978871008579641321773067801246811640829931329064058537744725387385225779869320612439992533462115648894523250233474959660045800909989141167807070522840778488910528414929336162253001019593403095863056397064245403796239470840816249331888550301748711178056802651111589868122885023703996764781190999363204780268323066802078532698229949420732066576966851296382711556915886422226029814136283813218040983280552199704542488479351770567081448387929053034543277620848572747748828369009634604110653873541216869946096385279645946238556598100674152229765062830538946328186890544412122941537279452447302106748721146578075530689418244356191481964694863919529776138264727665781186172896889545206887547369242975441171737346734468849179749747367175670669825720777206786526208240725389998882278244368852903265685954981813191921931608911131989849815551456399517834209658762288601026156006782555331440361931010684499315644327833916847662280982872926670944508287630516487465575965462334746246547743036274438251371083727455421921849541543594716894435294712271056864806353725144272058919579294763829846045646717117667585963178503768094801224967075388693056749363385614169150040154203644867265870386956793214853997040811224032249250701436879886948498399985867048769862281507541781340319517)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [144902971360160048624192490521662253118,2198811229291042806251004061867,144902971360160049509798335646306068824,144902971360160048624120386741961943551]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1567952897785470327398605741514101475345293319823706404341759919260842331376347322424085426058975860212621164420176445968132486822619128042238731208896035797378951586030360942870435900619776656263111277115761947149289954698105066259952497953761781291480101071004770752780352689548597840445825891261196994898014403428364098901239136058126178838350429711980487091225701180647899425108768992155219437257164611050715431027894611609692634417374977790489166410303688349672540558732369491999088189344166583267213710985925729293753570463705082681092334003406323547643035682853739226383060837087373394204316594614183552739436968306842423513310682172630105660112348886173758913651265776318052649609286460674776358632127076461108254835230587285932076197851945012737415339196449158492443926412450218344757483808627998256626711574508137521657269910854287339860308753224582478851521112543002899291477887848308911508795604509107682239366759361757151413618603074196470003646769498595262715794216604381054313878065802574943487954156633889698393143955287174953213784186391722392384302653826320100996062264618878263316556989401277467723561362400729996179623183295995191435869483360668754575999995831661776025288965003332434443531914496007411840441402764062238056780994506051036417179698733563060785928732939900485776297429664601228994582001844429543708673713571489392977914792039668676605934639683770888758900954483118471662602335581859192415983057388534383166205180658955944500764839052028999538416893268050474609245156640294075670147710514560128734903495203045406633122839039621056729267443766998597249947584774680702861843391779642854582882663310394507452734245785101237973239506473965502167926748341453447856025037976316004452062766709181170936389278006187924873968588961726286240421667336658955927630982942175085955305391876893251416294338612470012196572952472796550086133988292915619285309818412708534847538440566387942135266816820858494622633100947376022097375785629763990858107811201349784471604804345027404015805152449953363002804332916561269991224764762047139556560429501677077879472143437097312211193224175156988285432653698722762947660829804392821666713275562758067163504611665040016918008349289835737699023973351872360315978852806177809670431780851301126324408369488459469280575596218114110859987436399980168255686428016698842046188856354412710106639775533140643751305265923153688012688100825821735122480293845671466683325444599479517548036479961074824750786399807903362536672606424448045399545418661382203940936233703004427094432129371459559926945032627812611383102932787963586139856597063026753916583431578513444957951697129981715185578261203382453956369752743576585105501444890631917546587240110993061933329892222659637760495000447373546741208684058951636982196525202128205891926165901788540993715964725055068378366525)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [17688350996113287185561570646092531]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 244 s45 27136 (Replay.Compact.unpack 244 27136 6464449758944770451790032362793680012620765310574533390461315540819540981319456433295859194556440425464664647869844285433357270992306085330987414730173473041736946879350402039034184608583232826163956240314029659989316099278755861828795309852085290885304683974179590552233005851426607827329206049470477211792552468227983648372223531781952968363085648259192032790646191910640870693747981171109720576630114534608704243341451573662891164354035787164403276673862653034915428600886451300975863524926622877649461319166886992961232341030316514172919805467670827788411829542115713837140998773051128363204822756641233958058458904003212309713305037755008185429115154455990648091799873842131649752794542795449772640089593640454364642649191350522389508803623023854413075510169228586502340849567933644545483945960318484509333590726503175246509564257749542427832332258739501350524854160525950840384338031178365282006975838298251267095337282626871098280337945432878501580675444202400046735713023573425028190028957594651255943326699476598598562469706637099425687786406990180108292916164353272153743219291683501260512865612194996343742775261053031497327226359505105751019002269770828724556813274174784655005513769989929982778774489119553068253614044504765960986768112084746665647345787377182951581071832373962129463875305983388631614190474)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 424540175788871158876517266987219945751220943249452235231565185024 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27379
  rw [show get s46 27379 = 424540175788871158876517266987219945751220943249452235231565185024 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have bit7 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (424540175788871158876517266987219945751220943249452235231565185024 : Nat).testBit i → i=29 ∨ i=87 ∨ i=108 ∨ i=121 ∨ i=147 ∨ i=148 ∨ i=211 ∨ i=218 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (424540175788871158876517266987219945751220943249452235231565185024 : Nat) < 2^k := lt_of_lt_of_le (show (424540175788871158876517266987219945751220943249452235231565185024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (424540175788871158876517266987219945751220943249452235231565185024 : Nat).testBit i.val → i.val=29 ∨ i.val=87 ∨ i.val=108 ∨ i.val=121 ∨ i.val=147 ∨ i.val=148 ∨ i.val=211 ∨ i.val=218 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
