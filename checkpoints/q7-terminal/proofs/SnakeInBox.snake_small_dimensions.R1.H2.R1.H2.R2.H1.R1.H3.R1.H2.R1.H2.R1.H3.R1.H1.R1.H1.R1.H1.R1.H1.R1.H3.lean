import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [11006414850,41075380228,45370347525,53960282118,45370609671,53961068552,107760998453258,178129742630923,178134037598220,354081671974925,389266044063758,459634788241423,354081671909392,389266043998225,459634788175890,389270339096595,459643378241556,50583172648981,59379802542102,182525104853015,54981756096536,72574479077401,195719781388314,195721928937499,406860377853980,406860377788445,477229121966110,406862525403167,477237712031776,85771840229409,94568470122530,376077810765859,393671070552101,499224186818598,90170423676967,107763146657832,230908448968745,107763146592298,230910596517931,406864673345580,406866820894765,512422084644910,178140481753135,195734815412272,230919187501105,230921334984754,442057099481139,459649822462004,477242008506421,512426380595254,477242008440887,512426380529720,477244156055609,512428528144442,512430675628091,24430153788,24430219325,28725579838,55572860991,63089119296,178141555494978,204530908565571,239715280654404,178141553659973,204529834561606,239718501879879,459650896138312,486040249208905,521224621297738,486039175204939,521223547293772,450852653797453,521227842523214,521223545458767,208928955142224,244117085327441,459651433074770,490438295785555,525622667874388,459651431239765,490437758652502,525622130741335,455251237245016,525626425970777,490437756817498,525622128906331,208932176760924,204533593116765,204533591281758,208931639627871,208931637792864,270504288948321,244120844341346,239722258862179,244120305373284,525630184984677,521231599505510,525629646016615,31947657320,33021399145,31410196586,31409672299,31408623724,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,3664450022650534889795930886263,66311000184,66309427321,302267762492004626020765818,274910391472251,266113224183932,266113223659645,274909317206142,274909316681855,257312835670144,279308438048897,266113761120386,266113760596099,266113759547524,279307900653701,279307900129414,279307899080839,261711418069128,261707123101833,560817778692234,547623101763723,547623101239436,547623100190861,560817241297038,560817240772751,560817239724176,543220759761041,543220758712466,543216463745171,279309511921812,274910928015509,274910927491222,274910926442647,279308974526616,279308974002329,279308972953754,270508584964251,270504289996956,30507269740195823584113080196141219,398071263989929,2476177510334555939558417567921,3723878398533908750322635641011,2476177510334591968355436531899,402469310501057,4089534573802983622,411265403523276,25151356602514042871755059865260237,3070307716697377020440520888530,2476177510334592010144664064212,3723878398533872721526152499414,2416716485631804266288647835864,2535607095586705459667439325401,2535602259293131206188419682522,2535592585819890375165622128860,25475914766627096899847910121705693,35568925878272918294753,75975725283,2476177510334213595614235693284,103893209317,567357127332074,43491332334,38960820608334628917488,3603249178610241778,3098819629918097652,3675280382221521142,3675315566593609976,3675315569814835450,39846372388271364215036,39846372423455736303870,39846372423459494400256,3711313577287061762,3711348761659150596,3711348765417246982,333671200563628255853744391,26566122046600770031880,31288488529470415245577,336089347386791491111817482,336094069753274360757031179,26861305980577678692620,31583672463447323906317,31584104809011551473934,340930363327552033328271631,340930363831955191593767184,32173968282603196322065,32174472690159508328722,353014013965727887468335379,355432160788891122726408468,355439244338615427194229013,26861594246142497984790,33945288085635041661207,33945288098829449793816,360275537912893099765469465,360275538129065881879253274,360275538129070279925764379,34535439789602838221084,34535655966783267246365,34535655966782998515999,129757137703200,120959970414881,120959969890594,129756063437091,129756062912804,47815762246051203027238,3819501138447864104,4107731514599575850,4107749107859362092,48110946184425621393710,3855534333513404720,4143764709665116466,4143782301851160884,4143782303461773622,48701314078768254816569,4215848693592887611,191337842970940,200134472864061,191337304002878,408630210234900743977505087,226526510551360,235322603573569,222127925072194,508035851194691,516831944216900,503637265715525,516832481087814,508035312226631,516831405248840,4305826106662457674,35273327472379380404556,748379096923445500332943714857727942922756423366021457,3070233959382329738058779529555,113023684950,101212262743,3644649027093734715112788857178,295012141214655439283818843,114095001948,128159419940173982030434655,477541342415512129711968609,80270692707,128152926073697919178445157,128152926073697920520622438,104429883751,398962198239209832510427497,111413268842,282920816586809944029237611,664306290536714091588688754921885205434739,110876397940,206039913664162661956565979142877581686,113021522295,5263591170488516853157416240474555842886439292,2476109802223759500195001864574,2476178711290643473427031724415,36749967911727208599937,102822351234,19311171596153290128352630305919365,110339461510,102823268743,3793203041324257920268678074760,35569376273417611514250,87048562582899218348249484,2535607095586705494856106381709,4341894499788001678,4341991270772511119,115170054544,3793190947490656690368984846738,27747505066844585657975383476113811,58441194949686898069908,25151356648453666738968737533628821,20771554662043051476821303970763162,273243506459279984385659291,110874169756,2535607095586705494845100036509,1146423081359709051173494930149916368470526892401299879,33207904797208590684585,4486009690011603370,111947911595,107115024812,2535607095586705459660727423405,29045579300823467150449069700649390,29045668442177702254745893687464367,30830530399284500837764649860338096,309521907705524744099860913,309521907705489559727772082,2535607095586705433272448356787,2476178711733365331191766356404,2476178711290643473419243819445,20284856000474951382436481540526519,112487010744,102822547897,691534862065476683527471031932993542492603,253892851867369733564258814605216944572,4630248025539219901,2476109802223759500194464993727,110339330496,102823137729,3793203040733890052310565654978,3464769509604730361962006845742357721963935751889044994094612752962005,696978715322273219143025261026268733772249,84415795587345972134682132478004564444,5709649635920062369695333141441244907070558686,4558164052885901791,3733769827966429944173468783074,85080409585238431989793608843868180965,69453655354252845267687636684353591665138242734633728289813953458232898685429315125120311573358121471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 39653188296809768609006685372675825082150953350757931491194527577862995912752976427028190149668281671508625628326869567934409541940129171432908445531154245034788193861611264638242138211592899783104920605491379856856275362951176475083277010943127702458265702993484874670895870769624046447679375872839856911545564251558081953440549779826376223650198601437088813443329401938609947193776084780290628571115116811344788593020511959946737160106293209488761461712599981339858401525627739293975021919380440988985032072437697218350087623668605845619796552977321153437207832396752171603076580300267186168484545404133607196063395197914845105958192559813159706422802342201303849373205914212016742903932136681053996368279946127257485831501596972455022990882784768615607313414791103469771434784573276232317639278284833973450951337459292398098752680760385484179679713334924543083815430921952864230303740491228706012817865502602343524678571709281632286843602148869668289074269036370981160590745239046178185716375052549669898917902582268501643264563962687690996153621762625855186956864813121829422925053768263114634494988292137225553099440763905781114721449308703379256713421475313870101359301513291560988240439632548358098137013328527769899184314319617372094754889975532786226797606898837182702657771865919150360401823516400685737829915010042728784971446339227419009309066814336042551698521949437858610760373243189563652673099894685024321544638868774029168739137172877562898356163633046411308864689758729810690628092022618082247014841453686007803055960805039630190721997929358556379812049422442879704617370731981801180553402290493245670134265941270161065057767962562172592308572110714994803387162992415412975070178522473868819227030182030230629019573874999329153414503283846082158825549393636704791101970397315383074879607635123499024399231020666824487713264687747065599380138696268552205997793431382127043779068372127185645528222445050419212602936460643566855173280359682448284797903551760874503916018827690695421658705551089853060769265912478523400589468201206440630299381915787461277051508093102921277948241613508739211413887744990318841919073293015392491368105632017949462515898429512469081154216358446903338568323128937921448084657213617174329063217443806869514500926982903854026438320249217269873000832492773582376644613263142191929758314252876157665210698277737113556061582290189291771646618742707401749445292113946802899317466310040745181472702355736827815925701063075821389588002807239432049334506780696085027937439119465444826037255243451025516749180414451319787019501366042655350651463957567860729497348302375781281563695556494699921669856362149016884048092515793554659667525914879209373107910387731247644650723205933537448698214569041420674623529630043695943327059624075007459568237073727180428235128760658807915186158618605690651890137313600529253658531013964549858174474799069637385913355855358773975557157484228191341613702788149550549818608672576760246926050305117602136119883373574232066922854501958834936560388205687287169067528105157083633212358630408711166362581893071042240123029050706988358333504834482968880720978631645205266241205472041752815466225081138760759401492810171463464645623277498703734728986748470561582594296128153864905378098132741956584632890025829225273171561209600671077976956648721526536531538027203738732563180642439209048033438961990796988132282120398065219443973377610754055743765439850062301552280741883614569330844297552728944045077111044248796720289643897867646264501634004023644896354900600974901391523397536575012965453397832023293259006443938368735175613559950678423192109907169347280964528912763684303503391147126615497994564574661364506196847075710770824023772297400643376768126953935443543863108533364021466744037655044461383696419985132125595585408652322644961297588383378752038869739953658843218325202406070082416974579234641719372368379900129606727209790712951539086689504782912703365060143144883536189998730151460245520769363618113217575161626255466210212708354)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [27941639611630238729745848151726548834061774979386893348064503513853891082,125837957743058634818737763605566360443114793397015609679122435088735194149229969483928118,105503625783,5397422868257550026254447765783847490593231417,543192570335804,4449804951267807806,3477185780220891711,2079970001938107845836930061466996022153796,28383391822681951125192760080321394458332780430576136010596397734423368305,27941639611630238656189061557032911339266702862399299961674512580375646981,111950074630,295012731618618159744029448,2446464530358304831350636843787,3654553756333927461526158709516,36453054331591537136422,90253435787490935270669928794472488233513631847213,30506011840789780536677430304969518,90253435776599905606076582174047871768600212411189,11463927956244323657982289326724505241509598019,3464767863497497837103213814040341890943160541016688870012348328121223,27610315342123157249591638551613892899415506818588028665660124642770588635,6179761419305555362002941622816351669257654125392819033054,2535573241236033231813224666079,111413072868,102286267365,5709671415985549592419339287815462183346377704,573443013827236507207312867265973691260172298157695652556578003584801456957472037382456117406440799245311]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 60884037478691616067295445591543940165294287239463316202528115093427870530030832673827928316758238174190976849066440471782413730445183344956940067047885900922218836224564838070284053993289985537741494028228389367856842737989229671152888810655329056526543585280544686301457405546033807790600697965150279579275111600104932084107622496556306110824841702306710951963892581496540087054998550260281471126753674831151694312109150712334029965975174678849038970977658394405251028970419980753708505523833322028505336184584530894722232310482607771460883530589582581078209531886801961115725502936095816785883116001375997684121683374109840318110109021694118034771680687593556466932731566232169482826457735714417481908786498426525029226377504478860341476332664207251109320702632523569187621290600968661405338990438195430737678988222734402664061311179693256934093813709408333939157724962466513621421957337243465072169151355511570454883381396292706900071363473401195343446014644381199994024139474203075367913852606775224494963629366912796240851248618848280496373397465586983143362425873445006231504780298828027705510887265447945121727530649730281203458746614952767572251827948686384524803329312769596955627480519280537107697783093419911620748930611272272275259406138180261419605477252922184187104851679052185785489453763755535143219381094688047759217431252830073087099543286545619235648460626968880904859729417175345064602012891158755268688637408631606755376467313640956408242672652946180724457716247899643231546570297602115525830969803977486083183433837257195889043541397150034911515455240608014649837062913551888909966712872403246076949440953339291154131165301186417251449818063122486477223616290552260573103649717600465537166645586448944336017774446134844083108228290993327569395795880834793029672300848726614510454390287985408653423328552322768386306535819550492937171138385535410154271219535601263211941858589971010211527766370913405617085522409397928769929302998159145553016871391487331831129599983220287094747582011975498597024684362197170030392685691074334944489559864072270616078809687285537069247827309015084992873258579453038729651391124113330850123762527283795786879676160417925411708686094995904446438789170152348816599068365223387678674455447636257330301694571236191763251994921558379191029898588189842247787605704950792624043708323425793054551110635101015347083488250864913461575351077449952834101457514530108401857965297406921484790962502435807535108436641525822564046738268695666029285321838131301861600824554030760573582579574516061973616176183696027407983088743675369627294616616064941519197914168230023283530318243703993094535841694652491738358056260685114884913467930730641974701011274131300604339798609425230966517668830368179715825063575403637380121428189594688773702212)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535609513438236562946138281012,5517633532354562088788143278167969972496236994491873399954,4449958882895697241,411425759525933183008384143092792414138528337318483870236588545461,3733781919733707576647161419190,696982703330828670541330989334585740629431,696982703330828670541331043375582245819833,164169962141981975157975204101801612739,170161873994432793887581054965124142532,421299992220599997164864397742008819012263324176379770752013407693,28272990846017086853207596545734010595803708039357673509046124049442936319]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9701731959565398927370686628859118321667042982653664527846638898503078588575501007752899293229530894988893901483393226338762761355123910985960305738518729089558341600933579082098106168056432675088665074124669159973760460507707677417056831484557473450814806138637383829937443074429859389293122456415289272868081860106873511700230177799750401518763376421387745299378398547005117058327273018224550691070406975949051164596556505097919378960692358842672697779749548210715924882804744716816669827153124644676258911639644567973122720318978612766882073418582412930647026599060222932090292122361276272780727537011802046130290518744236567005942651073899080966622139650617836783844543132471014473828336156868512147586134547379980697101247503947348016970838333455349083414608592571730274353785483357264466008251307992816380662042895840455702285481813871771272972659935636870968292893451102297377436201841610178153942421833133498068637011716097075870291995330961479846874815139368990558583139832626729847620509165141710607324763302046311556370683841149009456157960429395552446143608572578291108265327009358808768180925880089434556927885479394752284727583626379198387622551238894785917245354917210631972521878500125998977291663078490064217481959823051987750122006642576017576952730480774807980689336381662129650563475561541061141518357807148667962451120254151491473905094770119077777224017511741721511440081886062466702219614401605208242828008139472981155640192020174325791194804094986369682592876773775203892047757526962968164840870068347743105757222543812909208551171930377974457708179194990577450448572309846098788468794945115092632927483040168422210728260744161597598409788786147748825418205269390872607253970736983548714948715719784860320906382084404923070831998217747070013829911791732874593342752359585680771895744779646686572069978838211881905534500793489455712834819051299332517728695113874494990317581850843682322037562751431288575357821775581684024849775299408719806071965346145102899851499917945388108935975279905379891125759674518971236819099057226479707435647515864243592777858061704418439780045902309938668586331644667841216658687895839146546470664547578598457719867587165465988761943166048255260798692352644283773468447331653515969237389499185308634752056166431143361686151674365736023059450047244249065505232729324630125920524807068358580565211677820623794475623974781930428077913424709885383979813469722101995945413730440960304038051881889673537388484433350833742977501375220252300847923190064022976734633820036796548980396823869059332873113321697248659628676933603967014175792310962701897735572016579201698064729913722814852521947200926418495437748659711931805966047674690475415391978525620839629521356875928727487299965733449705624096695009772)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [287752387290192760381085186,4169524714710469279939036386820,543220755535486,543186127361663,3724022260706406862396331923076,3783443383625320935505759409801,4558164021478561466,1377627200182420534848886272984723813570241,101210363647,30992789678531565876372490522695478,79196952385,123317222723173012348671811,1010230405321830141081739138885,114739163867353604158510205809103111799520512776012,416362875873301009180711156329477059627291264768840138512036960138,227301668694507496554764171,3477185746129524620,28485105643288134260621,4449694986146387857,3070233965875637697401241180050,90258610072206873087938487119121794160006838786043,139590177222473227047883006925876923121614013044733,139590177908481149532499164352167227896998446995455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 6126496249394433843686094199149663202473919787539181065595659381485524446295418344829100771576755997092951488273501692787278555063270685611173716224418754658799710006418581485187533642953509789817841579418118212898592908084053101257035096498403517301396371381661065460755223754550416749379938637969436542647795284064952189691343881497915595894469841680854607177802944155742693630943586733456102334059676344533883443703822644757819032659146155195488705050472168688480159956317037059579227288389803120579855663918012170743795138826022114786081985208736049401457492125216423478289159606974073539722282599971471423484606988589226354092797024115260293549904245407984170208035433962182148252449700321818188826496638613326694239253837048959325696218835955747881730106486955533468617776491778104454875076430801303399295316057138145973190289088295475275314656501892273994442721254349100039040339707755280601920870600015861630190071112475057798176725389224484385374050563223433949589018615208018663407889206433221001091032876562503194744692308712090100121808241825531650975424103438138905497550037240136515852513317803244692103568720637327934457985639612301361666833207036429357114025620678917290355121351861666049436305660577052319300956665600424922154031291211423809140825688627312763572878282398228989072214337714205584516348681454967289077655452841624629731282601776606275361579063681745292486044907123565193918937028611968041065466731920602602655912467886404988760262833668540411365178873568046211739499790793758424349526452910186858707602501561696182747084405627779626960602992612921635774477929272335660307004053499530094120934685462592659081191995897124171203858048959693382918305404267232147454461407541102534131395570271787777653809774028615312938648074987498788545370580981904989623599232898656677869763867104107295226149675528608352198343054065061118467295767584799858541142841440202202659274513384013308955296920984064821258513645006836216801522985924270291314917420463651149004576614869583554011095549618304466839227829026762465394736074689360927012353913840763931800354039668691822790912411097083339676087410572136113332683740362491710881376004866297377763492214149470216071734911561066842815900901835532670445870746300295133481187742626389688755165896081639968636681300386290211839015291116715075985046869514159305841618906930690393133853703947101152095688306707367437338166350804344092943975072638949623774053894989154434328060118123106837136621508035972898235202462194866852818177971197304460147207318819727016424464974501559074678087881244130592385361362145912560470636226269084968982682720156820339680834683532823504911552742614435291733146786441832773405887411542607984979506195916095528384174299216447054784245272536771948016942065899601323776887824771366264109)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [164169799882636229055569761697606834196,85080734143412216745472401551610255384,206039913584936920983415799535447382041,3367337155829698741366789118119,36452946262794277951713,30993968198658628869399034602166503,2505892906980899719448264317160,6130721561997133240228654924061312741572011898302123907385,110873254202,166173540653000044130056848254574336316,1361293645029406072074368856277245886011715,96378526021,3080137487223749159026731194694,10750260563047781441628968149718595423750822221,691532202473600847616202951691865775642959,110874040656,3733769820882015423174544136529,91354870229921420784314084599966689264705379899737,20771574470294229302011635870472538,3783443383625320961880615786848,25475914766626949073676149126502754,1393961419220890522387756268072867463960933,3387146614605051960202877409638,2416724952245188803117626333543,2416724952245134696143978633576,6302361062574425002797568975872668223001813033057640225158,10102976935376448183220028320195903705259300510370287229334,30506011840789780536655439535544727,6277859095045924177118859531353240545883778159591661509023,927988508145836960159571448872895479048618625301715367,101211412905,85080896392781895029846871741784103344,696978715322273234860389243648972665887153,696982703249669319146011483929693956577714,1344880994967941568950251691668456487229880,3733781919733635501460937447865,76335834925472642034633706884941628725625095744496572969687488,149555432050392066298199488591488784838,268413411801764574463236551,189003594407078387193660859729914887005723577731305744520121515896312656037661829833398764,170102882642714303594634046688565513668392276461824543507881379155581753172456821201279487]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74602039250879890524462350116583901867418139275351618813055712452360729531223049088041761486308813385611133386456028287713088368017575238433768091084464058415974678368146048028266582645314502830330786095573122876517451035973742568847108765810573855697561689574445302906151338350966057598442789940486577550641898135330070217995750971033038453361306787520092561471372216109595902722179874425693114318838876078816634378708015314822995709268435207485236198401610467094663785255463210276972609480798180162310206927755598344654526158403482497805551140480442538395558746024466094470841882876846136264892849550878000503137409192776485607302391566513628606628651151051995482135184783016293990063065898436226490466487992858549413954087875014721421623500487447729941366683591637073797153730072574774965968981499350583431523721474087011526547353613782259496017288239390946599821972410408284271348563999522728085982501791438204507999991841313447119597878659776056743823197496475319307929042596409934780586779739446629537707097709508844033424017762968537537115617288495877785716274540699713970284412116188008398558042251204089281297539952522937281969705134854362820988854859144770556760208859187472406446313389312991823271185396646838403402592335945493943347168414988335242337140478364868943623215102646367437966523401966023324949830943443047154267116617230652061324477479294540414135868444343099381319152632878338893742792547139683027149016989127693917519080650379715081783180424739303737181286795751333863670355025829566853439399668589861566674729390618018187209740500523957134530689646675947358121613464763578707042321191016413933847083582682403534985676508187525279282266609283874301827457621169687623139281430505079226955056452627009760692448478230412189897310186654547423567763760901981730524655452807770262919149454376546124211899171903329291568806508744618987526498197482588348465327203532351075483577603239122558797760908670197421547759845602894854471262905838620801189148723904140022895717973368570105001039238672761819633290911397394909081294371969884127872907037327142311182997060393337784747234042889298419111348667749108610947990704779986532546792015994286517215155738681206455027596696579461617924661784409681081310047952417829583176079157645576573202547774776432020710410376834441181534026015661693254907561375722223567658388033221150022043511959135661380056963162658987164618157446701732740682317540994536112916319501077726404066803742238722463663957450352251447954941569809236773204575732241255553860349689905291909017324263857485474380508902525138426071337860709116379680458375928731871428740245831382999194129584185010506422750494775999621076097156730779972364576427121596733034201472340662651291694381640832336969755177859486802760697843081590830327020142145048493667980769507731527730775166495544699113917057515527531926525)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [411425759525954138019618435249137109595302729458390385006860475030,3763604910925408868345193044733,3763624267462954343046103833342,3477198972749945599,30830530399284500837703066202315520,3369077396250106631,2476109802223759500195001867016,166173540405409616502141517418445839116,3397364705820506568266063608695263523226350644431440924888157568539548,170160738040834823332775934248253660065,3783443398825456104031044737954,5122804584129937540792429407490687801941495401274286280901310513847253,76740511780071115032810453663672771704846468736299679561522147,2831225171172032765816429426862534797327535834198982606151207539118448731516541951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2868716635527351612867795509174746777634873793568540908925578176603790975181673406435901636205341852183019835772921550866949748919521226782797463857614450059289731577606191485201477888075357661496051252979600981755366002095320908792735363275428816031588684412437139635612716214901479448472159369199992491050396280139187619295458603276130787029236948310900161729018029136611743310796760319445087085117459134059725650868848850472286443116803995125651782163206003496012925070953641726708995076877437640705269114658720778435912325623754020220328682788789529191613392689199626239964738813510960257858981054987523130757658791558470833488477013749476280678313844813404001687522054507117043642620781125526736741508645503178009684208739235114512292856078574454056607845988672454550221916580898477630846285038671171020526371000785155836455291122306043702965607472931532430112302132319468749998666250460530036409725307779301955521026049549376415055723176877381516878326024011422946567159033751029988605026877996385221579050580558913058532937323935903366478023815139005661966657427210511107666551799732594578152344093863196047965409066158899972947467130094322308313071072792951632918400499429601008787391344437040822376588903982866281336836940089557762203288881033842093902745236469770356381958559825009079105060867998458791252801510171424180483560984119840234729108657651773094810059311824966943753949869671176673276437911712840327235412066908257811171396685011329585460165096749084312956895744657710157076235344069652660288385553015427282864701896067614907717841222108073803433149436618051476353182716160838078225653424446125719601572360623186501903360515965153367359872527963966468709751969973864374527265885719590354021519114257708696058498790482048607531976403497780817553537102970417814900455474813748819280426288959430120022133262244243223745967374195681849947873034197214895520060958819645953086637443384962623303722937717505743682641805798314695947502380542713190940024530580381334637674355445341059760718341959464240075110110723270141090581350428937310631058228578211694600399569466208013574773118275144813108976002870711031366798768017686667621372881535627415499710343822971053150100487158177586329459828160905715915799999253287329427688455683908061384827497414423095163686759539483788368044707200053439968971867725872981639008106603298067686689211824215491614108930066714108987487077638104050025510079147378133063885680559122577909210091714466815175202543997612724387495504596793464283163785728604079693892970187761194475711367354102678949396795156798321398383480303342792057229992008834216871738798044460047579582367326140967456827287487365075481745678301068115052007063465602243261062702003252571881076498029305310681995035771638459059292012916445546637294314108312258621987238348603392676)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [268413411801764561579908125,308311358446291260796279930,302259497341747723753036952,302259497341747719458069657,4233768524702358682,33945288092232380030147,6130721561997133240228654924061312739652649794710856441270,3109856503267827205040684047802,84567367100,11374741344897756578857697385204508364574268893,30830530399284500837764638853995998,30830530399284500837729454481382879,696982703330828670541331331641151360605667,409052420873700,25475914766627096899847914417200613,3477198975970778598,30993433484724132335349618262875628,20284826353993275925704884176657903,23204037341696174111842369117298161,3545602941995052142389607210482,25475914766626949163754738743680500,1053682039081707685529298340823561450054105986317065725,60064508428173338615295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8767882018105396931444238923577915534756832750602862622438596125639447385237199292583738720864245098461927869899348276658584923629693280525850277601421241263829045637238757325033246303552103318287780819070742934572712953848703492477663208736340612230667338062079647968934816607040557705781541187506234153044569844648838117087558155240109522690509341063945482344338842924707806069922787315162159519364514398472573379172915388309765052587068753997305973216037307902108078248742761890344420634476015452065199274853746789254062145275361950435707587853908086416717963777437635448255536884954192938413491447647272158593199385639988538898735437950608646145789343874853000402250540125297759131119953671955616291630019090489415051795241761936765066988513599039955014385769475667505907269031979611768652076352151131645814012161449714872015457935185081372181145479980029439744659834689804287494439272071672659032366495255955255584824297061182683103711176982944737923066209702338488724303554762966263624111661015335214118966540835682783765052867058049344566396187583718646711751558698188981704983614539902531304091562081222598374133012596156251808661149433530666776034060264308960213174825541240368545375962367663701762111837702586175511188139145511214040157396411820130992310910576076333705417695514860931772097029449473547061193426341528533117581265176995569295564836154502758573737410218043502146721379337378687600668600184526578843750124422526119717523999238863733830678715233554644397149786856765013916202789554845141212864576423090106012457633196724611873495544685621264275564790912631747523823216006952385775253389054704163825072979173948034387916622869421715672495784611857000259583541551559968221092614904485977709338820228694207832584177492710283820010023174888132080004870619446410194633809578115155574536694800243968624637607183921416856230580894665853111155906268393531126445500868348384153330668869467990810085103448198906371829784445722385970546593331599589278869112051687375832894821606499394945264549061419431878628307335717760770020732799737686597692055661059030423424677498741001415789999916937058048857910207542914268007036564628015652647999877135007426082322059371165726037268884019193690175202105160436950616224862799999993331766683877440108774043308617416340095951697977767730095767536948862032553522511477112916724509350959940623039968706120864356795849306504669554354752081550454526805210612074242316176030897621864230822460948131890325700738332945777404011872458524953504032351336402208723622747170406365476538844795426815598080640910822199590351464737893532153960532858193679637666972015155047421483182202042536081263595752864206970044592410506659780400226916221224723153700601038755997296899497566519031905368545518187559340398435501429481021425950428100321591056491800540511985534241095553604)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2505892906980899739239473618432,25151406184192814905302504451317256,272501313364277985388503495721095994990,20041308556360812868133967560154751,298640689669089370341252860,3070233965875691740596769234686,748379096923478178738849478034828215289542139889229704,19311131982071885530319834742988683,30505942512520507714423794463154061,3119751561396466806824578523022,1125519960302917653037051543896918486400989806760566706,18554916987880809282425836801972385876824104887,3733781919733707576651456389048,696982703330828670541331331641142769622970,2436545283677415480966193127357,2436553755751270367225032515519,2971342618559463272348664602560,696982703330828670541331277584759812530115,4035491371831500740,168831915732862107413519435670656065479,268409573888073368427503561,229719520261562581226332108,1383071053683586575675502640647921906950097,11330118071775941227933719255681405331889823700,454574852247070194982985689,2238414431691880475979376304090,14814562343558641752975315313464808147989765902388922117791670250809161799303714742271]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16912945652387071952926826861305304079537791879788313070335801782157639406276692685715559650536364683796395277437645453802775242526305383494252633273478706663314993211488666739848883793205667551098923389992515684594425737309693976299275012032041438497861522559179086634739168620769303064793651960319224892984481271342058762416136291401819377998188390520034244846576394664559201562297708745965081819410790450977830421416819188041554437839585658404355407843992057034025490209619222313047978015523191740937845461221139568353274418638261776785982453278782641272842661740831300823739318149545514351107926697894937043651545148883425181905065409312831399619430192240649686244602462378006705016366936280501293920873359860665226459503608809603840731558339199866339578299774958643276885269080525793171708689297400436691777631049547765831902899903845467201846568985890384723120260223060203092160598300348342624819460674477473971445611767781842253103445033876210074990684052187771946279074771275929846192967398476454845364629732729504723804371582098087456064349496787710847727482896021204674589872711086640211825092501302422528043470663222275131550064871907213364829275194885219819824826918692678128552390572026276934682084597240497405628924054035065871677925114039546878572972194768166644629296784323205250710068932321475817392851662259302117988460281535192999390177594053355400077145853087300251382825509816229955183689744903488485893713821181741298293617963301254906506464225898697522551640775818176334705422945370552954592202458978674639617023898872344399913991299447982271676361864404018179899169011963163028568541245013457193658256175323803095099576035774152058539655044242800853519972694353560237378746558640751762292030930745560132775475623973341345109213028418644225204818367799759746326324758584652771512428848247510052638023248773163270176836331726866842449381565803228644725957065593876758771513709054453213772763487143332259566435214545517557584400836404908866512190811081515591353477062061431155353983736353343014372141888531077720869558022071102189591719596953719840290625423508457949090429486180917421803024838437157130101325997243920778778809318079262070636659808074274164817325109221597386227408818568015918468394136442523341873527728545248559821128113174431192916920090368178542588206449082547741056788605531935494778679285758123904542434048663041504587286300532368288194564763886120386974880927554194764780018372370425891253747277106781274104077874413726324155278645514085717843661952661640518267788620625725700885741673559355185979036001759784426760778022661491370699362290986266187307272473008909846172583765162148317858300084212932292143219298662218523241482104066238766559700919084826141770510200150915577237445106170261623946985648326000457366760425159770544583382038772678028314166)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [268409573888082166668009508,4035695889584267301,3369077396250107942,253892933046530587658666920029402669226,2505885649293406934004113481937,137757814835016980372136194797914899116792204501229,4090308651047897095822404165870,416362875799663398256202367985217643757778722029716066213318533501,939964052963605136430976316860694142766222832213172611,30992789678531565876414271964291461,411425156286624489432390026919657448624521416051649611892161683868,2238421686427551918456736129438,3477185746129527200,3369077396250108321,25400988060515077293136246642219026752909097844897338522505499087587418610,27610274880810994480461391770033504702280726751035924394452729448877171199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 560912347681819672450718712347795615665413479173429012499251103276598975088559765117829539838010665895660184827562416594757563606547700086027713713763714813294073177215428532718113314901409870177192406180453805955794435525899589440574673102746554285969451256249179703438347148436698557518749380745722205460081983484869800969371664048527891730766533785936703424182580975032177643822992040702769792199794473564866495443246167903252247377344011497086278435474575987025751424327898180356060345112784311719452152085323933335667246098376318551188098457397120900348766979369286394489769224181213126239744301186867882856201324354188857502733790795044130117210539396336421869306798804887134315902658574456139321063901405856033710229219861465181386767616183583112662609212390555700954713707904402192866112580559860069386428137932656834154257532022832179532601905721025250047178240130126840470900517225210835413607246000960098569675004821681025292948954391609195545199177680732629081248470389957473737838862462403043606881081346835908641987602898276399452719436262539538265643338903653647386656691128043710310601183562638886927535569671053612222555182581831478757473153579406035017552705544003691381559730301528889457284225325677617168522145416670399348792759207043624019933198178115501866159039911030191006139260694022330472268217712950605269596359235889467427693977972996564449426388233511766871214664027260000172955949689476330562324612476545630272285058365250711370703099110761758811274121389749816485148338578958216722367725959246995456579710339840638238569304213859794389902719503274131736325112399967066300687925659854218451082858730901623020555792451720021258508135555428610646589258083510244547212060966128130100243334354816805656772042036527388297794838601092372934004381999959772249669561316869514140394426939051213849358210697460010782370250712198885384765518121841244596493027452355694685766313052489141106340163988796185536377004383901610887981432002980422760591746411979905901035779859188833115423535759035204116865923734619900953912289478760436569648703109957302847648476044496891317115790599699784796348513350050095325759292821359517439785202932305147300456611068910863390280363688774797057381379867220985965042014204053314520921927755438992677049275910856098375910091245776863274341491321523293497369363489950858855977682438832042315327731977461695180212929350285013640453788408304192370268869043299354125152089217029486778503279741303470608532238938277116799565013537012838938130825685996472870791889645742103596041305677714066697104118293698784583075155720002145625503498567351721813663044021223671619554639001677976392446144510303278599019743767245398747522403896239919863655844944030368536616552093219387867637486928138473230382372732474919643309464622773960111466155479705746895049240869835629401752068)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [50222797398269590995164798207965997146548024420360786120450639,114741705684033830130734413679283952974391093240400,302259497341767516307399317,17039816676437517644201890550110716361097061019,109264282268,2476109802223759458408728175262,302259497341767516307399327,104432247456,110337499811,102821307044,85080896363065286210804340662056952490,36601799413621734384333,115708043982,3179184781248341435964895011536,2416686261452989948054865847006,2810389120366846687,50222797398269590861360327016782258297333714784470617084568450,3070233959825105641224507433859,336095398981710374043722629,50222797398269590772140998710693083277724306092334314511836136,50222846515948937798995733028639486318853059971238619625563122,76738893479721985431657392317592524679164070281240891148444669,25151356629110853625134670737810430,25152307410590618552746056856085503]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 466546824859978870860543216668065284490227335901949345437403677434480314238912407518659243517858444478667040222480632054666132187985796655045225469151638112688081030844372243331443791905719830305898779151573780653328827386496170564159628096500344283113576483980435322049683333500921429194199419754131360711832835868065438262826576785481425055329758850933972999991688741179562993379809224738232126142878495428227109484920717545968600756092136588258717751887785014924799243617377343666520241950724665765904624074795061989671769425141359715345139937029187170600604543501634178075849955738580711299803013067845164609506050486434124304339355443576072327527550106221133531271553044935898601390363019981200844125391892972395162146546679561224979960908935314887457071806405533404146244644138337497274645929342031984848305191185271654785802733718738821695825697157118403521193785132426223406209795833879049700193839988986574767320889485558715147922205777047410298461503947707356344079042067591455885430368611400937252967328650867119836855511556110150339152497973874557262556205540488085763226478778094062444362637926401396245327615739291581911968608669169983844259408423210155489002462677823738196075065323679344775931577608069752247313201234935410820727732937770859498805314332654193109553028419437369421402640547614491569544075786451618721994957104443784271618233889393873848290329141776312998556499112817081897409019500011236070152488768952086196055421705025549874702394353932666351483188714445438427341638100139074933352569820121268568295652552980248122116514091178803612333911647973657239972227971754427959355361239243263526197494165316199618279094366243983901289509138023306143084140111116740216866037376261245714721760951289378915092941436155921741055290016833378764942547245742359514585647365918095345557203386273332862881281710362156297601784810077586041934650719468938740701192151501068304580961835712594843281978720594027749385767645868788253795852234874612387090335738848242186017904393863696070393151443933739558526447524255569455359548682228341344837121717279702653877795680969577901934818599464549380688617323484178262201947702433382971511816936419491123460685464728147632134557885719985693786468859926649252751847743534550031382673999963103690879166017324081985075768743695128950276030148259303056134409896212474996230441175616622222378824488849840201314873279558031493037840109619081467776580274253688462839056963598609190245521389061238123967447466235510310809773056794025347339893576996829093676417881659905691304325772429783603356728088507058585621363268836367474334572233646172319808655259253704868027638866480427190642051838456703988181969454122274583623465773402842675058278953504163437152795662131475070903561553276343494896580436369816794247335007335628943264363225778424171888636040742857)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2232416505401050035355406680532455640769539,6130712573030955904802368006676401767300330326938759898528,848832104048033,866424290092450,4161710929593574819,3724001710000581160422008956324,10304672454430535894237585413514662,2232337407897719323949993558984027379049901,718444254030882932948745075926472785101810319791695281,3733767409819642805337719973300,4558137662456604087,25962752079892577412450068075029944,1227240468551460741290388404027428446436516398133159360,376077810214337,299846663739398845755041218,313124479180596406437619141,4053725705950602694,33208048929988852327880,302259497341741120240821705,309517775130387494726542794,3441152579250169291,2525703575272458446259090335181,2525695102902987069333284627923,295010370147111160102135252,137392305621217718678003742506512669858378324649430,101210695127,3179184781248341435960600045017,3545602941995052142376185439706,25477232090797299414222280179230176,4594091676042733025,25477232090789476877842319741461993,3070311339341756365707754546666,319173093982479522598757868,80427705902265829152585056978344519151,37635375470912281028081,29856974723800044570508589390013939,11419370049242648361624268570009117486297687546,30507269711186178832010646824691198,4594091683559253503]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 213448583377790144286077461693411988554182487321320956842626624368431316193471411207195112915270887274620486413499909623181753256986132660624033174459112809924469487307378124998457353910558440887506672861559166173594373141952792218222876647013994715642129912683893350041366906475364856196400823572692031634186425235642802216183548259574743930126597032959514239805798434238333229230040994759567176721465422144320604156664028822241348158132710871741656350787832600894287206625670014569332198515232979565656707223135498756535144328411183056810970302378675273521726158835666413891376114199820355221580179126549195791952257336252372534486044250667423979357984367768235063152509810772088171757388465817691525805909712253197823473057477853622489447686812295279048673904822337837262168499428189714674851084616471223600178603574356229893514260665521375954508921771973478624639933462838860103428041979288256538247690725212117394189371539216621833183424354309533579510670818700917967865362344869611685075400216736828013523811736195167235670328084825333055694992136925638822244788010347188423433963031966563424537919220218186056961719566171630428341615547257210859143671678177472841970447038216853801765013733148594404148392769166439185594677026681086978495559875911923782662916278918633477907337650420965272942136966230078008984684954781768283250824771761034617936719049240711365832336867682707870103919972416601682285992775570675668151328637967738634825418293301597893035676951529735582862165356013180978894693390201310270198408907350203280638421136723325167315319959917767166750951508465135262773441394412882779601931486735823130600673597225689636902427895539977605927722000551434045083046896824908235304005717255016902277321481673813240411956343687969780499575505987763396332880092381593243551591765972498672996868668156630325340266806123686778241887266452072683541657264572386152207929371009146818736114100732478963281980564302434749118888308743839010178111426908460862613021428720786472401092970632876002727496139893873964174432519314113711031351475835257420453851309871666538854978364706407792350228131368673299133351780513668618161485130740071173682911809768430731646098752489434351765533114113163862896224347955800026630596736642064759857337606084735603365438953778787607398315491493647885829810380515528281928106624704031162910917251432867524744320017062667948784426374440850660795795898513082264487927476316808987108790014664723726975232673815361130971168790843841851424844697949474631876753439778307218351697849259426305232013910772555965313382270048542964352709396620740251317801007061215763726476131905324802202240972688251845400735001812158157998046264347936768995077605877656591187885231061932824783798360506400898682334973662332754124696122548055182710070421639510366762346794681764457833785190361735868150281632859297105952686879537901222766493392819482249)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4594091650541495808,57112416776864827713026,4197860683362313731,3134643893879940612,88860829189,19797810808792142836257160755455496,96378267146,86178113035,24502240312974299003035039470790156,27747505077725803496247984981845517,20771693327046291377819240342890005,25962752021863400147132925538182693,2416716485631804266288647841413,3644777174263631538332431296138,102284240523,102284109452,508035311675021,163514354623470143546391621480298915473,20284291499810985257667932707595925,19797493853822893654555639424132793,102284437283,50222846515951861649715073850745634512045017612932911017142133,4594091650541365111,25152713539559085437913798896756605,116931550329305532890613526359821463595392542615426,310731570476069007532664803,2846488287203338212,187510288712780118610556175998703381631350535612735953938025373071781950332390551114393582,6752763287901074208419449213802854077965781637789387495925009957444185291240985708162491153782436589063448575]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3381393501542508478685754725824600174455587554171147364500714692269726343096051000668786802913143892458581505791572967982513955765575159371459239223049713975498563286613099070917010066575747775469672495216551136801081718596481732249577657418070670554127255798457901762353389281181910010109602055771076326601386351108107299680484389314011190664889723136025459215915046586866530023571406610163449228048443264250226013712285036863692342432741765908527050485719294508360906125173405177329940662664749761676480827994972416478605242024875130651314117383028370819576194949718389204358094114653929913552490382139551618878621135406671347496796281321634455436720494931608845548953274851363201126976646829650974100510709136152358987513673269576581077663361531441652145991339313826802379784081853110872319573948987983511868733774876534695804527743258780303945431356480354952741915027120084892097912103378878891106518403369947240811130612343267371879683560494284965088555510767818702244273696713034140200756167349979831986894457801286178189669383071019002968109417753070833859382977406491271929246837760312578389046847275821206209566000002314072170410703391069125683953163142644917088663270650945211978978878120775406290103262080595074713427007754785580221760697590621754506593905817975774194585384457248511195524808961372772554660293922991879236675159266025690070933964200458639467543339443370451222380603174579985006093897594479564938876732814715052325073140835688854441590482744818827738797299683873171029833253282970054774023002540009667423362132379841479920272858587811580795157416135687207631833500936768427813359251201511276801396357902641200160619447481922989211661924085587314636873259166291492130057096994095179195624794728607625540214615554327487294958083042130304700762541027466998094556820130982487163260046141116354879879958195873009291635383700539833339125119371130483597768417871183628882746519552958796659634333307705844235251407760727102596707312013674553841491254308734257487197995859471593280958727871557542052268241143409485472610215814557864611293833151466835720622102170726585307126284707272612573834985539271409503125687290849487560239009055718277112994428642588169254750048128236860208610879084682100234716298437594318698275361264639560642373575689438163070511417088511065819482446168466272821864363534127989932113689040192300538349021186941624847355739679842558399955633749086298166141194403644082702525850309609786459868594407353717020945661776364127765027505251956105694966086474666384144987317358823161270926808675033537741456660181125554380146714269234696815459596777179142005441045054109085267579202847769927208070658762525374238602238115890624831344607338436722945890955443256397817387316689306481546967549300390382743754341099699828601982432955014025556936104711297858476675045463057813255778334711900772360283191039154718205)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170161873994442465294372205366151096394,3110013682957681929533867337831,37634799062920428169323,393664356034722,37634798794635295500521,116243081450,2476178710994738695199375730945,250569051433826873485590679226470312245,748377999637567859472945313314989564521947532828780901,25476934987603656580894705579698537,25477232093217512236695176133126511,3783299521305122776650426034545,3783299521305122741461758978419,3477198972749031796,4486009690011674997,295012731510465797989476726,36749823792141086239096,27586543309564863304951944952031612,30993433484731068329155527873440131,3477198975971043716,2476109802223255050849460496773,142242811982918921434752784390647949706,2476109802223020797675859323278,760351352425696921284074260388270780348732713582635416,748377999637567862796258899688214020872316800652978587,3080137484862277652027089299869,297430878405763610013018554,2416739461273719753917286459837,418008380356984604298223532696583810523906197775051284524834400722,3451291181775638899276687522762394323752801592490348733248496364595700,13827801532682143024047942046662374452480256502,76738893536635056125534181498444462929980172054010812471978495]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12799158555627976567319437964997961181141072066793477229470140023904685455580505023908302115803558733498292494132425084722841020823320474148341545416176732020250400336623151392104040973189933913018575742669331247998797486790947649298026213630719202622232172573570280416822711676048354274303631478547064303343766550637556459786254851622512120922584370589400179109684070426237744175724975900180573408136937803991190839627181054049755714805948099380340833036191064253633202026016553140188835108246476824189250613217827298539075659906282204140530669550187500844323523067118038052116946023029077322559627882430806202216300657191362187808140071882530066684769924750854997544902940676866088184599639274019819079629221880709213248594379141051667123991542307494972683925370319035411372900156623061795526958046224677539502289736952309214017577525751709806928517161186741669239215839767806967653274420332494995679780026692499304944629653242656699995734297642499417523327358607486096160950317008726000526100094879755801451774664314788372219459439321312004183561198303263594885949924572384782967227999611530233024880989658172780548897807668030636119109857873283677597523471415070556070263510342808421003705585521945314300482454366533997411787674270746504185971623994119046092736888562443865832441817774795171065077032918464661694296762188408346953674150494556583853038821174577538730323534654892510755254621055226746573377374561192556809665995693150317533448473524348525352304701823692372677828769211141778322985462178231843252108045441076894232223427616258957073290823244850088271378751859904817720965776261748822493610273254818629914933776844520307410132978534150160528468318746679011651528498522445963895367445195082708454308109531792277093293379171036624801956082450206331327622412402386243020264402250128049374861171231412659883886715689854553362846859610384835545546609362327181912729963729156442737631774008006864466295532920982309516941719668322083189723328745667192520216129359050329041109329598086462092282025277971132308965512208150513975035145516227495343517971497491823409104724868996918042602242991202630847857248924336429793632213945565830810780791447867257975345353437498300906221218716049458098139064083848619366670747781380991209259134133824037673396957261788571557484226333550440183354266404880011405883581381117956486537967524582857634432375770685279532901374819606577776074542464022238488884866169072644948146026455804963611456721215757774980610363219301185594737456914839575595738305140020000278813540271282853136210132340740867591407255367881503857556470037604393178915076134989080403497752037137401661167134713144193753108152717902077930670955078089126772438622929079584739613331189482792555316144554645501708956096981959629764828749391132074905072945746267765421282745206820714634151906029081756688171429317790047981283765056695704604932920750291028928)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51026413623791783028443833916432833728042841028677217769925271,149817298970519370089840163769600815548550406908596,253898044807969181620760603019122354894,8600633083084024581014113005087535,51026413623791783028443832586961241032191012487634701952396274,2505892907718823536585947917299,824308642314521921546348278688855535753321602826687139648470464017476640528319386856284474032993747381247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 804214360041314956677004678305013381229099500772136075954977934240663890081977418786039631810504654602228888481577978822766419224477159666182641008024445517444592109540058912386532966509119098582958787645349725253465590676802063723070423731961487317041849777999467882111218245101865439044484889278184926963037649656806443704266423897902418732526514608510805484791719443862097408465383862757469854546254043442242547982125848723871103880244128319681626480281618261652129626581393179176419909040432116048589416456685961923211219522287941606873857293332149217151142657229379835933953762648141260232827285562800726753441864450195991063829255688075748872127676437713725409331285668803712167939620373669570307009604255067516676969920539542738621138882162218068016378333845163755402732895191562254151305944495814678669664979100597644182395291991726242049942031073582730506533876339506015505953893423532425151270741605085551914052574943328596490665786318203387907467395738459512326955212949052333276363900035074369230078599335576904572290501518367564061214272491956271734916856612413189263111005908662891884555638059600425555056095071153647190389247688991981567072785887233042395909566510091971007333337420538961017966174649384589019851170594931403450274633173245309412173735999221935767600225291174875729170769348097210063001198603808187240613343206152890435392553737272385860207481991580690882808669594900463182827981560934427286403665186876111420849315519238750980199614116343081885405905657689065307488146235660174898298766909979989543877340108647594519316876259223563991138066841073237086938842309607756533211249038659625271522906835849540421718858339938566903062558766537909806133664537156473988710700738432632037833626551817873122828260320656891034604049781296505513306509964985348917257855756604252700800754156265671690367225088759425706523778708564632769183536236301809377262120935606652619259916465342710892688947688731933026413689230673459882400424134562506097033621236979528827364616652636354930137350369478582662249628269935039926757512948644910115288794431990789053111094035808311488823157748001848055088123020229309366996416416618232621563615714874019472290186931790360162860735576677724486107934123493765447262214204231023400535614418450918992422723783421739356537100565929536419931109658557924495800962747173368373899380853396738947422009667075140056283786345669759899487986537582200538591112864734118214488680528348458668800357988409119686756912357138534869021862322687732466122376335758852578239197285152361650815813390541451098294153945133683266262289589179000054082188323384753670428782379320310112391233532739642334233484484113928602720202726600123543855992788355222305805856309996347124390113698358239880652917245)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [696982703006201152764478089066827624721478,6228810256810520389214335032588042118187379445259803471036,10304583255039891482117840882281669,3179184782133857213492353772742,393664356101319,3525928884092159442530753195208,190096966100618814318202097586798406859,3855202235630464215,170161874024157863711621393336489618649,3070196483124643542324197960922,115170389211,748377999637567862796258899688214020872316800652979422,108808341820198209905568993,308310620360366529175760098,1393966072005901219524126948950781400526118,3410844678953214611676011918994459651832166318060583535270188155317672,1307903929593103390844526438111958404622226913544618916453911496780750617037544859291341532602,459410703171527897864089020,1388518230740618571661052367214966217616837,459410703171552091414867399,459410703171527889273859529,1039012693857905919694599016923963432923817373168451588166215535071260905533167159758284041727]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 87087105137231108574355637071518066376902369001533387593694871492582449031867809118959060062823895827151436883545010808638696573643490710811216672414892117681474711970944782631985929853061303652775331908648013899995499385013828539804980581710414201945816444690786453978065697343048635590410437283920624596810643537624114274153091612164299057991760996041874342317054476345621631014820043076894070206081929772786741796193102080207116702872923477931231117044789372188448201822027359674100845282831548399742833720329896364714201174667422643960711188500202259564718426909311191339954468187492903051384387107434049278255346027574808113086856509784983186070000669751455624251093262980842464432216552619797085504359010477633115593982320594053096010621349515570895079020645024084121413569298202340565447599179119933791999881074606625451323535729987559243943936524848878978344277389846835988580046429750384279064747869940275171248286291505476336871595040061222426764805742195150691992082788811056834778393417399389945648216233654488052608542207480158913611008327631255750127341361488762033793952794773665037097236370444799331132085929954260178273443194817572603502342078499206805348516432367661178260849797474488651474696470755901717409278660427399773749799456983314634625611091655078283797325724657524034568327519680819631824575781109466329046510937277697602624599448260948225546293604626674038876453601293221399043469828689088450474552105361400440166160513978085616742875860140348267759592850835036792022586784815529797497485643756843040643448454328584637170534893414027568091002241178479950044149918377601864685736118453614587558402520133008955260414565198104569341897659282023554210176969900313323562345630978314952311004757515450791350680648729660513679818591098235836630671240182141330770059794319220279796464021975267116851905663377113143331415416306130150671754486890473552963491716686170965879703693436979503065818385780793270289182843718152374707505839655844371722666797364175633046630421926955830574914054191606724845484511284944774863480432541746057095159190630213495710091790613033594290625900273511575892263871093370828872120749732429696659293827164660975985749965403065859550914540302031324835888950398029522250294853868889981488722073759428013813270742637064029168428189934264436535895550172387307250891081760342472390858751810632044615088934853882649115182696800394189536051679102496988404057439019723905031264042232555368304211721939245544766795140459489320857589178848944518430599737971336517412243551657675057145448680861200448914464894645545196121482792078419851136755333272379477440347333449754591970881198055162451466054902273802629928829031111187810229091519497395311502192200305548659532321174168974470174403431638820190210446329809097571418022905564759400401073537797266913929972986322442)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4594197249559834223,72754704085,113023102679,642528218566996242961017271830360450477787,3109854085711353904159242661599,23205196053572945155724280219905760,106577571553,99063213795,3387117599499919468162947460836,696962762638974782829834699979535342907111,4594091680337702632,664302963572076130396118206641637491355369,108189101835,24502844439808779122927841721167628,91354736283882795345818519691771042834899573059394,4575940928966799180,15178923971919206903742668661955762112812137037890053930405264476136916164835663589300,170161711646019445847478137870106505144,308312391536045576582016954,93547390327539896314125813884443561730573563867073,307100218765186205999902658,29518267666326742806468,3387157494051966750925712764869,1043087760517741269413900097036709392031668131339214799644902590193340955120273877656545964005,170161792894519448808782851894805311465,3451292827882945169517537718158987449206895832514031473778483810349055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 159976775879460543851402457183714072913652012008630788371965396898797761983587807507548676717389671673689566174894834626132839349562906222622037613947745198162578605997564898913353171071842655161929483607762549485274102818326145858457574105120647264854107347623494553773355864335038619865096923525634654064935669025460336973761987237703804135041220772753784480937716993949064138318688194102115203879906967445071665942899743274462654277859882252379864719972747397302586071357570521054487355970437671856908981963205283593166681526087208495533666926880015381772947036174255998324863064944662613451524879409301316999689607109144427500236065554671009085664798276423597290534705875121901884468540900601421881719128981709348619006290284822558794564084717745565520905799701410204730147921718614601568795490038804349644630117731405630626571379253845448227089741546481665536449023397561248501219455732542711497716261112269502242424034188351429029907083828216043323694460289086251650797812500287248246856647869918623324409828537844694811626107657346563803007099410638351998212618904330950419752152904120592972189856162161991812377868829422705173866122412405576369217356215635167944014355204685988287228056170764706771945133071097189303055987123478867819578520044661572395751436344168832892537860950388897865038147939171655010138272931082472461758973848577120885031660654889421745798117615929781280856381932660472940302859027687163815243252533956401935786733723115492023537949511999631992901182708174919523447351328217123614580785096358219888150733062340116837240001272836248046528915055601737543127864819215833173843887002756540990535134610183848809615197004546168585344013214278826154661303195506604493084144346298153679701632499234239937476783964655568818147856030148476220356065704146222979888338564577765332196114395991339384431520802715049378059626560680220955868318074389018724125689304064034156893472908857080514184320489119606872829469307147853085787477542981846042231561890169729410027035919090590271060235824951779920201694243540607614340134167846491100556605845432125764381303288557266020009910755963409177744010527893599212460326895572023395175441567376137299629544139373396492854848792334015087359823134028952845219773758226410164668229969955197752463073100700212879217642557536419036060093035040571544341026527064836974257650457900731585995196553738328019212895493178312957217375169473886999504532385536743700341549202656215724323450644559092015524446921645613607053612484881279407449595044519443263226337104567809859100355343439751629331664545412292690278645435521832119972713864549497332083005808797165014662402757125264157029168071248116272844664250366814021490587091216768689924383341343235175901538579313201529518291191345557722372093908028912583862072236533691686602682259587487720511201137651749774064847993677321252189537485456744)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [25476618036262660111165412687458330,2525695109101813856376252477468,170161874024157863711621393336489619486,1393966071762472684154863359450442943639685,3119751561396466806824579051654,1227286875599762311500907668148751079717304770826776780,4053716906638192845,2525695111463248951900774838480,190100293683600364851111315795809743058,170161873994442466327281771707249930454,1393966072005901219525602454219119937827134,1252323525821113308850080198654436314689855,33207742636835680072003,305892768721132872779903300,1897360154601858768996488457154934456022128710965914626397031874413951658956927328,226183371648350845996209603172103506847814770564551555263872745995536717754829,162183016831184294040464415358588629454,91354736147755226988359882371608435519749990691288,411425156286624487605379061437997899905832031738406303805612667371,27585275527174011430884148840641004,3440877671008907759,3793203037191682791817545265648,212686864998865912905658788873795645937,116934136551436289893226915064429211813448064086514,20284875875223395596918730989154806,302259202013680962824385015,102820983288,2476109802223020797676396458492,25151356648453666738968736727511549,4594091645708743167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 86486639016440916487630020398708674808564016717409491451463377934971878666749358798365210445770276555866001134033958629719032497801387830770039358040829287828520588987548871606368181437644506969833888060046862413284484695400202256779057427520865091585532001719275767433993700572312933221472798735741295706446762880063788247033404033047673319975242933530768707242551426058730871229025742027822401968940520494023678007884930837125126292729856013518481973928504548015338139593816336205406120233100080259347988894788227943886481937740082285069463258654561340488764836748663505774092908209192606095180210237376817440312711042591749944682158010954376425769138759305123279737101680137512538340459604949971346406253174067197682692472789927334361000393357434384959983360482625633464792792561940537537322258360418969246140540453408193069097244571350413475293504261628724851608808253857564727913893746841734299747145388542395407685129231603267214314691983894226072652152672388077020623495494181565578211713455877335995070939646068415134254677810146646674533819616707666857215529458760011396179175175436825614912964094525217126388563216859618668447951036600635145388598946112676812614940356612053161279744218894115950849107029077445548665643757324073926445915610807078910656529735025597207794922249479621576292463565679616956056805794400274422835648461300521399840630154305547154243169558992708263355576911439325327010540275363115085840141023575266973014514978043200406151735619316739903026512301076853153317909922868963586659081051879565636157153397947075884810631268604999243546650911548491879999178262496087298397625844371519841164298799900705342566936556494472524302881873168900607843790633305712780204177972894987293545169600033338723582676872995360848173188142621291213838408579490037646191610141777873829244199883983916420193499258001046780572393552072280169461216939152304127824438387435571072643245215662624797872146210481457763674703290192966293317962403565527681829473005277740573335074453153122735174669178885867472569426884002341318808787948391400324922220887201904894528366867730660583859932308875405466796507210154469379983203773807632262218824965716851843412219040982217504704950393048590616987087208247535696028945307387819699886652477774790252406464282936699563183043882065292584266402252206532335892100259567362105017096543378786901522554568362476361328066198029819059356963140093842696060363024167665326756870182466900337903186064148550442961556599686355275118133395444802475929861194480877483950690335130704403745834516739823702615648703370270492771538615978800885432634832738937796304666418200237173917253023369247807579863359998496426068260387816159661461382610336519525700096780017982099751738257765639533574192743672534001793875062822500861184746696726138700017960917322179606392662573271387089354115378521407869685016)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [206051029296172733480382612589713797643,3070399609965988300788579676694,30993968303844916750366641397314086,2476178711290643473426494861863,2476109802223759500195002757672,13827823316731744074412860492562149935741383216,46773628239753619989043458146156486531266333028926,25962752060549764298616001279210047,57850286539813209780800,3179184781838709303914417500737,696981374102832854185859927442766854894147,49620195625686158399784588353149145788844202241396761979269720,4449840131882398300,36454639629449380999773,2416750342048872217323494322782,309520579395704286870811232,2416724952245188803117622112865,4558164037853524579,1377629194836869438823838158679491644371561,20041437432704827287002515067548267,25962752060549764298607202233397869,27747505077726246326192145067979374,302259202175821545871061619,20609374604912247876558289131680383,3188933404174856853,25963187886779513899263981252260503,50222871035880515503953141137910273978957922750069426775274140,2476178710994738831538817577630,6130721561997133240228654924081145170380894037955351032481,2476178711290643473426494861988,3370399822036444650176671182247728867614661320362273345852075755057854,2565253571358393237405417878209,46408074408124424391568101048736890941339315450606,2505885649293406934010556232431,1377629194836869389253156917743445200220913,272502124987514570634266953187492836085,340174602486756570897413295635110450776526247634122369342878523442646222648066,2416716485631804297076852830979,295012141268764605510234884,9367720326530410720085438020347851903708923891027580760882,226183703282667966067358062302126855852275450774448985562526751130916946064225,37769726409460001440450310286277410035243698597188031349552854472056255478,628645015876643293379003061168910764097362606891113119521066202111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12025100285407735074843895903000162581385501835682592141890605052939887266186396089273981369062225321459772733236238587371339406048323259935782962002751068642013747857579278897956946140664352214096628357660737183136423809698114902706837323979165651622058768969986190727732035409013471424546894813381309432347179024419040446263929408385691253315707792239414106717394046164733393513635572474036750734055073915352632699909091296472926693133761593310518712072972408262962688872666120434317629826613025702917542670832147151145270061767604048639782488192362661731074077279041608238976129062560318773088338701628132373947617271806311197392430015969309611403493341592169522888245237482787667086865240104805477337130879613664413489693802908003130868053063109274982028847558348287671668477278537355265991059980343635083251241134264949071677891648839731368076106764820013928492623903730784089482168247559031569655919647402821516722966352946478226689991064669002746385791181205479953784147361733547176328659678396459681939769315775289738459874183082567097883734947570823893485506395478926993421716673735720590696123494876696531058242746348585146999490204642346374839235789997183542652298795169194077832749757415760472179781795687563972461013553685968601330886968888261541573026784016704175754587824789365933733116795026310618374326340505672575992044864217576059534979417397800712822427186320607525587791619702495052955320166941839353154528799416146183741645870180313776944615618295888314929414194240948808804092140912882762616443478925462862081951089951853340033551332376288350698720563019710258604344425402495650342663744999863765479281881294226703295674838814331399443304879589633385254065596693350376414338201870139504471381131675342806519623267000211742537052673273330106467799577562202115121926516803203438626482788121189262135574823822835983888452325300106533988135852468757652163744937874342198273352325655588394405379478813043192660955859573130884478100763689916090300111243684894792745275126692201145387921542059564752461563103099896453981563935573316468160739143358909639128731976993486807810502393923017221575006890503991907529181006085119112754219215601948298799237311091710205093394711984899540010837735707925524566051200585563379258618695372233049979411828723999986989201468467787804196980186785977419738087944453666951044471627068836711284985711706649023889615032022076108461218601283706250265688223928875975418482479545406369319197253420579261343328567622199275652592017726679069755370568895474011493630302554485102820174922748951921872515423617111212211099900714221184195942955193637031611183032680231473391693441885977043686045126406340783786924505382719070386909126013378098230486460787258688860354692774110232158498043607522816973487138403918083760567377529685840860101347200596983177520029102055516787815267253261717080326330788689766358418724800)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [50222871035880515771654640324080246923729740156766264468583705,51227280882317312166140267025147500167430584495785923992761673,2238410805652417500228116133205,159162499979589770512513693905689257064344415252620760520755134737087217828187149188937055,28098106872603692695815682369009642952158887911774803061686491804478795834436031680503348071543031735029362008499257053099393,27747505077726246326200942503179650,130085020463795257476706804180143847604143084680592,4961120600149008052736535471042753123619686217170676251411358245729690,20771713134086033617346218424776091,93181881064726010073611766569117683844752595727775,30830530399284500837729454212953504,1328587322577175135909296802507733076915618,28162495494727536697369006773890387758928811935469015993916645849375061502,585862700977916702205233935155765991022309333926200727775466042879]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 583017992793838271963448366014927687529979333169377892264794142671936566338127508678063354316732741239982664456796705045142703265079881233856162833116590822338962338460046606667278516019740263056795770547288669878650210737243775755811118787833383945136751044741498563513826493097510184973225214336364948870921490925851451335431380600574436628324433429298083946084080641584453272431882039765818663289588031403954806123866826107547653900399363704678764813175530795714002975450380955967888423380965377682952028880990563730800791527580688140719589844189464312118382534261969340168566372192976285485285980491129127225206444108930036713073212881907227284610486539633604520285073544323241047650403811248983065646517037734505060875517833567740460096146004508607881701359493876048744898128881445877374972400931113790324057751339189735098219366232838486217275429021740432604684795929727220747618833731186039984921131360166123678364563352979737779879290386426649469914429062574830699856334768341233832123518042438028886760090145014180350058581543875271283599927795947720498433655857456534722275302121227690567375236978004083223558140617115826064421641396899447873178895620987548759514860779866631505407277307258060507965763108095797213288794241765108150614505613816247586091969976769672702125152713242561212839047581816551271539803815458684780137985846089682797880983822467353408594415631087126397428984372835828116276719164460276197917861031898158400405505482794253780071914277712327827642957321276916339173638291729495536916226061777771186491218795169922439704401344846571955228112536907683105999831704419455187571401681450042135784930008501144868496455897207122548081396978684727599650307858270658515453436673572381983921909644866013471135786476554302063474933043670587262670807834264557980260750790056419012319645284680962132800653032951504218321596335225635735571502940592186629870658663167352094723692948413653636758779823485128638095565553291807047577667675917774350193284777731678519360868876422546266377585922880291245245664957946374830778896019969237159604268984064553886383750887715617839974595717480167791796826002673944416741724047474658852208892538598178935975206098284072493787632182335615659032290765081741634023870894925791153067857724382839033100134867034750913154647409783769482940549511225841062218773528087242436903762058843543575630697864691498586505523587073278514323574338691318013250333049064636356144878398942106416402110461533638510935633340687881249073994691815125251855484107434262214113326582440571805690799485861053672219328916422235196789687169147528477510820368735792116320691527027011110292610223277239461334325540238288349709295716711883046910551968638097353460657983592050679642803937446969871832875586270334149827409047211702534279165)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [748379096923510851164852070831596935609320717189527372,2505892906980899660073293756237,2476175092039546285804037748558,302259202175821545871062863,2476113429001218344082526877524,166173540910489152235753014790045972372,748379096923510851164365124641263952707428596877768633,2476178711290643473427032618938,3370399822036591778728060144315403953154399713192678428972501800990679,748379827808242882152755858463112715335911638870669272,2476178710995477545053077288921,618759936448338269986071548227961041719355651600010735571166705638,1377629194836869389251976163898587765946345,2456343869353191357837938997228,3070240012718399102587789064173,2080011867345974157466462842796447872038896,2080011871077947438941231208268982317201393,1852894177230141811635674574561141937106683907162052777584591236295006169650182143]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 18240999174467483515979628913042676702486505418376100128895282403627486564331058444535828687282167500714625425455819636493566406816658116539557671334913878783008306859020039666203725599705544104398747701856886669690749925701739422995248266191245104317806548162642654992722077158167785213958636838301625368266800409569774619813224871883659857616081590155829666007794352419151756737010646940993243960983230341202621883954517161825088143185480847212928044943976444194318557324305602162816758442037761529276435549931383862986121444238988916299646008618820918247194219268602028471705365995051906141082434992003339120551563078708036470794686709419977293470213155010322238341489302892191436138244908805572987486427521059760472942111845541740172026742978937538828014850354039846643331733072120719036743384321726860696737945875386574882965967299394643013676483197402742508984437539833536746980396089116639304056826399919267073148638837455075679200399991405829692569538322986333607716679046152739416103376224518919637330070686811443800267404079004202422789660223927877779456486118897439743455625715388177125986840267260140715120309203072627276643842555837474642429203300701509968241075137533146381070572701547832026775711557660585514566352270131015004496456733715915629982020057264670176190270680938493915974039622938547478321269709637749304636128057724455700638561959913500296395378337466191298543504506424898547991166709859400429793892109577800312815693650760084770749348623653449119447277251359109620494503599690270284626519891625585757247560771067827771707937437389666522980650313591959693501546900852924114675893581594190998234599193350606250625990330718034798390253815147926198543503939054108245478427148874679254689161094813788933141150924151320272506456558045031762088639327457061410174446379098239870896913947870097075809488358393371388722136854664641292448253457236955707483719917402225238096020571873419151346776612479073620426860065762356431663425764064139095219746807779130406503469187600745030498593083732632920799180498075189061808287139560274494321375233803759504081177507224364383421958467965895630057758330348924673272543694769173982205790365054120727216952897877808713702407769878375814358166929868437153573144489354420603242262604760074992723807035839898440393584368342624851546789963071709278319598823350988540352083749665255387195466063069748090442523071533811885534440458889313780028792422899698329736019611007004286649616759878354712619018586422763204067278220033383360777227288731574032867416004662622578889580462798114719362512590449040756770830516061847656798613763303254423233244414411210803964363539223932961099868044138869826339789743114256015646880975987112221757415811828436674397059637295800334789587069793211536823864850294597035284072)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [302259202175757743859644536,302259201437125628630382713,85080896432399607639446655659763579003,2525699948052241750989351860355,91354870229920758198775033583988342829090850093267,91354736403667507198853779567940419919860203141333,249905248999749881418699834699969444054,30507190368170103677868103079573723,1099346371967148564908167903454,1227283948269800053292459452204080452702866497793865967,114741705656808581752764157055650083207239662287089,152007945772857442984475133914417482723233639610623,1245242880389322186357504486359539926188499116819200260,4053725705953753350,27610342307010958583096511341802675117560648994875569876987859669916203283,226183924179033770301829099069570927547408622789102088134072307062479731177791,302259201959613575892646208,82361705489814785813630573824333767012814061230944406638147911,11151717557364752710266528405350558632764914002,56965455423790133950803,1018639349608559443989075176975738789631800315439921835666374483717230866540009135756516407658,3370403113648798655159494112400354475250062613493961515318401885157887]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 239350094030338030234775457078132875433290287529547483398285016337229775407511853401365536726118634863549741377350169900817045151108465671060708411200902140179383058433022464646667575725787870700110409804082396100883790944661049283667174338721558594212444598711766726970311889543807339720114232570457972664281315029290367506386651050777735888353460672263869115455315767126365076942223676344040989315543279823370410930710357983892883998343849127788409704111938513334569471692170449135539252119372903323970674963291851498444213882363962048372431009650722598133587986497736267641855084127182935597496620387530901553265088219260427297744504396563879406246627037847155272951343537230487475568522302593694630889262494023757573364280992869626932517233535936881488880378976476282571857686847282544448907639258043632387670812320201001057838787924764131400430959929090260172811899604347803879097397474972290232213583755491618120489380573425576659455574277264100076386092206739278797398632077104307374418158320517472897336513094702158898485787332380851630360076870064076198449938459818765185819744345554236685872177141698014475520718954951771844232701010062280416655961732727087771102096475856898370992408280181158996410096300154272721509920719749518398600103506827371491692360303275908927017561654810694065457350713928429841436848541511028873254276089775357210228334800612365989117066400184974136146078947539780571871868561754163428679676567148435595647044245940658900859020406122248507975163944798704251342531197944504154228687367138418203573056583162801110591851919446306207697606733479763961256188648470187671467893498918599205579786861777191512768732803365130862410708894813103484104892655738538840300780245789534490148248262005675244955258068784944474880898775194674555331083754985797034639515655987645010408609149513443140855692815241442364224715008581576053601610806637120132231953715195790583589271240676768794807919580237662045779759694499949394225295862321711399590696544453354032598944704265616947086186505822674026671445554697077411854567544162350302568662667837175808274259337859612744692867602588108897593117852826955518193136311926377436235504655855694034805085706274405513047794643469502294964528230151931102434373200658247370928964512871960285473100126862469060287940514253625591879888264608637246119069768762960998802115020963914220402254922632787626782747630809125496931770510342928543771753506319108305960979653646848906385643325858870215560809713842362925690402453023706545408720918220746466689875408650004897041989800526972104429249560215128390869851304386402668659319558460097022756865183035948177430108567562164852122734940983502271450079624106646252005622078441809059600795331809837395493667021073360891303763948247663688600907497785243795667954949828504576713085972996755661260980)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2466275198946218654560481851922,50222920084726789389704806983719480823874913693203521620032082,2697807357722587399395351190973999626329886682806866845297897094634870620843194969,3783299521305176830842949810779,2525699948051232825922076359261,1687964713622386036017249856649437634083458,34236032279903232830311593759705043081941939435181538926676159288508562064,20284826295958785691728794496055955,2238410805357143489860878547605,25962752021863695313052503131994774,1344880330191684399660150505410147036609186,411426161334081858680461778810629094304871975659170288962236758707,27610328827037624615397885496091551933177381237191046251588142268666493951]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 696836158671918991280389609848499415234014739835181856569804409691212340895843293699646240645024108635040599626345130269237849801276411759697435761994576404912054558957328113653646646560330794112020697615795754611119525746522196924690476241562671631163098001673860018312472184320380353982349686552768056097927908887924090025791112761012186418993657254760722938676054961069865157133901503243964326593288671707544230188562363056977435702319481369275637329098279566928745026870155511643428609030611780759030768090717069778570832238021633610549838494784338460595568558694927516291185833274583899732384682083166586251688229991815697026955842142544014190006794109535539861774616063016889904971545533783970073075222228503068651480351123179657208249311021746515730727829359942533499953594165568721195654165623400288929335285852841053714054020349157476386347142337149063876757570828829831185999048255285694480465145937923254348118195731856984744589857176840020685077439672948381123858315360606667947512140966535990449460394935700690174774316657250853746853616795445238537443740469801653594061559095134448255090450279799112427654751802032899383413505774809630413244641768210295961940266520587287812965345559209835471970800168512162506434110706330325129280556836831707869959319966434714057517106868803514258258417493092633658680756158600654680794126960793207342273907019092509979383608129052598467465377413422661814226704506006262219922672564005190045105388420526155418278535170425977262184808858389813320824531241164054337392816144578470213153639299466771979485749204021737510301876302902949502131638061365700945859069640287162038929625627539092275825692119629470547185384073706491992498710423360447313162658412210296286722125555991310435395888218202632183485959874830970756402436623252964569239790288214143585289494152257073451556134071105645658806809555225316355900759860880357024140679733984045171020615169676063685678275060790564235940905626835951747007774677425265891157239977104950592440619206182953975373136866105369204561817607773173300494638554259424527797851535694382663968850528610017871703448968606178539196097729528759510173469777224108434805538522773740082236477269266623173679737308348518064449114615241414726935939777932883124620168815151599117359058022296819432680576386867473171906271196158463027744670859840308177055157715638356261502182721507372099567394837239284703467937460845272999457933497111539849712052257372234164546671722348763096230624021577721104668421665413006126377257631416079243503370578847777850065063105377738080162607794214847895016228594779074575766785152890640728882204299390616305230206590856157070885197168076009048007066822781313415780299693031412020399168344434575923689051878537568226951890838401311308377755003308271017)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3070273862641348312204681231433,748379096923478178738443800127358535753478080585153610,10053931100164076682908321697411912448331005298610989382741,25475964287855740921818967542938712,2816353125152367209287634195581227946640966419304386623329906637161713783972740200,158196387578636864997517566537238756461,23131754394959878366612868129773750429155556279894522196747317436918151945582431321216,3723985993964926174641589599361,23131754394959878366612867125363850115195732733204474535075721587712691307184051010713,25962128096456822802567501311917233,20771415987368700346638795004624053,30019224103154753232419264168443063,159158978855163713964007307002426311391998515658676699725068971776979985900336755913014468,298640688876350274217327813,3367343204000643734258934496589,3367348040441701879318389079375,62274979939592120630214412052666457950113652120156145645796695,2476109802223759500194465561944,2476178711290643473426495421785,763345969949920656772557899728196878381373180736060895,20041437438741191216707598042775008,4647844571509767649,14050166457777623407835621710897416852616068578,302259201436973890924396003,27610342307010958019054328971400682218900372891917378688075351373286882807,46495717552420428856640686486450165866436712155414424972037088547204677119]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 53636203093164717637886679019276738886669870823632895696317057506990271552890303074733653978335521260915259306155018936677014811785088703196234988891097753928494602590274103271080260133497126515284204209661997922491317266554595544743417580977578035158689972862932595625564777831080591378126180053311045091120556333752415162561661012755511925404192812528872962827478277352218295984422288434287431070632901281539192846727728217232189367628757253969264832578813585357333741995602398175011640209857192871983107112828738058667852405591520332933647757068779800593533497510166598406461857767271897526893474460366156601732406472022323769145137381668806065069618539336604254009877678062362449865932950595333865106374890919677715639700157413021799985807557156045005860469255678827631068045220860942723517772593717484514745435149423575693341204177918124380659971735949853325383384224873348297426686197400428666107592387719426928169036168301734845177499983543563906347733605986386432009981671308902437600611693344694910112708309961450396479551149567280978594507459991043565806560283410831345482173069037142447322644042443014568112953544433488644945136192881573464747670650233864532165868222951919163119929289616152464949603456277099436210232345824924857224573180074611290361263010286687355956859646636911012234475771153678241917186517801393285328872998865561109647817176165275716181371025272640250580293556864401463462558776731461557352746406516255515440877163337346249371455337656007347595976698094103399677977319041836352329659155929867592829446527032695101836647759041800149532651502240392080413097273246558719603841574315991421945649495063930349081801669092117795506884211113396170312866514463759603710295390759937826028828966786036804396151938273304552936339846018846440338667454831538882055154789554976180039667129305132111625458179143972885126702858191812878900043782472165888059576597470932858374062655400806170363234217994538555588862347586778017594967223364005308079900105507340911190939313788360801607652062593534658123700014570245704106667017476579571516677354023666316417351502249399527429988688733867753762633680613878009022000687590271473551867956895032951789061848941347641930934957067595483171584763327247199258116686159729707100605603748982340058141843515982997370847197376325470087442574261432553262958077479426919516028165465175185730797333328855610592412210765090461948001857061942732820983642242395190181677416516561631937382753354320800110323004351482343788471337035518666476716861361151304265886797515591177759083448416915191478165740259940644332083778504952518832593642640065309510486755105951623321682143460803817900453985151139727054294220176389553405928464910396572568980077295819503018544980069986713070510036408099230519282189488357937304076192337429150175725876863821)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3109852876785534289526578069162,6130721561997133240227990310063440836112363358150014418769,10053919127174656313486804015221964814435422919639558766444,6130721561997133240227990310063440836112363206416335814603,25013744532506815298635792691638714004600403421107527264056430976270558882141653581812,16771505347388952688780022753581781743887466487,618760539099147718667504809633813461202791566521519921626068172795,9220250533508430785170873507914892071333470564425076981758,2476178710995405469866312679423]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12997992924462455324050107166852572492287137393386436267561683962990815151780531579015213551831543973170362233444382259114237746079119927952571957627188802879691794653032096318866829011998031364035559141167878641233973422641311125532787153031942260567307958609614269964383136835720349603170349168268294775172878576523086574902276539274581526365267571993651041868377896170720719398990754286112396293201895614829416518893713199629274889002898786412025302301289918129396461707249729102116510402997085656566207278815226262916733681391032258171331351483849681427286504399682132878636095547936105994581836328903677929690073149338637448395034987068879627562958927121905431114608813645451535181892119426925532602331530044627727062839011087087774233785279271829554364416504785095192732008549033053391261518505388145290531608718613913320351108059382142795898608814027050574093096912136780966011268623747252631850577314628864807900132147126154490845686451600335999049584038831142448619333203369574917614403917875745927447046062646966628140954690766775268296154258344441715413019259818981684912962934652612825933735484513436849695788123774968303262822683580621709344075598647726897317906212611278864475145554852223106568336210001857192022323466629334113303580789847383067453325804429235774841546318379656627851454701911634632733285324182780967815328133575861233651180451273875190460543028360831433870415349251031456402155604728001433293318525791950770644253438036392799375658816218105133679894584067004929891509124761266341081747015869294411390117318728420633280949466320675764006469402596503498641403048764181789618426748210729870882733007837789808705207760698614149994577495007879803638468188457166157877258464729295833330114610750832996224908523909699455592816314473631593698970511540310894605767550722048826669815067903197526874455879842336543812249970645600646461787592650188070561974039141898720721446292876413752089553995281433681707085659509562554494198291638615152539498129882792984249560334624492349868933566714924081982530418375035130317716112130385920859064371568098824626822363152814936605717548067404277003337376594468174812517480551699777562551585644376944967419950586488922097303795461609986198702278865168314051317818643320292592505333416115460778629565905096820887137182944944137132669072970672662552682682272974293975379737950465020869417906495092415132319824080937884593315566354924888045348396240942446078694047235800418924698247475616940110279129507809230220857220792379503478395700826214755381746701610870064165367934409164765436905312788067768097719684749807188576906743562100611001379165162851962977897983828998546187810475038788644747839168492318105890412383829964769103328293298353873151847960604)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [748379096923478178738768348396416117689497461720760584,6204290328522041576813327209704578933824409576622276624685,3370399822036763418228637123867545404933423674187289323078647174283678,50222871035887457993634942907064375374436827061492831227625924,75733086057266913868155188933187930964983709655386751669780970,560003725054990897462568042207914164177504548617555246609227542672392859342274705616171705420593390830079]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3252796082547600701608581417914440147469029290779574859337346077348639456944053548673832532277631474549492614017793243795953443355518299997660727507576105179897360707209860497794354779538178193497540284579616048752347036625263787947047171694759917156591250845666060736417360342522216146300372812886278554268683661964214891499271266558747280183891798090535561146058023986235136654684818033980353444269454691661021711959711203344723147057259966942682017963307049091682931882680305693771660556046583736296643183082110640598710657627753312715071004436664849571215331625972497413559936722574480779457585122017225316174475858910937930648168008043258928049484522148385628274097642500662773018752601890080361834018070067695359564819114293876725381538923105405522653042899700863289128217865653066282485168446657479435582839977267602658785239169599676584438469673169554568615052421262089007208730362523557663859337197876606147593573090920680480277984602915873809166873281677318637739373749442093889542524801310231951815025147591015448092538009617057454093856739948934699312905096776193495454811304461872664034477140464314000883403509698671867606698341057181652715025053163863554235167496957647838752834173457355633375507030910210352051831296267560986127433630746276465417667248091005809261268270017538127277873725211305580698964069700226813866417194686004715760421088298320711562287128062534418396581605743291365398298447564775122861748032464374444050575829029494426796404409634695748341991128705511860867003559329536318476983963420672853649666688917441924133030072524021753114001960487746326033781268502249366332904617654556033991781854516475833571461304968453765749586195810307741219925720080265225933674764569284311945398017742145570750670615634972780203738888335280371346162423378491704114926267844166673608439844360312338046924981709848682084036796533095243844339089137180449981524849607741294377479634662955704947480856608417933921337469586078027895936207187280361549805249533136982601915732022053934312519717024248011212483010620995542991844137959375119340697836350879803573675233073175308920494551299241493837469369615514278816580094919712272233992083251303929860815799831204817546289911670773373706272305305537307163625731097382623032401293904901984553090065789795782513113520103133944295049171842340794307672972043440217806537808834069955247199354678448444889124944196739104221649114767577445698692835649429616852283896729686125115399125044320141387115108114585079780333169774198841607092869073441922018481101706950434742746452055896113085942065486271882179965238787514716439429132102668237813074701145176849132459515240260002789556396810681694122837820016186809616099769210781837857951584765)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [113023042136,3152887019799790169,696982703574227486887171118535298458206811,696982703574187865551030903098822479790685,16815458861065705349108223685051515636670186090,3763492480381408725488492266091,33207742581858219573869,25151356648454109460826506562880110,1099418915043443793822948606575,302259201437125628093252208,25962128096456822802563098969948786,25475964356764069755843485191029363,35569520432581857264245,4630195248981492342,302267467199971058545214071,103894139512,11151717557362886946476158501309218091779637881,4594091676043068026,2535592586705838553247386485376,295012731618618168333976193,3369077396246774404,30992789678531565876379086517944966,302259497341694940752462472,3369068598006268571,5527212011659910106129162915083739735141521085020870386219665522836209,50222797458140738014263888945385902298209607237701304600642291,45677100527549179792274289617232545303161377637119,463037332984372599205937921,2535573237251068093545686418178,2387020432536822460557791511299,20284291499815709083453422942733064,559785095598262838849893139228559049096801204408140568,1361254430126153285150683763845404013773611,6130712573031223660763350992770551934379679875752720483116,6277865081356496760241977641218016927559559850137940017965,6277865081356496847354263572978263574183459352670602150702,50222797410245136437435514452754271628206748103014602541515567,51428270746472422173547910579855470979998685643486982521373488,6277865081356496847356922678205011129068381377087063868209,6130712574492814506522889947845980423365081546723522396978,6277850115214355136908548700260463752708056026275521381171,50222797458140738014263888946197228415886502642383324412789556,50222797458140738014307450407048647339848586387712299926962997,50222797440181440296324969176274566854903455099612696281760566,50222797458140738014307450407048746378681310582077383232865079,6130712574492814501075048033466802909969053488854676947768,91354736327444257008563563753029951570682182255418,6130712574492814506522889947746941590345487074881730921275,748378000217490700414733895753558428483177986005812028,28052067548241570928169026650901869615813547165185095875011402301171188541,5709682305684200832793514941967305829679579981,51227280888303623898623510556074743937252191682990081719288657,2525699940082239386073912918867,75733233158877711506268739539181513940705201946513028246651748,50222797458138545181944953310878540258213308045379261848765285,411426161260513100561284333846905290247796318657555739826091344742,1355845140690974540594698501302446861042537,17038738568856073429723649620943569412069213059,411426161260510089135197968250289237043607314556301395574779790330,166169078225778003080567701515251139582,4486009690011616255]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 232831894490863541097480090095816598199376825987474825199603592001720396167280450201114657867719521277648597120003280342547422265698549780474791941087248181904915223475011673469508458987130349277222084292421523224471342499316369752449827903848873576346843728644546645994607766385379763733310419753782815532850454924142377122438251231107143638961323881768036371134108109523584851237219472580828970950663509031939762914656219880946723102452178131799753395853308786042291983959754683776331095008498104393191563148642212606429261163151364473167620850372693377304994128382040003912162672974586370588401065551442829521128613712354459035603520661242211448627081144870829926276345806634805002072316371943533694736389642869432853937996931580855175419228520440507358837972148064986139607279460921297087242851399775856219903182892231674562697352858497081764740982835301553632960019806439592099157158992257549594124863638760181479969351342589175655159957313147861014331178240084381632303881298852911327898239655299028584282565015542013845329577820096043434086597890609704400834586331962438944533470767836463460183530649847331562730121037931755865421194320482922974435164394065513846393831810294863808943394500630113707384817733325107953381064401764431336405256657241085510494431347045972268668103304987768493886512620548385524383949267200251433801226121222163194279865055557312180151079514476656252439249211813107477325945333219866117769337467214802398881227381640308045209701071571826076906606146058195519581010880076719669767021031771533805001708203371818324124737297845735052733313019360324320957842296587736373674625807184442976410941193471823467256475657431783615040968992704671816147544885483045880774818442878241991441451752499129187024113286153998407333763824713619820601262317554040046708894737772951769751996243782993635718366925871686314308773390587980361257253023470845405716931445366478791598160329766962911945633725583394425647417089953719564889124899021149459664872121846723969953266919226423968682799119705587847137386572916503316323056143661345122352394852394243271469675721060874172633935632428898595504917712474641624372525869296545589385154548849960935808081331503321068754859122311996121235845578795237048209403124487622784840099956435728619236769660771381914826752010386254175648231772132052733452623244410926139056001711940802300272372914437399369373372939713193025384062337898637727831929354109267166258790045540639944434516096682556916487308418989926366779822400760903769059577089651743979625595358974620747064247243353616194718704615026898591549571172225077958090294021003892694347465433716169254321551470309538041080120330146326707439608325677477467608382862076584553503883877571553426834848956465731763162956826848846441196328888836568135188751586103959545924819287395990080927024611098857333336752471492305086320792114492197864248345812828488827635381900717519043603624000384356445332110392655739958945313952991717439786859805809528002254044092701693)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1862194608564346372147537093860866489566221,1763032157536780691038927045649,2476113429001218337484919358620,309517775202462680950523060,3675253993133491395,85080896392779479539679114294409544964,11374692338910596229381475954159636119389979913,91354914548272297362610000452194932496421737809165,6130712573030955904803698938662033172344082624746037593448,2386975699329657326732950685034,309520579305700488205845869,4341982467162588526,930964861716930720564104907504117656496488217524847990,160191365525838453668683377124073620857,1393956766192847414975705915085064965113213,11419293828651806142326854143336187789579142526,15543204031988915808009475779016206640839403465593456702553684906804997741162553558527]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1183875368465883158219965934835994049700936612091706019596553236664549484446650613945895035418296647766614321466112948813003625805774482466983482538676627515481870990539543063718881119922601420479383274651389648860689609985825750154306588176419296682997051241107563052797398709299479143592170611596824858431984363208826609148266962425587967040367293019854150156001349798294732819477529810568062013401717499583476803667807516602725618683488425324796503228802354866487440254227142198242509025653883033415912762832848340531434300366196774757460205224714783277103873189057371068566968933863895674407336769029229488441165240831716289873920400590097569926769622621653355171605194717837548378589968105296983872546068029080615754545010098262953546265132161707254500754186613851644137311639467996047384970235247436133124926605984160592101693149785649089838093103595067112706004633905728668835862371511753441845868738745974137552472344057549246891437076771952283985213033546732892628040573741483527492500798981004985515239680524734107012808549099044956051380150935838611085430515309614672549943503390565813059217584862766630950966791194274203952753891946488558192542049991723127773230247456193340410390730664152856908201742378247658206056294531096164379890321597267614693570857179977161664370191881996959783781764619268125751077044078427068927729427386070732580291082759562519924186248450779610975655703443857787754234967650703237668928325072292489880685274179624226068084994605852077569237438293819724908856411673078618397765008417334065069465369370167661708104712843448508720736652521074963967268371876391309511989059500294142182626304747717819864918854170993951575971392873377476333022883037732860211785023290736149723441628252157403630953843576523302127817121305619355829763308530627240383358428268020296805468657193516936352881357104370922130200011492147113763609257810534598304120331251681878398201143646576101170374772578999050115102099907009556886193485641273462466236873540679271593739907574204736994962585678350767212640148324250770614800094286421707331758083618146410660309448264629673725694532279629423752958845835898331673631927205940393294402731299988338537059555103238852428814268245253487716298809398845571180375136108118607435743708574963527351449818788771454082729959380644037932906432410788801493653134726185704276617847309919551810205198609850258315300060155722584461085738103067978126704363383213159947755900412680660947646555970172145096899911873546585673585761089461223541327583153970245281717674907371658884857399730917431316296982086560944955728756535401540717175982106689167800513846458046880442217060380357148807704266113023969042142026157992484895638018077619380956005167974182210400651369085425366141624871729813743974810548941448573913586749617765317350085006817862695209412923385)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [169496124072522344049376725302693578256,309520579431865049446630930,3723874771756449871246980302357,11419370053896082270756466032342572712672019993,85080409565427763549958279939491350140,5068881398580606905885004215513697332777984059457871491270206786520703,6130712573030955921137917164864971876522515685001051916042,103904890132227402435050956522069185550373322047155615162535380214349020799402614452722320511094474560,625342957665134049743554962187517752362905167693004361157224056653,2525669716936785051346493425486,6130712580704196432494173519369874712641244571236329736138,124345866594767907063459464404008948860389823566316455899196819377917669830537054791485407,8344693550998672492343454246423611619222379776943700076121305034790273336577684590830721850558450,411425156286624487605379061437997738250712254690380889547909777407]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 64247012913655914514349033885661817085566253451416894541446507316709955636231362880350035113854558607170523008636641062469229411570725200324044282008054147508222607527374558741064653730608628690590825592483194131133763500973282279216599240665856688482812414936558108102927459876991383726810324327143557704622451660656246551640446623933893496576509737873449863102925856163281027440069693733578454729927895255528860523693454191880461631317357853751793456261204950654613145445087078405198706376634615159633034817872529202969117418009613262210232322948181482143496600693628040793325850530960802280547247561760349065563185535901509433391704965307212094967133995845805129087539001954965035669345510371258211939589468842926827054379674541563775167408000024703130504628228306380412186849577729308422421126279015830196146826826291765137141045698360609922656587150164132707945948530095411512095549798328701591504176690118240166775010065777205579485202183208933753436047195714105348327804620405929255512493271731705460955289895960890122051956769140038170812066984802414243618054063652711402536478486726680837389312607314108449333022187050290261678518111111109817512359730135157883919876131067543976660296535404112377486348969153529737403293590788843693091379628624138164531863295327940400150705541818628626841219223344617268952150786444820815811904490954996051100233652556177296482794297796618830692286751366279137967311601436633362281530795414580099691662757119343264328289625522019055048575610914348295495478952205100764599410244105289205184418507070881544563527243742439457916628392250847481224524743560196365675683789977434525112220525700821781883897421450230317154871712278580194160969339003495075840847679480477449999368276966004320521513366797926239172333575079809064979309707180172755579585943202695698280689686374536997374163990791662431940052580219621356943097231041682481512106954890204991254085878776536635885478819743795367514807123428205365710084950922690329062685350866171644355256425399840704953312699396782297380715920444631978439321912255221477258552264838772296700918866173522570755635022235404500448002018288765193530981897804142948313481735826570830807318435052235254922991228098967557393205262068284899315029496270267883846709988687319759354419675981120023072408453881253236598545754120069792828900905560701199984734669588764583608488752737249925994037468123498506110286009081083308293490878259889276153569111839611306397000494899635473031643249520590870963486291174993364457797207877757670852468556046594858008280959712730582628744614410563855533247641180887003063334430209450864432378759986832298457601362266462373176202096586293708993271105488054674203358329293191062964658941481713311233962962905643434926395003624557985274266235437410608041418172662680)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [229719520333741153487636573,4161768112786196574,1897368297227240908943897467368511672348099834589564313803850268317613055567972482,19798018802064361204399836962637957,113277127121055538793767369857340445254305074104460,91354736283882795345818519691771259018677877098641,696982703330828645150346840363058431248533,50222797458140737791256436960079670882852424204876157856401558,50222797458140737434400943018872289776335227314802444637718679,23192462795127724024754856032650349244494820867596515897100615367288550935505596467358,3783299521305122776637540649121,418008380357002566154506115262371933504197827176959103354426509476,3424324652889391716132322884015571574251791826439362721652863536973993,229802537422601398934919117700263982079584567861756781967030577977774061111470,51428148128865835385909952048329627553518552804758780468938930,3909388382436477108,3909388385120831671,2535603467922793871792566585530,3981454775251781820,3909566506004531389,3332927624226425024,11151701206528661541237612267061866290004773059,3333000207026243781,3333035391398332615,3332927621542070474,3332804476239759563,3333035376365947085,3333035373681592527,3333000191993858257,3333000189309503699,295005647095979992025811156,6130712573031223633532785459794645265554302921358379206869,2535567196016494986795332618456,22433925260088940873946,2684330109825861853,2792559461285120222,3441027209422129376,4629977526081439971,4017487967631132902,6277850113386496781227615493225794804356391260521397635303,4629977527157016810,4305718348078336237,4305896475406321903,4305718350764525810,4017487970317322485,4017487970315487480,4629977519638989051,4629977526082488574,4629977527156230401,6277850113387210405073968473166323947341116008089589008642,6130712580338999472693800914434613455968822243208784922884,393664356239621,3441027207812303112,3441027207811516683,3441027209423046924,3440890868369672463,3440890868370196753,3440877673156921620,3441027207812040983,4233759698275748120,3080783218087512346,4233759721898461468,267204780931648221076179231,285334240503047353600985376,2337477442784965238618590202149,39192742182,499224186276135,91354736283882795345818536619832489376328374176041,499217473882411,3080783218087446829,3080783214866221360,4233759721898002738,3008725622975842612,3008725635861006647,3008725635860744505,22433961288877906839867,22433961288886496774461,295010370147111172987046206,50222797410245136437408283887221295721537922726060208200239423,51428148128868027816815480755831637894166464623292579514566976,6277850113387210426857358490682293564622340027743978801473,6130712574492814506519565904201818325382975018227535071554,268414002115584923433716035,309517775202462693835426116,6277850113386942796135575412268748558474189551518321625413,4629973128035977544,4629964329795471691,3909460959331109197,3909566512447375695,2900529283440003410,3909388385120897365,3441027206738299223,3441027204590291290,3440890865148447069,3080589700819732831,3188689286016158050,3188867406899857764,3188794839132424551,3441027209422653802,3729294964137347436,3188794843964328303,4305718350762690928,35272498801250775026033,287752387290181791840160114,287750321146750349220465011,287752387290181798282611060,229721881805248148834568565,4305931677227501942,4305861304722606455,4630226043360201080,4630226034770266489,4630226047117838714,4305958048055642491,4305958048057477501,4305958048057805183,4305687561752758658,4305958044297546116,4305896475404487046,4305896471648225672,4305896468962036106,4305958044299381132,288968249842247635700238734,4305896475406649744,4305896471646390674,4305953672291436947,194659489946288528196290967,309517775202445088764479896,309520136601859309996362137,309520136673969689182357914,309517479982482315373726107,170160331798357776193913308014047152542,30845982844473566054816,50222797458140737434400949665255845785462382469908745747581345,50222797458140737791256436960890997000529024443638599806241186,194659490792965258141944229,2900637035579525543,2900637044169460137,2900458905568954796,3333052994590624173,2900529283439937968,2900529274313132467,2900637044170574261,2900654636356618679,3981536154948094392,3441156977833560505,4017696894975232442,3441156982128527803,3188794843964262845,3188867411731696063,3188867424616597953,3188920201175386563,3188867424617253317,3441139387257539014,4305962459794524615,3188867424616663496,3188920183457991114,29517979400753062627788,4269924866682538445,2792359320372529616,32173914217384145504722,32173914217384145504724,230923574609438721526712793,4197796888599218651,4197796888599284189,4197796888599611871,3765464540254849504,3729422548558629345,3693393751002728930,4197796886451735012,3981615318176516581,3693384928871467495,6130712574492814473844482500490896241143676534460335671784,19311171596151813776082063695727083,214004665090040764055341550,2594387858308450802,2594383459725003252,285334240503034159461452277,285334240394947768404560374,285334240503047360043436535,309521907561374371651930616,309521907705524752689809913,309520136673969680592423418,309520136673916904034290171,309519841453954130643536380,287759176700890805498825213,295012731618552189046376958,304681924313996388203153919]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 15565745816214741500982531546426500883655184710925268394830171622114335984748103334826029386048599039676382486031645800605105695394081676410288466992434854492572459482454019050427846922932242647033871580001793373832680048480718843372676534910191097888869909070467321770554747345427386569019328355021432092103855082159212584753040956971208659603444918547706116487069057808330695520451121602202815936117463177505271220300433042074418693330508069308071580317602203612798607697422373740020205652212520783344666958823998461105929867671272049856794973959347484757060527589304049768052922782575907977302962697909859110988945315128402346326186897801880605177539857885796488355989249387576844878013007683261081087916862732242209477601457831456945920405527187401987453671982892212899400612885794721967871421216576642652647183451213511149559037908860525127583202691971791208268255754561636803194761186561759352412871204698322864020726938791744834207353169525472016727551336590131476271329673612143842557636468194361300336753949638007534661618285172367000013178802459954410635791415986113140460755552157114142515608943123141751918056744903428468902196236163776121324059089543088519204192838938729482605355598614272028502830354839240632430001572178287914078216816465899301233211146931740354033166454417403761761514755054732230360033497395448801739029162543011700075331461754402546652591730379264902024554104483720155503052949212922310130191160613568082130943914776967294255355266293798821340243220356942536760902403317940503757202266702237745961352173794262897235357706473000790296924797222929012563643926620962114352977243119694947094173995144224706070618859215609893011471243035612262187379222146496285653185850590590361223652161706265622628397754869006244076644488551925712567938415458004077962352105605809864207438306689888325943831393937591581074687749422369984811729932741420707695250962874360798155714434922181135687245112325518331266796216574423560767337072509459325598767444535508456211494527515435083190018769706291686266973575227134249383107886421885867567605816716619605771174349260818345746126997820932891781753846088976707844206985213822450602810551510942477453529509519259156811191415552895053788789134238895047100157799083743694365214077333072541438952709242158852995251731122155012868295681536837938891739453175912487252132531974608537631835443970169750581823309992872446894550195715365496137896897088704645770978366690901850710445510746545675328200765937542217569493205975232801774993140472553423919030474318003662094139043601453036823200831721467735634767985841650592360059862589016402077917118664951058567534457635329703859703425157280423053987504970940096269456482988998175533583930869805762585409662457756850466680848454118317079979141597015637047379445277366071351829373699527905870409475736681524349354003177757703862188705136185261504451230760142551500830436577583482145571045808382919888724658032386369032905120613932641450773580268799649322989018128772819147087100017556634802841077355467761980719081899765366097537655981434459214010568302659305019222635786519882989219032829276591201179552632090564323665310724723656293588489653755117950719184780623555476880635429398289961810470769390475051928968776179194786386203112101894593487253615580191749918463662538315007380128185416934842224590623032834911939598063399459075455022289312159080538400594481292347196659035091088516814364612737629732722134500391894976613098545769434738914192763187324016829142259855272565823663800717928)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [267204780931709793727334913,3675247370293922307,3675253993134017028,286549955228785299640732167,3675377153470548488,50222797398269590861360327017918271350279029553897178446580234,6130712574492814506519565092875698228865061690271766039051,227304030166014491901708812,3332927624226490894,223676071791196135663323665,4197832090420267538,4630177654647835155,3675377153470024212,262366420385347147490052631,262366420385294368247564826,3909460959330781724,3909335605878344223,310712384565024142766688804,230923574609429923286207017,230914424916282972291713582,4629964329794423344,4269685155697150514,4197618765568100917,4197618765568035384,4629973125887445563,4629977527156755006,4629946733313411649,4629977523935005252,4629977523933956679,4629977526083013194,748377999637567859472945451986038318388354763078650444,4197618762883680847,748378000485039747781826423361679547063320958295755347,265991427100947728428845652,3440890867295930966,230923574609438721527237211,3441027209422916188,3440868874915891807,3440890868370459233,3440877673156397668,4630120480041355877,3441027206737775207,27302334280351075650152,2900654636355439210,2900637044169394796,3981454775249947246,3981632903649839728,3693261768534936178,265987294922175630145374835,265991427100947726281362036,3981393199377566326,3981454772028721785,3981522959197948538,4233759695054457468,3008628865952598655,499217473948288,4305940475467221633,3621331733416987266,499205662722692,3729418124473879174,4197601170697636489,4197796886451800714,4197796883767380620,4630221644776753805,3981632903652067983,4017696907860134544,3981632896133646994,3981509762910931603,3981641709677202068,3981632896135482006,3981632903651674776,4630190850398177945,4017421996933466780,4017666091199187614,4017666099254086304,4017666099252251298,4017666099254413988,4017666091201022630,4630212839019924135,310712679712929322119514796,310712679785004508343487153,4629977527155182260,4629973121592478390,4629973125888494265,4629973128036502204,3711280565896334014,3711282790689917631,4630212845462112960,3765464516363569858,3765460118317058756,3765464525222464197,3765328176921725639,30846685441210545359560,252695900209068110097992393,4305962468384459466,4197726519855041228,4197726519855434446,4197726517707557584,4305962474826910417,4630221647997586130,4305953669606755027,309513052259431098070616788,3711405951026449109,3711405951025924822,3603317335175973592,2720363305428273883,4269658764196858590,4269929247278516960,516831403264737,516831404706530,516831403199203,4269929250499742437,4269929250501970663,4269929247280351977,2535581701945684806197514226411,2612397857966017261,2612402256549464815,3729299388222098160,3729299388222622449,4269863279802075891,4269863273359624949,4269863276580850423,4269863279804304121,4269863276582685435,3333031001673386748,302259497341677324943706877,411425156286624487605379061437997657081479107690122832216923261697,50222797398269590861360327016782258296125231380468982277425926,30506952683683298844723240940555016,2476109802223020645934395443979,32911261507815740492557,25476301080086993326602535302843150,20771663609231055453000540010466063,32026574447594496019217,3109936302112919674937719311122,25476598186909184560250471853771540,25476598186909184488190675033967381,19797493833268498011596386853341974,27610274885750320686396157782487687301296307951844811516154375358972939034,11419255707056040893447286419326240565765131036,2535603467922793871792566586143,25152079633250167951996918132886305,3370394884317691761987037207748973301559688293195157190417137215884069,273242325795597270055013159,309521907705489559727786792,51428148128860719773247589322923879681269312150918321499949869,421299389471627016383380910270273962577657319974519587399337134897,302259497341677324943706931,30993413601521029469472809687665461,282921554708838234358565687,6277850113387210405073968473166323947341116008089589009209,3451284598552034420802687848585871376511145679654844693611782277319486,32026574447600938797888,32026574447600938470210,282921259560937452515380036,411425156286624487605379061437997656992331701594778766552872504136,6277850113387210405073968473166323947341116008089589009226,27586226269962689858565979924745036,190097696554569052744184814922351070030,6277850113386318331696591840113677256314106387389545597777,2476175084216883655499779558229,3451284598551960869999116240986207452358615108118808262333612248681306,2476175084216883655499779558238,162181069620806584761092663072309300065,3332927624226425700,50222797398269590772140998711017790004310825024248710054955881,93547256490393620671584657754330982757882473433964,170160170093738539136098843215262862191,3370394880300027802463265271300076806730238262179090087843786985818996,1881896163742899047671037578104,6130712580339445487597771364608433810587489961532437711737,50222797398271784005846131312384489484802446703449701959224192,20284271641983518705514364271545221,20771326846014315668791144641121158,5527212011659910106129162692059940237868478378546293237324104197950344,29517817290953390508938,34387469458657462340492,2535588959633159713592530455437,51428148128860719773247589322923879664335348575129151930518421,206045836355585378224356339145839987606,50222797452149311115231201940504229000471862081560225236274074,2476107379353867178169757158301,50222797458135621821738580293628959639651144180514671910603681,1862171343747461118648444225442476274469796,1763032157536474446264265853861,2476107378171798227236154657705,91352238420720894773425918459903576767573617691567,1862067360679286979201206209458,309515561250812290309245876,930964861493596565605001497168629137781083881967733685,158859540529910643021247144022458846134,11419277493765071600002292843221486669621251001,158852969029199059879975741917513632699,11419282936956148545323266902971534709932051391,1881896163743151249250170325955,309520136673901510871501764,1897363773435836896665180552650143831424907376136013352299744945989036307390122950,19797929663123696977594531801910217,113276769737390194680819037449463203127264531696587,29517817290953391623117,2831111181045554696560455167632482459510305743744398510875013007985016538366888911,411425156286642454575891507711054062576134168373923397569631734739,3370394880300027802463265271300077471344186622528345289160771064548312,226183371864056752428479127779150260691918701575664833398957895643685130062813,625341954579456565609660430370503884986625710593552632886595308511,34236032274962300078744228553483875917947401698196953656170334487999761377,2416732204175910064960669371363,11151701206528661541237612267061866290004773861,25151841972933319627368716083612649,25962752079892577376419072032885738,3723985993964872083059496471534,25237776137969133472752,4089589551531871218,2052664329748755115206653801986368585321467,625341954579456565609660430370503884986625710593606623305565621246,2535588959633159482662605704191]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 558874910317264205409065540387272480521105763502455719531984294487389335343856887441358410665041293446396140547807156813842782025715802215680647732934171211084628444841674259415217008020363464635507704826546867012797439846059564361133071212824983225727583665954757549652769924307824984254506342008567513437363569045419976638678087706391458378736245166656095451187145886332782145490961063138976799594808531226711106110767038989932869335923510140229349908269138307980781697264736147358552038565868253376004556182556159925605241310160709514925860759067512085151923652938152356979243708732133679128275181807736586108095172950900091287499012186017154990765536806624715039189604367333803345301999122856325886239723327538348184484032597405499202088640765098836506598072127685100283017960091730185770684185872350795187181779171999523788679915874444015602821740995763091687069322528777264890439368965099700677849657133915119829524887191642556631187815868606226067173501719580799123505742605363376952426922620401976171034860992661831964374852032733768954736104410766007567177072582317696430705784870379454416701996619755851427565925330508957731293773996395220908072709858212568188100307027077414635380927345801787424551196060093787662075445527132930806146993968772228933362233903004820154781215188232229970552573963169821125473699818828892569908819144005260059262053788218720613612056943642808453183117686625345388175268869574879722379741633981043125214901026299733214545642263328714283462258648051153514457900904386020637158524333796852473536976784666198784627289018239983542331902042620198532315277332988357561877270166636895123335551242149313236712562828395918802802707518623884702497873666684181114064113948275431080374090332732535893266942792869258540677784878656680274689473786194252127748336462194578507535410377844158851475934818369328384292331507495516667499213606217649402100124230613697124258946336705347304774232104869647518337382490700576510814243234699856379675879225997796668759038467144253854259804498077590351321519714476828444147854746996168748015792845617578870999657885076981799690088963314576111151099318966203877764163024122096874400095585294112764739239564201555206396291008661052551190180281786075154196926841046235435953914620147012737684308899437970616527760172898196602012907416517890221732554106402350596367173991351330206535784210900473303987443945804026716673056857009361622212871287724845133327258704522616020897014692952643769741209678266761100843069705395456318543067393365588879755203486601218645185959377491249646127842303550469190966980480707254019749970250736026203034602915031202323587376098354144593114520711406742052927532180232470855700525641952881975050362550912393598252359734490343732590328229378114548168020786695480394878206428587741650404352775786452207327458759678238733071573332329356044857133990870937035433262578911085418319834340431122397647807500350929968206267109648616482899907781394802282311400262282135265292394168324737430148496619006632371213172845834047026074255425923780247300399874948796252720826631715608888159423872017052014372241430888008278997186751150400945255069481026070105810601662699708408916632572068866923145534177156444800704614072698207794863226886296158394911758366370130767107620417844368431118549970848578318534162856310784977133357933280014984509217673321521272016262880818448286097702714707657373431260744620896025845660281325481540775612667949935589253337060743997329116577902998189532299504644789142090384446278818374949561339616000916232004197611168607402701305876850785068935501968071577327777806539978413210316315596)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [5575828793952338749215623386406777285230939224,3119722547176363657377157434460,1393952112677739308835643495182450819910771,170160169955019124936543673270366162040,748377999637567859472945313314990745329883969939459287,34978954355660457266393,2347403937116246814981006707931,766339125169228311974519332094846363050459602366385413,2347403937116210759795710053677,748378000485132309904325783544477465357627966673800495,25475320552990240451914939197476145,206049730578229280672846980363557883189,2367208559893173670125339954487,91354736283882795345818519691771331208213310360985,1897363773435836896668595295994194185760423155217268817382136583927182864499592613,3370394880300027802463265271300076807054945002072352000457360323268011,9244779436511348947555292360749444049354013621153892322743,20284826326184587783446116536700345,267190907484909716280069562,1018639348455099789232146712481211826328379447420977912986956387193893018458543450954283797976,170157411270048318140243933627679722972,2357306246882693846941050031582,1852894180874681822806539532643106127934770037784511874851750331594748532293553663]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2131912155888672842261624597973701510646716021528983314760832383456952159755370724506550854179657092570043564421923039008312757091579998472497366589334225839271315047457343364653780264139356477276584732121228978007841031291130778077799820437668788411294695476654295376908615146721798610780222586496783211401235031650024243658105636135792034538318842406414223656681319332227300628889086236760460110072884813172330934508090734288397831665223523811325842026285592731341134968754518854534357545911763193049776611931086182682596604471562393691543456256299609423179130248675724604329367678494966772664290750516885385970058764459562363145219001828791805297894770273731994308552768495289060691879036496000637283493268056737297516052426943978056205237634560324662149484117211501507307803784562369727080647462866065327614900525366143157594062312614536599773711682633324207072993736931125232345856902115191664956118901620552823736411190739921400869054091585671150008056581484622739454764921111529677250081377813501053609770576893781224491931274469951697341609322511859054953518639462021841710983229306654014692223625548223424346267508609366495358031611871255698034892677980326109390593291297786030295789802288114304216862655711550210005334743506255079563928757696221095965310807433760957705291409628725817679479033077396503619636109432548568607635114974635805508178540232236512606640470561245295434269806705250519373266000912992993383449252713953985749604739871638840523674818055643414604824808750678291660874587459026616298960138932021153028152508497150858735678008911849161033810130430944752443195672434297049587753749489116999515662021425785385388899517187816973505861925629475335147826936958367061600090821788814525936667293503835858363994344260789420550972727800932773044821826798276180125259508046340451634241508038740543072745983922995263636507755258738152538589359452671766375880014156463302945880133689626851915639221227498964663388872276747403235481224891965355358092872407118153066229227115096257647600674479063860270898887822775154432399747518910888669600479007723991843529934465747859197844957152871789236646495071077601389557194444474763804866484608818761030428549621374235008752230145593293126867528819208528274973721429754648978692496702245628862517628499350420215256084960139245071775327304586233017263489620156451443524761507354107520275010742364442127279439039084224593446047172338993975530156606988618885549852414900840474319571976317634327133860088270254013908636564287149453864492643446420430837375725747916363907436264285586107171280560885932555432507803658641651171649465371136102591709187650459047474997261867992214309763871012552005291183318768837748823215669919786944709829547127731968720333376124473168937493945518833357048693321029820464202671186578787258520444981404967508096747057426567782498244535756406191677158400554684749050841650821632673641456478006144)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [50222797398269590772140998710693083277722535150857843843255851,411425156286624487605379061437997494822201068370492324879254834760,252696047710892739140275785,3723878398533872699535383088715,51428148128860719773258480354211244083725159309423531410476620,6130712573031223633526139076218814590217105763015774064205,2823700487334366469930793121757530823048241217610707193481193579849522582411365974,748377999637567859472945442082518003420668662428159576,41524357306890583313725696981653522556152357092917402351957437719304425058,6130712573030955904802368006716038814310680126765808635491,154865366161579200798224777933210766950,146231307326088609593272091563533422184,262367748839148635733118569,34387469458659610218091,51428148128860719773351037158013739345787196193728701985148524,374782205260624452956704365,28272923431334449301141210684927461019529349771047341016880891834882739826,29046718226213709979128291342667383,51428148128868027638365948402706933080768511988395085877890683,2476109802223597300208262073980,91354736283882795345818536619389443158231104507519,15543204031986928105061599092161956347012893839856078187830200733615624418800162197133,170160494612290982733039075445945356071,19797612675508432251159261955673909,34536232504485276045198,51428148128860719773258480354211244083725159021091999114547087,91354736283882795345818519691771331217009403383792,302259497341677324943642609,27610274859417827757779069102490223754883524142376924685506668930546749427,50222797458138545181944946664494984249083643340377232101756916,2535586537648440792181858521077,32616077573839368638454,70000367886606385605939608717890557698587353696607578058942930612380189335524718270323290983588351999]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3504849988159668495322320281624574386674141740394032298765953880256899890845602090962685324746833588637911093295878431730479248611489486279039339642609598183133710880613597570635727646143872176971525327280738243516624696303105900648474630802377736931467219029792226841625212743579363573002668604475442257281188961648941767583561444732198033916353228813752583441424073661904233415652174874653975629478106190652427672759823618481686357403889844769237272191716459787292619365096113326776666743459796256444765443846461294893353081431752069031779195840540509072574330303076093776334465758050723475663380002936114870446124430561884513472789244481924195861934150954435274914390591530751986232564971761750013707428541163869794113952713954354982874096973717756752450408419249366053891392960037428205421702514659729649957135671889664125769756198109648300211775645607182906511119650697914951306903165594966918354104154817758399228188324093926544430278260712952864622566270160464817134896045774088463958404997744092914767016119347421577686424706178776772303366753744957135177008854569983040985420651164582765609200940297244853910722505886350304560653045013128722536845528660556378215683483987799083591528153400622919403634324821148582124514773025767017598983334390724690078658351854670981796580624520840184756245826588724209272839486560894993514156578231021390927180351463545923120003102525098513429078748109290218883913869062254213285989823128391297413014457769197340777622766757964012878948954745901475381118699272298646872832728614716859430033853210217811793781150793871912102096507963749954547009051634883952528636036267222171775530531804105039553880610624425109042916440615595030705485610055035955806585443065695883039485104373901166635678893757575307841410661602027481946919427178472763075376455220417248131451685081340815613192092841161174153574916490286112199681604476568558068308464838621566377947376449537707940938397355303246482769159974918905095227332729055806566869636021732979026775115135986792260698062071561626944005473163774753538247024840454502402224509649598020173705286503719546813599207660471016355172574436580792612707622120175464532903976319601362275981941520364653965509902227357238411794353456962695743973375333257992402794237920178136264242547713272907213158267103843464821143920794872441015106717843476609704804106029827715175486992292573529928942364621736355066087909395149860028088057560363652739004574142444974207468162970760727297878018910891286900363198966106585965847872801882638071243058630817648827387055898725222094928720343758713502139801486240395668202390975981672781463223697378791512925784243706267607795982590153161472211875138783626428035268168793026319349767009629234892391064979604787082656147709445305464380152240860222339683613275904328828303118889658664523033449185656305234942243330128870931652898614465495086932770877792425633608587900301056818977769652851849201914418227137989455023069306363409302890122)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3486193907448908483625650737155,4278475537019274897607071059972,4159633293247806316026236194829,421299389471627016383291696398448552720688719483383070861425266707,51428148128860719773247589322923879681269313015693012838797541,20771366469761225126838818269319398,30846685441210545885421,50222797410245136169734000644021422002609605741256763506315503,748377999637567859472945313314990007225808496608563442,411425156286624487605379061437997251304530389944321020171436314868,318456518326050875881662679924390261760070616237705811581973701286420116656377,1897363773436106540569113207964982225480074768604779100620008179985666549739049251,51428148128868027638365961030616489948403342020629925389619492,27610274859417827757779069102490201976816666067085961430090349987299873062,15543204031988032424930174038705719609313508744131219035166447433924052028573329903917,15543204031988584524184832644022418452323375204832754534710001692022402898196918423862,691532202392411744558381065598637794382139,3188858610537910588,28272923431338466842471150498515163578158245202338793462976035451283886489,84413847951072157462176172469394297253,2476175091301586310111392453030,1852894182531141399124731179365224455643345271368865205448269556092027985023979978,411425156286624487605379061437997494733004097496991560548718989813,10250078555310702252560097862894582809606703239893094126075,14006555869632711227569907245027196160460476924,284086704942566253394861051451779689298874559815378308063091662118654525592063]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1817828943170418369636214906601461206516079870344864782213139628038411231076974286106572031959607289394685540538182234461803942332974299727219736211830161217562411720223760771953055358004625389544038127564836647920817368448818965921484889862345845819305437925967683528499239422014792686432980372039567373472443560987068782848512753479730043058029074049326513373624833242089715440396341410353764431013329364219339358527755097657956374700744211278409814195087831398391126009953810795391657836426614219335213508830913304966718394317105046896310665632131555037154010250673198423691982083671660376570725472649465869972063371482051578356572490706002464018649483911107605676439574090490911516608272389935593974980981925529429359084145036071010554355890645516464894759049148610642745546829302767197107928233796460056615948667016772203953903284531623326904393356218405363378105394491822913844246218952451681528767360804514971823610844740161054956668846857209920191186747545696874757090828581883309281023676697623762184959666957844235523136462552582639098666310940171856024278604636229656408231943328936473085070615083754224724197978933556228603150223895350618053191029846475942442105929900320121115077350196840953857075007261375414437423247473745085100445049806859266479305084828246067332636033212873572709388810693507119518045175656042730533519167473313116043086733405262429864350742179712294045809575426798600337687863656581598461396038563213560955762795251339105975804488209525536699421258837085658372226164569151372145955140496907399969467634405004108028171654608819392496044652578701324045918013307221224741780827600221326194362814335330905694136316698449591222289779561465505648040177941163490476729055439023105672106361380994761556621181500780435436287219872001774195610911218709629606574184938585933401608449594556438029047421094965146106654710544756642673391928001889126673803057010429843144001133379884510988766657173797023732003768808684145676112116457321475835351529468376958775294537771512768255304620552898301200878343011326647665710826895430328507892920961973787262885872031159973055178006284084465228134491290924305806360064537238715398279920670277320526085128904630287390102562300323834769012087774466565024944606964979161681667162527690958007955909581934193492321443744358711469893912807253747273835734729431434873386860985011085299507221956704537348020347852607051408251580196380631965890458046924607665636588586138045567517631431204028668608890403742666977541283568052115695382519075592667191999118411576628088736099288612468670881197946426433444235272918792187378615386939137271781040141586613061383452727318946652120650205339486376865278007890447411061326108352011377545291187384892780845701332704757076418307966380618880311514790875080757730282127462602541540748263264330854470545708976250662397528249653055843824584053622931817499738628)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1852894180764253881257890512008225592294497053820549444039281343233829922902397459,10250078555310702252560097862894582809606433023915451896340,1747775317402302949560148850773945526768159,223675924217243545986912800,50222797398269590861360327016782258296123460493103877932601890,25962752021863400093087530717991460,411425156286624487605379061437997656992331707497899008523949789738,30507051718885703715301507660010029,51428148128860719773258480354211244083725159309322375266783790,3370394884317691761987037207748973301397250699805188945544501353992751,3370394884317691761987037207748973301397250722779649458657914995036721,2416686261010267953937804841522,2476167837597725522666743878197,15178909127010632680834830257730512636800323232233534368070390650081402321135266091624,44215152809978762990677700075650505004337710256753,295012731618481815470363250,290412459065316439163431889911202634147927210013323209427213306841929130365590,50222797398269590772140998710693013942199855939717910371127960,2476165419746086293408394465946,1897363773436079572392311922813503457226644769546144081497987620168381706556854943,3370394880300027802463265271300077471506683622538697423354815747609249,309517479838261557001704098,50222797398269590861360327016782258247758162810494182191223461,2060182498991431284111826703014,2416724952245134482810535301800,50222797410245136169690444501055541879287032147602229731938985,11151701206528661541237612267061866290004775595,50222797398269590772140998710693083235404523708192810113585838,2357267556681097189959715476143,2060145019929569766572106338992,3070322220855733392577748816561,6130712579973445613840685355737854026730660893313518162611,20284826351574539293120050237428405,3370394880300027802463265271300076807054330916106379401271872265835192,27610274859417827757779069102490240074480323551031738737294276129570345672,50222797398269590772140998710693063465847827340433128326582986,6130712573030955904802368006676400558816998400491251192523,50222797398269590772140998710693053567162183390194931670340303,2476107382894056614918649959143,1852894180543290122172220490445619218314812965333549500849388392844879367257346825,116931282382737902494978272285036531909612973085452,6130712580339445487597771364608431390078726850969889035021,2347403937116246814985303053070,51428148128860719773247589322923879681267541119363260140180240,51428148128860719773247589322923879681267541119358860482532114,115098963622114290957009255160314224250896265270045,696982703330798934585419080196375429763872,696982703006072368314323423970137694262049,1307901442430308538487263530888292107779089291946010264561269416965106889661841810069472105281,262366272811394557813642050,5709682303023148663088691133232748903168725828,89162127059518079595422930888229362955247265207117,127329927430048675170727817599782716021922812972857313667540642108339824801066239590552402,22888920780714913906892082810255027736272159518070007034175958801623049062456358785904,27610274859417827757779069102490201976816665908629636401561674800212497266,20771247559810670703081429056574325,127329927430048675170727817599782716021922812972857313667540642108339824584893457476768635,28272923431334449301135223277157996330046797295011975534282131997975335810,2347403937116210759795708220291,1904774467147281265833680830449045007099429923945652796811055912476592762585600930,51428148128860719773247589322923879681267541155396455205655460,20284598508941172212989157650092967,295005646843743227984106408,1328619227699977012679094658399087904936875,5709682303023148643280441136107166716980024236,6130712573030955904802368006716038808554665397051120898991,35450739631996635640067369373926124591959956922809645355334218403974632377,15178909127010632680834830257730512635704196993346984185934092137904523205094985913280,214004665396285538716537793,4697645168451634574213134555686556147867885912801862217566754703492304802379786875166505468981372225370641362,3451284598551568518204983310221740760527156315363941335939174826136532,84415876716961412427884176114132702165,5871932139693052253701520837002131621660728967209380563632510040321141135061608809946886540779659284884444159]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3027401534712940264128280068480153732465018028223808761008999820545510739193142579650626542350227633282165163298378940906393812416812800339148060818147041676689839230375448566793122491359213146149147007188409356435387893923235744716188879333069800716452498799935287591303454797632895414119607570723556645095718988982545398606914130673063623755206936272185855721463992071778002898984248944432061151828799398048382378441990319887320492726010268364028725055085706438489547860863855991265029305730670610086415023918992049750131034617831713661386681217038062742613979350425318449846055062068263647572491103844718933426651043217805096788958256063553536036377419323272122967360298149140000960901418663691861403856106665342704726127835687692563793414108486689768361247280800160403521009665334295922275802867790833810562673371184198483012572111827960544013147476298290570130969343043448308657441810419684143162109935288754546392794309953919160003052985239563661498110951017629731832337583336277219904308360000888996859579270708278766828366127877511217406449803872364209973590495685499045926843717043264683805683986943537582622775358407074247258907153685978969920657391298173629941694947368239702053246132037040797128207167215671310264957125466172091995256182990663058355533951167309485584367011346701374428725237451765491377483567226784068982761988604882104583439393423781852477050319106203711343875564542642596237804425789049412320635024301301414178910211165974274739667147427937866270322635737543952648957953158871601571757855330492228270117167878910407148119929109333609335465600473437376155913043293359160107927573455844053915755559327216958417317190651730050479380732641281625763685584326082609824936343735639533339781150959201135762145270822825831737649926503454213012965433988347022350687355203743943234039859824051608312587994736104635426164145797990695038633828583022397320561943305219115705668523013376596759090351756856610307293361148430841211178421843966958150688094328148152465214066757131003551639666019255995494606259594781505461237854358091545675465223325015477534833708029613644241707468808621513227657930222394582536653250956796442762032131504191182688623474175747436781249675684096177959454862391451715321826810296347049970518264333039754404134903156927728764069947046124609399787753466844897549719125015515845857935267914285993266848269201098846584167557239109671841591162402969088272155554251463535008474970630260499076096792077713085635027343289517953959779064789909929005063184180896824640569367941482386499425581797602498756608505902654348359330847944493767206107314314424199007817674817087015061735961462652444434101663664613789646884718846250379722558340147823997124335595330156329674766119678595771438293262807394946224747068237018453572173922350173032692052152572172301731263303951499247842322647068156455588222634273303597936790883756669892320813708808963251620615303319866419981446690551503259886122268009599148545858981838999917303437262087022726497173724)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [51428148128860719773247589322923879681269312042827531322086537,51428148128860719773247589322923879678851018744677978007557354,50222797458135621821738580294034607831724177588993616936326506,748377999637567859472945313314990006216975788844996055,85080896363045943397690506594724337113,3370394880300027802463265271300077471425316237973804138050777047356891,422944894028948222424599220915949772863844469731918778405488088574,27610274859417827757779069102490201976816665997796382506600859687573280255]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 36789284446432348741104846676918007637465635604865045521995697693781019582863833014456865111295793557215373668003175014866835586071442001398461604730044150238212811357532561006328606873992636894070902235512119225857092145150376253638821159258403447712603307474343316982216984236636539068157964176117687840346895566042416034637589135440363215715911678498316426351872671276538150744641817085992185704456023412779091226449137767244011245854247439549851297267132641251175794264742983166265266779476211483492099417444044477554159132396003234323651093184603356121457715242365791905233163464524678199766936640525145306439351854986638886437664167589711650413270211690408555147252387238120378213946966731997927224278123154326557490414262956713248335404829311277908047760809841979986263905593316241158730279115269719101287027675514872872345884310215292894186309241492029964039581482607686191199265212752996013725970985897148364056579794090328709052043181583975854639923245848592106551364331555390986617988644334735562881380944613626961088223521128834737837077589876767912703649931723223540877802803685653785180303334623415084793905784880583245189132478158776565426919285141865159570820369696526816704432262166756676293800098609909349437497292168068722564824059749320628244174001546838805451972928104226838086593076923908015093484624172459323049153290293979881100305578347193773726278554449344180757254922082747246637961890072109625503556631151622072016921258270596006432128705317950083006870687659813778020384529489884334403614977865855521858100233119680732977784655316628075184453119662384825870256702912295741681940053950124716209202288501177091367477224230577653000792533489487016595521028771695757167863624886725780265308208841108939315340052903214077630799108858011935080181372175081898014217909590544517268604097659928248157903497373948432040604955278416674008652120600305959747339174432102697818444056644359998342839327459862732612414906427162964984298020367068628107789809194442314545935320231734777625366808822276025440380798923836871295164895187607862436201782271287221171518273467021118606679186588969304244070025543755851798186074577623278068396559482540170987208014723494574958011545271582208640351506227561912521925188613777622068925544215524172150715958214441488696735735259672900347449160351072301369390198733088852077909179396688676294438419107296003870246547526804429784477580405344023699281385260023666514569205101595878072463160012494475987983195332051992285661768031138437027343492936289123537796687783591372554395837066938750231514940122384870975596408375306090583944669945778105507240515246783067524539471814273817875762264630372496512223453153164305729657596495876386233149948030490951823775224520915555408265559337871172007110566518041907661198179765221409841141042899043573762202094852)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [91354736283882795345818519691771240993283177371482,229718043531108428878305117,103972638541730896039991134,50222797398269590772140998710692835647395633524388911765215074,50222797398269590772140998711017789997057122532608345330308963,3451284598552058994611061956678480033785550788950184109810102201636709,411425156286624487605379061437997251344145679831314246087057299305,295012731618618142563161962,35450739631996635640067369373926102801260321185497353007818393950345975666,25962752060549764298613802255964019,2297541233840055601110429981800054387924552731147516825541564002508476443303761788,27610274864355948907234363743769849629565022305544719681109157130358380447,19148615211293549466819569906538400,50222797452149311115231201940504228998048696807159062879721379,295005646843743227984107428,6130712573030955904802368006676398131224685640384582145960,50222797398269590772140998710693083281352265097652201477265341,1328619227700333568426842578364360375818178,2337458098200855847502739822532,411425156286624487605379061437997738240837753465672998513068136409,5068881398580606905885004215421128564382023989193897889109932267689950,14018950972702752186697479276185675894542065281717935907230267754135468214323533732858202034165759]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 162543010130100117490661043274129969171058140527864743604058936809921458970916175095707962601669299727702105444168658164087679529426084560828163629835017032887442461386965101484913526692388548211709213126558484794065854110951722620226143236955215717481733755505483272673323150781126863127077585490777173539754521424637776572232448287948317481643385142637276808807527354113593305711288087374515155760855233904823597876651603621183935031844505250850287691973180336166977658173215804554030409680857829685599837583148480714412363600052370154932942505971283621024706447401190351186211726780795063495120946264474800178447016332592429787009463053386553529865904730295729124800159197732487228995906596787240169269232674817311302586477725627898659585731423939610922045843485581459004870556563667659652415366661644125474150221704450683417134719749727765998623962975289207829675267126101830001985786605809674921614148848610370950293320478916163197437507694688177846232745895900206081110822552718698809234116481495569211361210677056579635204583389271605521301823390501290835410998874326503295171544098887242260401016901662885293324615040390327126430414252527244152302226808472717175251155347894340307847426359877874379223786490623220425310269752569540532546928188674449560032228099877535727063644935487926231437693387131358181453345496875526482817446254262071708049569010059199112491793477187604783904934585183719377980623621645109148218057041669630051566047660719591682030282784859736366117742025957622113406501734317053460920609751661179556320788976968079079888250640691636224270199996055066982167783491868756218939381238275363813424969929528096808621479195334009163204669187132799602853428290849827082348643830542278773244206921866919465841456669077014715241865360923694589314308593470814532548569767723966038941709509644571140561279049435923543268832252773758766861224678644681668065007021584539674202685704604591128835743506717626762817380619440997989121423725103325761627427243300975289656927778467017743906967196832169017174205817526423921805143002410675733156175911143787729229580319099346058971386606895897144557232502923605948845054280521242706282134501435880408952292368324923321368029769576311675757503372709793070232518786889838464444512591728775877178146672305266420278511297078864602582295502783682990872637606920349681763538475391328052788051826637671766516373589658568148125475506510941844315704764632345264036712637782281272560550775216471065008434372523396777330560575632973823936531985755198360208364480090105892884526001685156870385799570659665813711130172675143476895611710225788096769476157263714465068074933303119274406371731543017631620393749841286501575748003709084453408323364363640650522775718696692982875210976802274315728416430089643735408772404738692961495577597026035251629856174901806785766822296866122977061934626849946)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2416686258943908358509164386313,19797493833268497939582762273888266,2476109802223597300208262076433,2476107378171798227235617331219,618759936350171741441040553649580539448939170229988070388949211158,287750321146486438779934744,6130712573030955904802368006676401767743196390056892455031,34236032274962300078744228553483875917947401698196953656224379883356838011,25962752079897299832980531294296214,1020149643147435606572920232088,6130712580339445487597771364608431390078726850969351968921,295012731618481815470364833,323883609860478153108800858377043728355496557639472617848825780696819907057827,1146424908415172569414543294023179694298453340359055529,1644182657553036465352971016362,198285382051460286934047012,31073919300012798323253779356965299,226183371648350844991726134087600002213914876813672420888734368518960143817178,6130712573030955904802368006676401767742763960929781176802,2991065046630411327740558432740,6130712573030955904802368006676401767742763971924897454565,748377999637567859472945313314990007370029237800688103,117852218665289292765623188883678900982369135695390270604968425710789620096805217375070588675258505727]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 148370582532309301295747589806131466844705565774870294584272049806664958713005350417740549546146758171490857521946321380481772475157225003541520911946104332730388613703574147373360602051507540608555739215426127126465372618857884720052155196350426196254668797125354228936570963214099730223207774341826936490068300136223068402377116549736801815671610585346132371671500153507729197889633272667056475777170902459516245835821777004756401132268723763543424951355803204981952824617235045147966661961643423276897965649178670234383220610527417485207411889997684495159739184391660201246175073217669901274882946135233208108048425405015596056074657963458147540567933819802052965098026203398837965795467109010675465736957247653312752869323867661439126287719332168580259522122076678547383798155821282872493737431903640535838813723420576146263346070816456640455126910626923714730512542027405420243992544107779830469014111241863682058049307220660977439060179746213067337648721724638400568755489152648450250784447683405277350448099990646820275335974355744857503791711386021236782215519473464089196895191194066438309425381397994284611409664248957392723817252872853112919359544115832903529583499549462967407294522226769856054063946795135968834781070205176183836765704440994484561322628163769692965271248663225001556406025888858216890715121870295329740406727868371265444421505243060718696827125928319858876115484762666418284763412957726593500250545551353759475954990011734763119808054325195221290687396426520489961145920650237802061417349604587427641791707896455240571050990888368221720749893583537675553277813935743056436894457635348379668258221866710388462831154534388062628987091141075129251582025552488477915618910024688472601515223438095142746133802269000552185350399987617289001908076670838542066692761606394559954759367326511442171750740920825504792797477211252419907523636302452882068363058511921195573257354766363763764429765323512780744367453086298154793982000655366725655357136331533130734289806926412491977362998993519185853571154178164271147734812317970547572861343665303865488641454529039015588320042072728824202433101151098933979830951282500354255131512616308193015091854507404449314983132595277342531563438483921150513039001378317321621232952321277969298208489527212336566089778191177378961927757689509169837141382039543111143404217860092150540752391284100926561289109882157004144712882242579369802887849283183574702535090180439390095482072128859472435461616690884358553556073875694207097219087459014203971200379372992590295731144400678055167028940319791180101081879356303009847683551618165148720686314084202326102151456398114895013511295401872745752377419005631676437515384789778401812300408446137755045613872473993838328305443440204805221405104029559496957904508279920166541997295123250983743207229668802121239853424062123096801943164)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2476107378171690132048467417657,2476107378171690132049004747322,748377999637567859472945313314990450163911615519021739,51428148128860719773247589322924018354723373924517928210750125,89162127059504785692872306185139938786229094079171,309517775202462663768595185,748377999637567859472945313314990007225878865352743697,226183371648350844991726134087600002235694942219607013887766235944551074159392,411425156286624487605379061437997738240834120637610032052774558619,3370394880300027802463265271300077471668942901778973285495818284882898,85080896363007256885965077524765400021,27610274862710444349961049284329896784294317930792498438905324389450636252,27303865695548262505437,4587543789853905900471569388035583027216858013004142143510348602369662305948138800470419748943661628618890239]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 961660609733992589045094928672495968823152754325011416877314507521418610015024686227636369075881321347489075163794074651440656957093259518561064557043395069397274791901993100534955411961085871341060568782912329203785028770359843891929260499466249208869929402871178668561440592473955362803982723712638543067904497292418756340103624183010372448784823551995753065801069496156114732696087624695288640405070917743902429036656949195991480052657424046756502200748680833098318067626367195715434839954742627023901654024285530014728926151283247763392676273375812709401188568665084614839726426362467310466309512817420494406982222613695466414462140420095761478583123917466315669621382043184170692875540819533944920650710777876322509254827528371196352266220126532372780110739685144616824938567044499838741517726778219274594511498769933769583091766668645390024289070547188986520385543328247505973553027172346284694557123495487752963705095202085443404826457687816330328328371448249048496335018545172157794364575768596159395312110971815121012306808392607152519108916447630057574141153519535755271664293195297758542859883993809079052406058790936436359461314521974454844510033076288196056717893678247535215205250047152687691564457611359823050088348270292559066841876400093534846660693284388223019609557214083654832591108754116703721911925861361754316493888784117046135172943955800487633591559582830445937701104792351664050553049883839869707755038984832754390484646385343182516467023981777002230906464428740354393676658816427266692809216540656417701770099531578052943449802427376862432066449272285665697211143749974726663977266522623613978945300585148834817113519411105101434354553268506817198261614580537747304052821448634268488576341439706545167141056889034663890978498509625221727845227116741271045113499101116776934218055548180527851534229887332291808416594533011009600031659319031091364658109359149518982857117074902848292375251593506925776642082953411331156966483263018222418136831795172172556882338381009881378379052098721523850867182640427209566496435059005116782528600083263355971654425308281381889957860413391718269112606166765381000767087984809024091566860222952987992700928433804194852393842978938786293277202090726998610231290782478330391201499840743567732954868525361159155052942357213342355656520752977670207761576267241797630174113045916819467286133290874402985160846688115014481900347542494256725627309074997298262460803813588608854125000051258793236764346629442341377441099214249998353904429400369791939050221144734292678591478006129098994477086666142204951416401771480080118185815884457388093489554729643597566215924703264800404594701274437122931614258382806948977626366148295870963284652939593808211670229337333015950313163341810099963689066097631540248652728690101591865170539546180636372375676)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [281707019889892360548244555,748377998299387018660439118170995179124796050765667454,85080896363065286210822361660052200595,51428148128865835385909952048329627553518552804763178515455230,309516889542451198296055041,3169280050826692272139925970180,91354736283882795345818519691771295186013361167623,91354736283882795345818519691771241116429553655051,27610274859417827757779069102490201976816422648460156667196136022705462541,332929866832150063296231143457171429361652146387403233812676381110263019625814,198285382015435887961595226,2476107382895281602813387758940,6130712573030955904802369142669625907483272571375632997726,618759936350171741441040553649580539448939170525190047351132806497,12283188546180487785177252271300873690002320197385195043703642687159672443628268298066055402610085,6130712573030955904802368006676398140522961555043782680046,230923427035475130828381679,295005646843743227984109040,411425156752527085309917447358651259344970895416349225531947310581,28383351372886914995814574949411890724949211678648509201953297843357179389,3370394884317569138390486628478225919405872975150694555193996356509183]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 57782522942072234751057758247043115351371378151283292934721020585859520590393088789134105864883107286379802264802403562877802346216870406557526088652645442015552743636857729862390527600002953184393300905932372203740405398295413348524848559532246007503877821625798139628900914224699357018949171740761798206239881131055166622811051157014911060467718073854366009866501890717493977365883322520284576290898201622913658657483955963087375834481997483374364438003344743150522966027967546908415127889602989425494698204074917676559002850801363982196289508501405327891919807779714274868172393325840723210676281224226675982793066538842935776060503063446910169875044968051838616296237012505514843966719262609960291998448492403534985056883695813926750622918581545817159096690778449179728508352944799186123937141311068446800715969062892567530135407553875935291832321712376656820983979160222390601872370466464536646648320114276299143084031827440412510266495366447019014247769071687478891393088892860047989573066114133716030767860209117553849943481358354090559335291903095172558813221098502164280881759921860760799792737511074783917951409472067033438227768018930607326293703535877073132576373597447942110256207693834705402454436863727236904116807035702822833253662697753203607253222185011578769392768710025896593150008499187684121212871921320555042574423487181631335282381176702213266497743057563502421645526908292200362789172397523772266557201065157024666247722497559342832647774213520418145344900019007284057947400159783300846089872795744950526721269863342204364436010269403984928484519514640843062438729061463106972076686573446245579825298994419088852473156629066222160934742860978143672578266945661174314909737488346746602712077793325584049722914929816670413766265795115323300030602187205276162625363115317425516907977736556334223648896777069557766969813724614023638452281094000181712528374784079201176061890010224095739122290114199418438413659492474388532467370042856545974033151019520016637957916515377292589883079097439909806969848672833579422421676280655923023692576233011099791881303289298287868184188498632135710755194088846684527549612561807327393273215454984253276591533248666908032784772857693654928995522996865914257279810522771804239705842603366687507723972886588340378256518334283599020113631395489686581438437111275953615808174865065931895572135360787445162773132040114874327617767159876099333727787221961205372584134662817370828442284692629224372527015207986472395635091818525238056590856310187258340031353112993495819192548615584356212370696783958365292655711786499741240359871310310299147665029630560378561569968176530616251562767883209308054611921369591988162765566480208542251393549000362743665682971165681047330645474862917482412739170742992591753892249452345929669730806380790785905142232021368867889703469458365371555926389197053604492226500710196107635372)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [35274102256442298293762,19797810801525452917984199697129214,2416724951358573955940830994361,6130712579973668664851472083840962538971144742315469266876,748377999637567859472945313314990007388056830449704934,748377999637567860802416906010840211714782187096793066,6130712579973668664851472083840962538971144808287241396205,6130712573030955915693399294040803014368522497411769130996,6277850113386318331696591840113677256314106387389545603062,6130712580338821023162777261322495907926501334682844159997,2416744297418602977360954580991]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 3127054890988949789507608233708060004202936112925219022395259158224999186556920564060793671546215631453563012879599086572547393896080705982294757088392058125801812266844665165056915815079130475094848512439930869572385740489643383724682733541201755310925859858792744665893772249980981875656702743562745320261338289342125324649205928367734322895298369244371363298636922348373503738498204246913532981627043229054793976311027616289279133165585740075404871913351863907051513051023385185785657885079313754667546934958443170797204794091400050877459274935405090000668008372917948143222684739723056863448949695661825409081856940964196308556302019011802843736767080983484144560090539022190081988119308652896671768786426644254825665847518491275522046000969841874857950685401483139730869819567240451018625209086832848450289785281985012878835738094180654212297873721311127751190470737853123897062897098555071035302469352495012127869995951963072788810583218371721834082114169388285448596125135796167208682759497461579085687556872077511151734184739305777192109445779734741759839764620938325753652773084061492051443971393645938729652865095127736849006206447922189315827680143084434978697207356299525984921490507963758314483066105079398047074492520553817512574890286344281487693743358538808259425992882936524535408264986965964146687380221833367072727929380997673883002594672480618114225568204747975295781114166161831818511754161075330626535558171154564153953495363113924498222185564332513779925161375470488297885168498910189901783114694020259057878131092577997032159072121446538841345921069667029647586929489774798941342273474462027047014434008449394507367496075187137780684352549262243607621764733321032708709782964239939334606193193068656788556795837897694211925756958862311662665138988565836795679376858570740916805754410783523300672062290410472515708081616449989983232705676060190213215611640111206812250901883442807727409618270878363411276388602772340435366459774935041820599857717730050464291912892395817366338856511843893594749937764987792775391946346898258273115389385032513589679088659273097596992601437126639750647598539916641137512342260123565529366919353121753260529646421229695128493581284796371809069977246096550400536525106750802245932468766705928240234675374660908610392071103806903724865366016567931874339604082515211246355053085688159992710160263772608580127996383154143683398026690582519596272992967785589000700288360162112050227217614524725538335671006668714193289284612657790247623449550056483572777690740143235147007518390524475810076618652659572284502443648432790788057326387752712813275700582543024071135678923256537713080693868165700877069062296688149394812517200516880983381757366369534056689239455431979105941421343794245582885449656702034371253364923399296570704315858363279491188)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3109849250450833332205639360569,11151701206528661541237612267061919066562912686,11151701206528661541237612267061780528097812911,11151701206528661541237612267061930061679190448,50222797410245136437408277240837719886018027110656056623063533,6302370042040172553428995920955386353489932703113707184625,226183371648350844991726134087600046842629856745860890930733596360370260238847]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 6311740566037420954288468629065343984860323933436553401071477563191621445515550975385678347685161818843522608811727911397027892071013964039630397238749770811556253205876194147665628927764919335468339184179683680086815841345593517276637823570026910431218072176456014935766666249878446737959909762562002400528944699698089517509252222412539929400486479256816681809677517405658340437010171287596196889661889706381302956932917577840276839335716776158488024213984782043205030752933492089273537664867477999911553735992317602572153043533682318257057833483062671917863757581748513466269688125372718552611679531432051523909914340485035862344236542875191795507994831300978558411307615126588738966692198984190616951369432035254253749576041097290902741735147957125359398367903112670131551235963606121167215077490905591247414530995961986128896013495019134267520155848358116074698330734975787270252869406542384532650341661334071172316389342329374767074871089158582037477072413242093879681164399644357963428408239592725439813259933165770898375747066085711022094423878447675085814191321104952684501539559175731159436180152096278405953387794615571600488446016830724602389505204116069889675388029974034395719375731284194822286893303919213841589827522736139048516243677355547191348862929066680232236263042685665077373582176023634252276742794110664289890542376274404739373798819827484327502469175037182364262490137917378011742109585805384821999974902675405542363561765034384822495033250878352782223772837894266214312008686162919891433808920968573242073758394610303538033814412740376842259089031135894728201708040639308289931987030803554840999042824910130897991375277520880507618917443545073598330963074267060119293450557113563558868777803832261941618744356452738167413014869534414548911713256725573789601389817967587991793037497358275396547759568426957345786033750119846850692912378169096799169911023391050871350089430722822235161249225870674805331743258861727081547736057930779417182387739379637013932068557163537040643806388387658512871379066677733744115842720790351263177585886001781966615715192094909002434749069823302079456892729066864881564503117647592816857544194231901550724110316898826811414753157721721067621017958072241268772717423362936444854356331944392591984358349381110382557820004245908660573683980123378152866195188132020487209290632168405276475130467387979135811413214038141007153406459970123943707072642811705132143833588168400471689387993777009947385468077526178051907945867840621512916567253314719823189490096749917050005554920352690888866650565989432963942071842612460898901257343887960250699327071072094254233500130305715972488121299293582070833745690327077411135673890377792010142045382408646010445918021997797821882509945260296698294976322192779418948844464921512646548)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [411425156286624487605379061437997251354033478649706054487974568450,626987459136777771651815399553061235422269287408443728014452122130,3370394880300027808450673040764766289201782750094041149277691861459486,2816344071827926380318536854158238042492868802343105233032734932716665956793213489,9318321266464866291114546445265826158765838337063123575351,411425156286624487605379061437997656992289390224127943656413782633,769332280522482001151000478632249310188229434360652480,411425156286624487605379061437996845547352438852769542419761783495,76536555070407442828590747015754545346887216936454928834650837,91354736283882795345818519691771187084229141488495,91354736283882795345818519691771295183814337913712,748377999637567859472945313314986022386861183153628017,75532218792745573906377020708041318713056843452686223288198002,628632963694098977693970368735618585986684034642439736834282644339,9318321266464241826678222870387194826114083920544618144630,91354736283882795345818519691771114991450731471735,748377999637567859472945313314987793418343674598056824,748377999637567859472945313314988383858368178500035449,748377999637567859472945313314986022386797410404721530,91354736283882795345818519691771222985482811630459,75532218792745573906377020708041318713056843452721407660286844,748377999637567859472945313314986022386874377293161341,748377999637567859472945313314985432055022027429012350,748377999637567859472945313314985431946871863623213951,748377999637567859472945313314985432054958254680105856,7847125547232988522654209724322898001427406173767008805763,7847125547232988522654209724322898001427298078578785149829,6130712574127439064515744454927329779991922446087637361542,7847125547232988522654209724322898001427406173767009330056,91354736283882795345818519691771114956266359382921,748377999637567859472945313314987793526430065654948746,748377999637567859472945313314987793526529022775419787,748377999637567859472945313314988383858381372639568780,516738653796256966827432464321718751598267849951216445454017717133,1137490388972685769858181502732811868169875015182476176,9318321266464241826678222870387194826114083885360246055827,63078448949738399270926814492397308468547218750744529417986965,628632963694098977693970368735618585986684031543260631661511598998,1137490388972685769858181502732811868368068583158866841,1137490388972685769858181502732811868169795849271501724,27610274859417827757779069102490201976814394050969432965711454079408333727,76737422325939816613033492277297190672202050507567527301374881,3370394880300027802463265271300077471506634101309315603634422980174756,411425156286624487605379061437997332562900055918334129050280289191,5149761238582058825269005260682187456402915611791308937915622163997608,526611681140184203080362279417062854063663606788090588518240805801,9318321266464241826678222870387194826113525359840540418988,516738653796256966827432464321718751598267849951216445448379818925,5082361371914182225782337722964638378825832159810916166029590987203504,9318321266464241826678222870387194826114029861955926909874,226183371648350844991726134087600002224803912473983116042196840895311869797303,64283652482932641977583286061653180485722193492911302334997433,76335687814876165527307704496592587759323024577931621228766143,231611788749491808674948797930925760671984434054784692991597329143040117826496,516738653796256966827432464321719968780569660810025607403012776898,75532218792745574218707234876172107411365359027734372916290499,9318321266464241826678222870387194826114083852374897222597,625341954579513438485356774262910177268978712085989866761881019338,75532218792745573906377020708041318713056843110410452584784843,3370394880300027802463265271300073483498128182017329276125278758790092,64283652482932641977583286061653180427692425913769403388191694,34677744041159708302699539191139423053688912393076388184797908705352246225,3370394880300027802463265271300077471181610402825929378053089511007186,411425156286624487605379061437997738181406955451051345414867903444,64283652482932641977583286061653180502654238625326806305596373,3370394880300027802463265271300073483498098467829608968154793655690198,345601252349890482213633137237645140345924239331209645951800584291076131087324,421299389471638991927841801179182784817459668634127958027745780701,2416739457730827779128292959199,50222797398269590772140998710692934695898140998227937727538144,50222797398269590772140998710693083248703002817813515298857970,50222797398269590772140998710693083266841612478515822564664307,14386240864505427253410112423832020776077864964164760164575832633745982136796963884463811437028351]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 17951556031095777807364273664768643265637798152696405199450481145647109238548991754078192647020036013661103787884465562589011780264393049900933674572688176524735726924487425967592042072925650567060621537651391524275746609477240597000903125776844547865007596403775220818360506656297821617212666263009212381667316723599950078606168698580806167589295142123524536840414523305229028929019108756567524124145760012539381240976373094893361470801855247693829501847779270947910372575890674307117714310696493737103028274230747863207969765758391383346601192418702220910585215893054740230845038769189970350161107280999705189761210670731238265656338076836063370212664716347564612376476236850188953202421281916383019741732719744045100336130872032616386284270304480562319880057595368528166556395289721864127311526052800341829672469230875113400351375651466232165195257843809545547980586215948931134531534837780939023421322096106973398105974973726188617566640012827051043561450705308016103198536557949500362762747207694940469002077816967840795783401866583073426365383869581601829862558904609336151251248932876724251094260898390521094135954915337831115492460566255472327011973941984308219514626511338111108839245680841524072196769267291767524693821811001397178921716442595015677076809184125503753145224499715993669211909829586831090545666219918387143325252907955240068762978618172541770476994589224434505742595135420639130458806997630484718086657747545676827473696236104085744899847631060419625553855443027550407978186859663543830014188074531161948090997510087541992064818928364496727136740925186642866156868069871897150833534591062829689614637572708491855504454884472641146374644500822694293213483479067262974887472840641461564733407602892742677201562453346789264128938125718914411568194976777403508061813348836578221045523474998127283825279536155281321902198383891628743191805514953286998991193786073409001234730378759982589962019946935305623526047997106692819947593971884270913800327171173547146684505540297500726191618412653474196458523498293825927593628040075968340633585595938346414440910775743007418949679094252748104011394202024613548915812961703997809346152612379203383127470547161307994584629947073914950738726446261774531164809069680176856360573754568726457124635853797386861899292727169134118466011357969252543888896902899678523974351255981105432477245436325096249289568045145799118838164784163138762874634301799695928748292258269610259857140340072223355904582891818771363853561095813091127432396643296246205302060381464947592346308186620061488001082046751497150774070184617648561802731108616791490705112392117730391138151714634978973454521339612667104956566942538112140379833074585518533740033000862080440806836473434285121794477889842607872412059297793731554898786864925818226494479420659197362671885537461283174759114764192526644489219413726597620904961282836413662112861180101440386045028658772333547311532087608646913209319159439140781517316120209405766150301262067225961704015960619400453307677036756707411641)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [748377999637567859472945313314988974208210737617855533,6130712573030955915693399294060631819499214772430161208366,6277850113386942796131585943399612738466566172221611074609,295005646843743227984110642,75532218792745573906377020708041318713056843236513441174414388,9220241551848824939743288660649575038214946648951745045557,76737422325939816613033492277297190672202050219337151149663286,302259497341730125124559927,9220241551848824939743288660649575038214856609944546468921,9220241551848824939743288660649575038214946684136117134394,63078448949738399270926814492397308472174438949460587433518140,63078448949738399270926814492397308472174438949460589581001790,63078448949738399270926814492397308472174438949460589581526079,76737422325939816613033492277297190672201312511703789352936513,76737422325939816613033492277297190672198951040231978378617922,63078448949738399270926814492397308472174438949460583943627846,205541889565299285780227143,76737422325939816613033492277297190672201311665011665170588745,50222797398269591708799535592233302076938372323142382093231178,9220241551848824939743288660649575038214568344384022668363,9220241551848824939743288660649575038214676461561405137997,50222797398269590772140998710692934657212367196607214460527694,302266136800348418591908943,585849845203747620597941169989127472668944252991150645651732325456,516738653796256966827566285140421902069158258181145476865096868946,374782205314667648484762707,50222797398269590772140998710693083277721945413509233168245846,411425156752527085309917447358650285591193569651416030520165426263,2416686258943908358509164389466,516738653796256966827566285140421902069158248883842339729434403932,75532218792747401140355388901881108300478871968720374220153950,379620269830417386161759327,6130712573030955904802368006676352191748356350503866557536,75532218792751054894448716159176617512559186774710788799751266,411425156286624487605379061437997738211086087274015498052880557156,3109858921857336197246878573669,4233123051898937072250326747723520013498628704685087889817619059893350,3370394880300027802463265271300077470532959586000267258294587389863017,3070215826380479234160023037034,411425156286624487605379061437997738211105432448312573554498987116,3545741970973353268924210734189,411425156286624487605379061437997007430284615200632878030389994607,411425156286624487605379061437997251354046776095852052460514829425,411425156286624487605379061437997251403565587478638682213792638066,411425156286624487605379061437997251403546244665524848146997863540,411425156286624487605379083228034301601829278748058357912714241141,2535552680640950998165506450550,23205285223946417571311622915187831,18904463642770898426850956665152632,19391231570947150864254851308315769,19311151821751001351771730061255802,42186844066464225896603691095597780637596146404330679553981872667964892285,3370394880300027802463265360601072215374014549643179552142682978935939,76737422325939816613033492277297190672198950481770230347457669,50222797398269590772140998710693023843302761395399039066006667,516738653796256966827432464321718751004053003873981149848699593868,83767776269572899068529576431289776979647802494414047335507086,892812569175183,58145434444992562619536,58735730255351268271249,59326026065709973922962,59916321876068679574675,58736342854866250917012,107115242645,3951620676003615913322891601047,108191343768,4209126711137056274081923884186,103893361819,3832797777406804747994717906077,105505809566,864225266853024,57998473091917868852386,475121130313705348586366116,106041500837,58293620997097221678246,4169529558678970041954773591209,50222797398269591619585663766823445108337881186625844181361835,11151701206528661541237613300403894745980101806,50222797398269590772140998710693083277724306884981044142564528,50222797398269590772140998710693083274095167558335383221560499,64484519738465015762026031323195825827961544843978027275117751,50222797398269590772140998710693023837257836338768382866711736,628645015876628317007331383570354119630654600681008948432057394363,620405440907492947483195522822831833372562501008801091988581508286,5608080331923619701778344517161521177854737125972318890658041255519427,34236032274964509618537117694600299842768371227659364295363480208480396486,281366864742223031633315587724047347455675730150615049145688702330489301263561,1897363773436079549353239202496151864855331375790496334562881930261298526564279499,618759936350171741441798795324536490826044835857926606587835344189,91354736283882795345818519691770754604523420837291,411425156286624487605379061437997738211098173433212685356780643765,50222797398269590861360327016782258267105403178939135955002807,6130712573030955904802368006676401763757672765857705125305,411425156286624487605379061437997738211098173580786637946457056721,5136281265248483505372402637876161123587847702577678549092917102732768,27610274859417827757779069102490234645251576900894768360096868753017366008,76335687814875069044148001754211900015527165845048630288475645,1852894180543290125463832721827013893541889619971729173624144574240408583489414655]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 31418474749073063573788121262339015075395309169653195155270141850409005232927413739244465260771272180427496234449381015105467186447417727627539449429506325773550310067079179267916779863834689638592441461658418959751985773208545050575517174747145910497565448765252106195510674595201818264285260498523407602916522129519060909459926265029114307238841729488900344224150117148689369965499633382301128376943286163969876702970824960416559857331889777167921572809846615088286507085623128214121308840342932523934322201877482729261974331994812291865248048807948032346592569190793163579604367556512988514709284534403785334804825210468858088012065163028375567955919187632708678029514239283520296917171267444888045182819727856830499754329512634627115927250397325815043420055828542417255066329683714327417456563420761429074377719320213530040842869074580996246237173663665016809836353209080442783994317369217469463444873608460793812873099350403244085675570136986079908591791651754759019473969123937209018994839010893646981946650601866076297721303662045082071023147343819715633346729344997189068593929114653045265944342768511399639910625085415244746997786174593751143224188321811182211865458767154776048393317601239290991815924662231773135890952366157196446643710952225849157505832564950443315796687211380827887318865161866298949139697605812552901723030976977713301163671316783954092650595056144918712355130742243398385599928180110855968201431017116825282396238356064286537922562380910828238980174758685047715780672276459730532425180626016271105512141025750937422398328848878952635346255920281778466678301181741629478226315565898267654246506587143456251531516974488629950203678766536907702734603615095673910732559892829783507037349441088839648628160163516766305208523915025408539716782150471824766186343847145959090700018431964704431187568064170740654029513456154975325902792360986871504018242608474197987495591051675039913425905665419478854658992239517501086704045427624906908715734104045240352544387574485506189640519574246865682744913355984583898461777976487944486120729374688712118471149998548041380541905582517964177038423177107085263883289897167765785739273472584914234311518207622700056114631135339303058978575459734066275669733275297523776302418671104020978699322350425714016051757233601250775086444462442257673281585918169233938579759515464656017402283070454166281718637987832325847529690701067122523497607513087379031947004748297964665812982781466725516483804987513225959840143507783797655394351083348454452423794627474916270934194513806275004468864958159938555769821549622977992720594222898821030250347828998554139820062865366142210349813408905452763897109266224678159676338500892926727102386893071325275245220338846547358357626690307059917211088386242989283346365426912872941244559330211016641840663549884686712947373581596108769542064804721040754030872362849200879535531854143826969298906932999456088849943122241378653871596437380533504087995774928320592817979495316028512819409303950925334902161237387837921588360097234195898554193859290602245304034687217774981948249898548464009219022079662685762820590362964522105241613401227615707197154578314354564190325547104674480905299295857155708)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10323638341272264917761298520197797650420438816923938612742,9318321266464241826678222870387194826113741596395403109911,3370394880300027802463265271300073483497850836299979556020206020519496,2416686258943908358509164389961,50222797398269590772140998710693083268045815931647582094747256,158193547962067815517987292451159107240,91354736283882795345818519691771295126639733270190,9318321266464241826678222870387194826113813590216692655792,83767776269572899068529576431289776979647802494414047336031921,286544937588241481199937207,5068881398580606905885735100158612046903745005708827726700436513580797,91354736283882795345818519691770754622116681377543,626987459136777771651815399553061235422249945480791628287908964117,411425156286624487605379061437992707589162828914439013667746277254,3070196483124697587720091854737,2416686258943908358509164390307,2357250630834178825629524256676,91354736283882795345818519691770754611121565100021,91354736283882795345818519691770754604523420870650,411425156286624487605379061437997251106412829500352499341079898109,91354736283882795345818519691770754666097146488831]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3982946321720920946995308290315780273182539542016006521185782798444774577651518998376411457883117590903048222423907769744889870590441551614132312925950698395667147270739025485335702766568554882073464711522614901444049291601974020943754416488033869395696441857538545191718680997618176768891367296002031428945950733148223064634294684597828572850381711655617352538986234909284444854480079823004950524856359848889241758249080896217407990222615923349906223284453075571047960718301606857705534968798948217899329414137595290403732369390795825844000881347766998567209624574985303231757052334589990545088557167087183412767343230016909745763947995036367325347449219103402462406082471825807049965799077963666826093830589429983189720903261894092804568128958861690985340910009015039285610473791912555213203880285377598890193471807484375187450565008990113765491223039354488297793673228597820010200687486714511034378407749495421439239178089689608602531064176908308052894537662088203941319323529367788807842574255704930739533993249723857336129603456202225896259590870350382286872274781909101786684727069705237230430588631476064723411906921543177486700129775275747376793293050342686898612226906731916590755321892124766582238043469121679334733007091933685584481475100669427991301206811210525181394791216466139825974322494891803202536797244060615057292701250429983767213478769739487131102566200876888843352009255503803207332946253648923308578474641060737345269380427371557553767497271113232665858710653220895387422310042663904458889549695876961777180835111579777603324047435126981198248458036518145178527518883823024429538545367659551316351532724240143299410680069384367936068511288427679277249095755704359391312512155697527965725035706816113379876345433298747362776248244393648157444827836378021055702636790372538013446788697237978467238797707133094249437870422293044586294589545735108281858441221807673769996247332189780024093185289571472977478383161884806355430519693326981942876367775580746292545585488254156171992594403481596315968997761114475349325239864094540833186987861723316423238399924257534110049316233227796557819420569321433028025228771821929820485060599913636320152867465864493251909820384591307729659788911521034327014623118418641828125863657029402137237766606719140143790169988903862596292938684541846478633747499765327636832543897580157783314203969238935947240621243568936811140126411208412282177339208317932873581747202165636756282860170504215742141756131372784425889546734968524655752009030982747688549332278884074289277265865507134845897305156139399045911775078512419737615870093712890946833419658739525589497659571931959908216985948562656342837109489559128525667202045921371720769194874068372118482737454418084098806341315840824405203202513037277820368861059215935405727206984525985002365507334387507661198329415577651548820972917880780286303954351728913163961775036253749797330130392703053941438975040923859158728546116)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [11151701206528661541237612267061859692935014455,6277850113386318331696591840113677256314106237854889764944,50222797398269590861360327016782396969586376271460526053550175,50222797398269590772140998710693083278934413476446137730361450,27610274859417827757779069102490229199404721271803965001577362487340624024,1043086765506825347272586487752649457365256637550460402586543036314612803871559455200926230686,50222797398269590772140998710693073329465324696186828530378996,10225558626656848030826364310460177862816377480877310634280,411425156286624488336263798921480259971757784283385727850911525175,51428148128860719773247589322923879665544422040753964819573057,748377999637567859472945313314989563999547569313835449,226183371648350845393534267801149156893830427526298585891238551677789761661383,27610274859417827831347842203799263414741233013390178534891771061476157938,411425156286624487605379061437997738211058278585963452019305277943,124345623568471103142295287050249755389789182277117360697486730275859153986889550187096575]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 57928560979791376390676095759626174363308653279748999811818319416404367468580200924390200292769847726568908779488589932364213063186795233838963034366191956827635901890470192881306552552881796720711311233897002225885944732422026472088434331390174308945931838979304190613330543742684997178182276313543952553375810296310334266847765220336108287542923764711402943184481951714125968652677208089122814842594664095611576550623220465798212403033822815129487930685822308783122225965760554502995988070778370158634392510917472560421904813345792553647037786203933207582608636193955931878030993727377204949786981856189966216494512729147035610611445188721665220291576608084352592649251885373192838109994449203423534641117909598694230059577180385843636026561633263243011908187373351502721779441236279158726753133106362953421110261232736533792495672783284520139956992810499261594997185800017375083281977489401303585943320375319671575227689987759900091725992395494820148709128141520901229452346028549075842127663061563701197801364450414364494279141569041707254560783939529068962595553376713658781882303076320865582854048107580512644000051834236259076835803058438997128134990469953868377333652344380073249083603362731015373805777977673578130605545473755624310811819253718585273491737955078975844472265911197770382210850069293188505437305213744614973429310454745741772641546119810990274228871165619223881340176255310626985493387158854971046596360538984512606032084963115824276488582464439885821354583229347301946404340892046066043019063642137886650894294598859412593763071409761024772456290818528259006103769088640855198349345018601854460288839157742603369688685507306799931861529234713027768549703216782387144341954550957238081416827091352553727265152303292345115970248628743748734143112357827229690826760807509294495960008220439204680284953951817106646687034732055040626379327408905864447593262219291422675227664244246363855223098630779905440098314155156318880969674174851400539990033757175167876772569948727689756108341199042251944344941465266258668815926079701954070706712506836230442636183254030479122605354117736914042904829654943174788638002118134573478015185006631285775719807419268578593840362120671080315285939666150909018853190686644516939020356494401609221724120330978569660764906981069108966762635111778702347709404061134125816782428091793101844508177710444769346977466156828884292327174493914166728049028810881273664453753671349471551134724522094428272921287564890408762882863705272580959300638257006356378615687445379220356109746740369711142319141381602945223273627902802084093633513476479189294515726666252440737579803679684131870445554883127869216349704739604408128745902670977633363737833280914508965232557949641359529506173148546644675307648175002283847395591355971778602110616797221784840307763194255096955332374492571044629532556020188234504593001214906883346898)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [7724525903963717413985541962150873275150324903145746393639,75532218792745573906377020708041318713056843452741198869588558,10323638341272264917761298520197797650420348674562378590801,51428148128860719773247589322923879681267541245468448558574211,6130712573030955904802368006676401767300330425895880387234,91354736283882795345818519691771186967680908946083,295012140097652765769231012,5136281265248483505371671753138677641066057357793327810888632099662509,4327482865233964311531661300528088720856972735677610745703355152526002,42076416124915576876004735001712047231625457917402381971136095635771419333,27610274859417827757779069102490234645917894571676331908171024026380987082,7079788370289322724,864231978822373,411425156286624487605379083228034301601808727155744010723413912383,50222797398269590861360327016782258297333713811693097572559707,411425156286624487605379061437997738211055859848862486225438567406,12683441665128676573979640053045266727961966731602903061485232322852942300692916826373744048925682,19308833176201076198251346327644710175220097419789821083810245230870360373451976885200245188183046679158488089410148483420424391929392127]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 73989636951048619381222556390613878620277605414923781714340342981177932642307550583952730233930651837048872833072688774798842289870183962183827046483679434497947194647986629634858108278499692838713482807391650625688692432107230743907207250789887972283325259421159289345001195799854880607735663043323810633727227377529654411078840122871118654903654798657851130908739568758432221656875803806829235673058748186362589091911498310849008048998469543513961303887775374770839157706498416354535618363890493334190553079364163243251237038889873312049690901212833131891910483495891040836285515895379498315290042169086567996193363991156003762146380232665133292661337013547924881631153042314966327486538185673556628793897752205956573093437501806490406133143921050609142520881056195813910207381591749982841138537721829343776136306587761755710785669997911400502720506433503436328079865853028768756485290964435044776103406873412345177369684718147449217894204396973941861856950539345559262630216124568407949591942886522396307259390124390238374025722441144812188916504707085232341789096416150983774219673718832808580671309590286187760012596388865400564044034953625275654753408363243437151865447876409783815738749441825798982036361810607467644475264437825736784263136444334110693646772045864807008309265168091876704589531314070548168954721110300516668661050880474141497313194155864806177079216842594879969285378199146911806547423141986307522605858197863073434403759113916512805504095225394595169910152386017877341332171281196068781822574791221956228680179460947052882801429294375285156555207455961017933142863863750613041760298541531266927721720598818237620960326510974508362342472633420244930261504988206816786384566581139249807586970931493141558244665146496503067956199775821786658276097188788864063584272292564887513556551083000336254538466257437167986337196106850941947970064733460791947081403760557779757015501431807688048957482252181243450107553356651324145060708172834638443265109690816913765880123974851794998089511137329258588778662586283876441016216583918566193559659268304144399808973411023675022736472883297655414761147381440431590892388567578491926652901238801689748709124885712583429178105130281275129594983406150054938056180394393288230852860793791986591158498891652265601534209859337363263097979041921732415090448177192015526277052660107781431840097269895421979422670680616152613391397339140349826890370215162757840782006456264861512185149986245535132134951916476636397139990503987794898839613970118026972482981230392701239018029858645163063060321729048686632085891910534386584800585236312761104201615901610725623351714240821697055066521367012763492832293110782586321689096536381300868884663561498621938530939521470325911753394440067488529102357733237996061499283050463221977117357880182583410293809225137598268603608807517531868116013646817012)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [748377999637567859472945313314990450109778258963131636,76335687814880184656810364479617647892612994716620403330673909,50222797398269590772140998710693083277722387684993844246965527,6130712573030955904802368006676401767299357549419247922468,75532218792752151020676714336365270276184461856738479131225382,6130712573030955904802368006676401767299357549419247365532,27610274859417827757779069102490234643923890556448928831931446660234112414,5136281265248483505371671753138677641066057361420105269725921211739567,20660460522234991197721065158237897121698751925315092011018283451154934222984853669723241429265777188750710590811446602264029,41524276417172331773009954532729885199417297100850607925195899897808317951]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 38860925781093369427190437667279087154446632540235933316807904524544874498482260519888906537254558755214777739210676156316706149492191174067424875180972192015212697150612530871029470768464789968274194840291359605393457388192875012053806347195451799792924087494092593726927243454127469787291795772468795116536976435356842681471599678135254903452781355889064038454951765881049469033029919913324684534497534816239960170518925990001581990437764001428308446136645697517857831825937577876282079906147652127665918140145591172581134093193241809456108669577987348407005224137733465413652035451039161294477762873005352703235969977305897393836079293244030595368100714500548496815408417444434801862128060338616178639520624663143348222415586503037162496950331314378629820793367490040079438348415637857778292569949842334084330826315713369271098791131214730175149648113742170450656545734934767220590951720856787547011684774241206554189779612842659694768070270674237981741291134575090599239941158554188799472161178371003145586460646685870968389192919922885618003623550637547737152605487216227881097575044398949913538575059161413623513691194773562091271373538442044991206465676863621206571018223930909469912296666628199927645637814182227866342141920735284139313305212084781847015155437915698388996732432498528404545593493131026546680657293983307077738563923288771215886761510549713305356304923445179046655103694654087370166594809602886208367136880011241181005345642941751763084834581412944090119088850772985987088092748550752125410547809979028165052737980801497889391544014401204759620442486715489258610999157586138572195457705442160667363483187624524492707215580005426202550813852906418922733977162670727366887604869596987774367241504729165260390381203493516013236247442968914878583008612509439860172465234919993559546481790750152013988420200128793448074726310439299729902877779399298136785576312728007237815674937762117130269667386571830461325353736195427440474626057627212476838206655325734817411469507154556288133509793235089591297892384226825471018196994784895677296847975969374876820379814051697141041146593096525699996855945747019816752783829976902586832795820161320209994209039211076144733872151797025771604015747272951712986362487790399516482434865835221671837094325552115908618061127160979125217879645247890882870322945301082993294808162111569258098827884479009158606078785096044060610143960304939150905044757517234918277869526985599733085745982787538160634266771355032501839463186041864076016329011741463934768279358189056023992481945519591295918881489820143091576010423805193176005499298268530449288857575065821548236187139255146206248296734350869939088598476422227317215117758723289896130157914630330973072298287731981932445409863897018426002046370142051537891664366192)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [91354736283882795345818519691771295179416291405443,76335687814880184656810364479617647892612994716523645233458869,618759936350171741441040553640274482897345937116458788235534298839,75532218792745573906387911739328683121557466346365092162596740,526611681140184203080362279417062854667781973032034991326335791063,91354736283882795345818519691771186950087648407545,91354736283882795345818519691771187011661374058490,127329927430051389047819284287418692767855712726045065497257160881007450309441955210096639]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 51759967048993308762147680671319011149164810454618325249285848966408825481132081595953149768825797990857966974635606864962952047811042406912394778214699142341396625126936190599712033474782127905852356317773365243110009436055341550781087037337375379607199834474775865086618706673180137731364617526606787074633038882891497232405660719704811086514770211650284592214042408892326492610593493836935964566736013989290458227278143927218341519614681614693607766425484934840290626305238695571139633815580458390458463686318965115160779260184640620804515851153380055303515689128544972850686925592442962502636419814568236185427795707377860988279870744885807845540278680975742050485046600579752586282889390239943248394021643042664038192587784583260365621600942723145740418389019467568263613154147399279607125588310933109390282544373072473144630840868505150440722167261844640073704622784015579305346976656382967811063619811291590816868832933935875292036336368777975408425839639782025152278492715942231106299360744151719898336584959204084971457649711613246968296919055552133945847521772181230811836294159546689825208521015362995991848613736617492326693313045235070592552818332183750315209833315821423076253242282822640151046622644416725771649605575903513189018614242990409879602883231482779234609075293326944060098484679318420195557560187056399661693042638275903580130252604012777113744612408810968577991842797571782392520812396494699024811971978306523925231683751721758885729768071285646235522857135565143659440834986854948143823816538161181902847284417197199679488344671404000943021497572387344863882534052367493246472672166259696513217551661844369548822339967407602561671480693239073193801336758637358602104146677102204021293210973640659436143067968817157131285325419714847669685220320853841020517146527515664641317071357956435254614469709659269998555767361038692130342120881974948342916191309498922857628492082552421412646060624384018183173668786206260695435994560998947768843112977758094020646833218080949112904315512258799791778555253018264608911110457869993087281569526273490332121613092189367651392942113059398832806502180460282206227743157803379904062395948295376380154623501325307764092563717806348171054988789685187908636321668505055664174095197452587099905625976171613240141508789650244672477872247902572849350551219614431143361536004247769860566490494156338044213327252092020322866342318132147829997433110588039803702916435046061564102309141447280659558008767533307541160421208945553409748654536350309306296734339124412108421842497041619912025702306145045530017293812326861221053563895594416854395853135767120895640987513564123635828906304045896409518956326428733957904012314538914206920334832126077431404640549631231726311490415188682470397287347223273266468376438490313029861185470377672371130368829085019901960121582275845529414671764924)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [748377999637567872100854870182625131433276549614956715,11151701206528661541237612267061912469493149947,51428148128860719773334704933873126995390864598484399500521726,2297541233840001668048640068706455691766488920244844103702277589578912788959457536,268409573888082134455546227,91354736283882795345818519691770808647719755346426,11151701206528661541237612267061787125167583739,411425156629927442040557119361676434244146808882465298316113965565,1393944136741530323944212013367676618043903]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 25571297152572977050969076017574930343909704376648629585666168802079642088688555154034373551455894467685793015326013723940799283430244697062105432545997009657934768428987211711220761613081370267473817103562648929047506514056970742038205269969565303584958252320702452017546250010911904306528438071186371280383508018585328161864624408751154127380021928310924747018528009084367956037298307815948468722145571676070861140974262145237301063259352573143280990077309998253595550952643554948581362885047096296705045696768524535781277509277777798116515639631551251322159697794718433814171363268359803395254299028789583260375187452965447586737683461681116640130205057808078262755582414014687673264078183101289497243859141698308141521862475903926626724348673994583883130461481982040403018659329208302348205377028153204078023824910590206523302675832238493510804875732773220600150262628042319023702744174969864691747571787604576223292634761440782263539972216190279394378386773147812237841024721504164445814042784651214081595475795428532579222917066056251633161095121451881346255309603607003309590519460583842452713020691751383724841457785021946073521627759562719564671490564504038955202426468797101145380417883303545365541644498138956997407588777660258804371836000680625447637678978957018949261419454387721133217471968438528666278369357597230019473216266066076680907414075328776592256588667338016322815801922388670817457032440044418689650635102467679511118623759200857503049534480831535170893334639693247315752884750558936821454598735220851707294977431203532025356491186417732819224051751972946425676282407858860816561703829805239990182000366348296957356567992651466167294366560911313119172290950215326935672401207767621586118351632549002006923469133009191036390465153297803994273955768146350817828996015359157164613487871013483899609974106967708869493579782761046467685783806748123668606234487578095697507651732704134053379961773342067785141541484871595354035317327723547079578215917061522894416239401752133527590407507153538232681689569717750263103081321892143540604574391328362762601143147278531366027504860432018238858299618379426725687135853437231709608171606861653865052399647120453459388739611369749180477609136637888717923548691477017127808947334367626596792950794088951242625887247726077428016528487507399909387739424401748458465321953182235643108588053380058727118231477996388310048677418010322816499744110203755604890592555181259263927332242676114834675685146121910862946499220015212149462950784470556190249401564738785866537619367135053752616146317194521328511168179360158191546772742299186616885900125913638353591792398586498521666080378048809590319981501346096413033274121454508535293985782418424822061147696523972189840009248992530484910727794826750387539523522121020323222402994023992350167858557436874817897236583901176973075829728196814251269)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [11151701206528661541237612267061769532713104383]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 42855163241236294958878297603898086335350447324474466215318699784761341626680985264154787062853223172054949286261604390489613502371797605448627636688366745582266883927693190851881103686893012570562552518238313365508754143575640593736948252360311511980490518703322459600733128116312235521172746322271889458047017733396860620607179964782239968111556960287013970586105691789165300764538481344169405741989379147235764954829286911860864268248225667297141610288767105360767286826760738412954375753173591697558165855092173773081144305549500375813784060623324357463528708207943056517506950605422859375234516991220685035642709337103212867998743314701747923856909408283181383851889796361629033194872323876201607810322596126895994566040687447838982956378183065596316801730374300827056281597359830754372032285464248115814746765150920440658641069006098832686730619252137984119529957242571056379104918614201787943938567441328475706440029344674367606196955822990092210606832378280308137820682143289570138487202659690957709164625439557819991977834821702760292438927792728238414495405208820968449448909158394716267039782420306040958564052796426667442590884315067073692968428338263214549971023952073836089336565229872572978105301626882551449990962010302234439502426161320889562115408297145381846405502434962899364357712916163968159232797358894125207567765602755610114232259862722518973005406307604513192330106084381895267167025434788320341711943522864533939949734041294632724793525187751850730839517302468503524927831835992462204855600053543018838838851869722246125773194608321629731429240717512880095836754303033686909415960916617705060358530015402076888641778286567020436274036523817212757416922520769077304604964672570088916614594933527724654982621545001158212591190584555061473518458960996090257548322968118658275804679985794180439445322300529278270947513072589047228283867412718694522646103135007665851684620818915857070406213071524508365509823396478837116698150263330161997060750796849131188414616873661008877440626821624344649307150216989521314664465413389453893478936227434528011787769882575286691932838218249447375886717300192049037950803058780612376093873918067133243253538653468029691675647908327625590593516967900528683868583519034124843236032970515311581427064482105857239721013835024221851292105689406806068403176776403707054209465819727278771616952254510961091930213364518675061118684284141900057757862442500849471799002138103426539933091771798231551409618512882959591035409351981661294820827224788504484887099795050611952271256451518129316031432104543170962251880288766910296030661626436479384384356427520259143191948860627894712067416230058005617760164500650150136284253345839575888244727277763247645002470866960471473564160887766167039606006506488999140279227191922373593511228941612)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1361291651187580754545606966194063663592449]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 2 s50 29696 (Replay.Compact.unpack 2 29696 15164056361)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 1837520947792414374439538092759953727860267090102019345130192810548404420608 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29697
  rw [show get s51 29697 = 1837520947792414374439538092759953727860267090102019345130192810548404420608 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have bit7 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (1837520947792414374439538092759953727860267090102019345130192810548404420608 : Nat).testBit i → i=52 ∨ i=56 ∨ i=146 ∨ i=164 ∨ i=185 ∨ i=188 ∨ i=210 ∨ i=218 ∨ i=244 ∨ i=250 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (1837520947792414374439538092759953727860267090102019345130192810548404420608 : Nat) < 2^k := lt_of_lt_of_le (show (1837520947792414374439538092759953727860267090102019345130192810548404420608 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (1837520947792414374439538092759953727860267090102019345130192810548404420608 : Nat).testBit i.val → i.val=52 ∨ i.val=56 ∨ i.val=146 ∨ i.val=164 ∨ i.val=185 ∨ i.val=188 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 ∨ i.val=250 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
