import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
def a0 : List Nat := [43759800321,41075380227,45370347524,53960282117,45370609670,53960544263,53961068552,72572331331594,178125447532555,107760998453260,178129742630925,178134037598222,354081671974927,389266044063760,459634788241425,354081671909394,389266043998227,459634788175892,389270339096597,459639083274262,459643378241559,50583172648984,59379265671193,182524567982106,59379802542107,182525104853020,340889143185437,54981756096542,72574479077407,195719781388320,72574479011873,195719781322786,125353184759843,195721928937508,354083819720741,406860377853990,477229122031655,406862525403176,477231269580841,477237712031786,85771840229419,94567933251628,94568470122541,217713772433454,367281180872751,499222576205872,376077810765873,499223113076786,90170423676979,230908448968756,107763146592309,230908448903222,125357480251447,230910596517944,230912744001593,371679764320314,389272487301179,406864673345596,512417789612093,389272487235646,406864673280063,406866820894784,512419937161281,512422084644930,178140481818691,230917039951940,195734815412293,230919187501126,230921334984775,442057099481160,459649822462025,477242008506442,512426380595275,459649822396492,477242008440909,512426380529742,477244156055631,512428528144464,512430675628113,24430153810,28725579859,55572861012,63089053781,63089119318,178141555495000,239715280654425,178141553659994,239718501879899,459650896138332,486040249208925,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,208928955142244,244113327231077,178142090596454,244117085327463,459651433074792,490438295785577,525622667874410,459651431239787,490437758652524,525622130741357,525626425970798,490437756817519,525622128906352,208932176760945,204533593116786,208931639627891,244120844341364,239722260697205,239722258862198,244120307208311,244120305373304,525630184984697,521231599505530,525629647851643,552019000922236,525629646016637,33021399166,31409672319,31408623744,33021464705,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,3664450022650534889795930886281,67385397386,66311000203,66309427340,67384742029,67383169166,60940718223,302267762492004626020765840,274910391472273,266113223659666,266113222611091,274909316681876,274909315633301,257308539654294,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711418069150,261707123101855,560817778692256,547623101763745,547623101239458,547623100190883,560817241297060,560817240772773,560817239724198,543220759761063,543220758712488,543216463745193,279309511921834,274910928015531,274910927491244,274910926442669,279308972953774,270508584964271,270504289996976,560818852565169,556420268658866,556420267086003,560818315169972,560818313597109,552017925607606,398071264022711,93912765736873951515031706556747964598688217141437,402469310533822,3279016385394282688,3224900622098403522,27008753821368175268038,13738587658864351635530392167053412332190896329,411265403556042,2476177510334592010144664064204,2525657627678480807669109723343,2287973139692965937119448633553,2416686262338794028546111672530,2535607095586705459667439325395,25475914766627096899847910121705684,208704455230429975258958239301586817240,1393966072005861603024280109615997102526687,113022570720,35568925878272918294756,3070233960267881539989504987368,103893209321,567357127332078,38960820608334628917488,3603249178610241778,39551188485081317937396,3098819629918097654,3675280382221521144,3675315569814835450,39846372423455736303868,39846372423459494400254,3711313577287061760,3711348761659150594,3711348765417246980,333675923362456689726525701,336089347386791491111817478,336094069753274360757031175,336094070185619924984598792,340930363831959589640278281,353021097515452191936155914,26566410312165589324043,33649960036470057144588,355432160788891122726408461,355439244338615427194229006,26861594246142497984783,33945143970446965805328,33945288085635041661201,27451890065298370400531,34535439789602838221076,34535655962384952004885,34535655966782998515990,120960507810071,129756600832280,116561923903769,116561923379482,129757137703195,120959970414876,120959969890589,129756063437086,129756062912799,47815762246051203027233,3819501138447864099,4107731514599575845,3855534333513404711,4143764709665116457,4143782301851160875,48701314078768254816558,4215848693592887600,191337842970929,200134472864050,191337304002867,408630210234900743977505076,226525971583285,427975384820241810414702902,508035851194679,516831944216888,508035312226617,4305826106662457659,288959098653731884241523004,3070233959382329738058779529534,113023684927,295012141214655439283818816,4169644408107663073605275881795,114095001924,128159419940173982030434631,3477198968454582600,2416735828444972180940004954441,2446464529325809719336397869387,313127430947922561951928654,128152926073697919178445135,104429883728,155537931874323529341201828037962338651,102821106013,3119762450584397507533415059806,691532202960220174630412454347890863542626,115169988963,3060328026086924428792954491237,84567101799,3119741889989765757008772010344,664304292800071915311991110453095818269033,110876397930,206039913664162661956565979142877581676,2846466294286094701,113021522286,2476109802223759500190706930031,298632719882923624488341873,36749967911727208599923,102822351220,128623563378944120356052868199883030950159517127034,170161711705452658319556149254280450435,19311171596153290128352630305919366,102823268744,35569376273417611514250,87048562582899218348249484,2535607095586705494856106381709,3070233959825051595829419381135,4341894499788001680,20771693323419513955017337266344337,554187955736978,4341991270772511123,3793190947490656690368984846742,27747505066844585657975383476113815,58441194949686898069912,25151356648453666738968737533628825,295012731618624773455778202,20771554662043051476821303970763167,83493556641,17083715757569639344301061724964161516350280104,110874169769,84567298474,111947911596,84566577581,295009779743183624014008750,309521907705524744099860911,309521907705489559727772080,170161711170590016205490883751681823158,2535607095143983637077412975032,2535607095143983575504761295291,27585225980556892053241351174525372,27585315141253940271372244104417725,298632719882923621263282622,2446396823280976503628763992512,112487010753,642530209001119204771914347996292357755330,2476109802223759500190706930115,110339330500,102823137733,3793203040733890052310565654982,101211738568,696978715322273219143025261026268733772234,84415795587345972134682132478004564429,4558164052885901774,2535573240645593304058561532367,105503625680,3477185780220891601,111950074322,295012731618618159744029139,36453054331591537136086,30506011840789780536677430304969175,2535573241236033231813224665560,111413072345,102286266842,3773396000105323967912179667419,2535609513438236562946138280412,673539249555000254979021396260738522069370804247171572,19797493861074087407007571327554039,11062351207135056663171888255168006804626772479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1840195364903121092781427257272548539179238193048910604643846024423721541087000400138498673579934794175852441117311191116440978487286791950260140766444846354561434327199087143161552585915743114584750546573213067587010164060483878623853636142031191379185214716769207504617087221900048726694127031618888737544692723409319857172730885489816062857916322930458105606967406102051952137160474539357133871618273846262692876330108133096285150595328245673450818646497432598936561064826194190429928526268238834510711446779712463233726357748927781564897294439222833144352880035307754090590081186017987544927043875150945754197614363992111027658071401171271742913402896230084320161976105252706421860731999745210673070519284017187739995199604438088590476073292210854556678986957448755356713452623536294477646029675407430202500263511177966821138056527875113081052190654596460903954086564175342410981013394101416802367911964797495743724328271890611435864896959582476494045218227686078476228208140781933025482859553707822339358881253447546717018498191813459781008083389744767175369390108179190768374753215911470438958924416977170112073362675216693106263681463427653383818792823788863985200537482150651310486774234282103811260510650492697000772803138071831836168434147571978360459389168044589567540584688883715954505184595646546106863031449617535234405791709228270350705377176448999621855732927512468728150855880227297999927759807868463261756151732317101425410846368685594999392297831871566835151844147476580661128213704293517058659715221153351056242249984276193395011622484455409090648711099433442816958741977836275924752623607795264742887033042273600746856120795724014269242680668461603920229712644025635501258059911015679661013788688092443671918718249024075981150570868152733234635175352672126144415947202836911287013681923182245410938379451281658803941779217047942231345925980965314955547940386255571396598258153271792057957149203945353547501794320788428858105814606064947909607884879175101642231532405632593062997506381761905912969206049492513227378513053207606915684306028925716551330727662133345204566256265953505153672278261016078388488319547870240756461368538085889499846617943910520426932546480326367763256803504792789126802595116447389111510161526250185576727045523714079898256368545958771922310426658393924452069358255535513399091784491010942645719557982012291257391983934800177093710435784288376182018768122994991230101475287957350449136596709261341856320577771942855930581665934007561077110006136252683726912830364670419329133986235780512132201008943225256527174337800656080567808163500009455920744267382123623764110730827871264960767389292441097131870195757168486322057608277147309651232710207683064584802977723064984565331116916331087602053029497806643075058461022241913728382869578966823678561780256705572020485620027151742546163010915825224136571934030824966369254610020281550706401651422639339896746926616544389120478013473402297611261258205317781872810301989569366873710285187969853622720891751955726983666601114786170004050156903960814400702249113140006112958393212494724886616225482736689304983705378415861342287798314346982046848462474579574110510155863853020006200650662474126191473662469611982447666488314279842590153447308458925648472858232480238546242235162598672023499218947156697380572236492560166382229148755085385656006483794162356875795441468271209502613926709965823377441434948557943049681522155672856835335495601807174577510694514881657099568024346939486377633542244391977510546339953690905973665132622705103057428762730953377866080828386142273681429993073228006141894608295688562377545654372014013837922777960766449103378066054870256795582394950200349524311468374466883506904938596498681299754338969413692295725406676133048912123687956521643742028670887653251897775715294828174796575353079978193509216810723303776690976685315994668190204067289299143856074456344932757219961858417835701448744694855684921652506515680431472162556712704893971122081968455863068450840627827036974405351776779163701607034542683842614407160452033019361415393943581953828380566472287800130489340450664838649328760526995458)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4449958882895696387,295011698492843859677155845,2535609513438236602528556880390,696982703330828670541331043375582245818893,170161873994432793887581054965124141592,287752387290192760381084186,3783443383625320935505759408673,4558164021478560290,48848779914178937917990,295005647204097169408266791,2446464523275115454392134439465,1010230405321830141081739137582,168166328030740151380266563952244789813,3855347386736611894,3477185746129523255,3477185747471667769,543192568762939,4449694986146386493,3070233965875637697401241178686,139590177222473227047883006925876923121614013043290,164169799882636229055569761697606832753,20041437374669746414929289315914391,10053910126881663160460827010351974620823389091240582124205,30830530399284500837729454481380140,24989077542822864908519858592715607,30993968198658628869399034602165089,2505892906980899719448264315746,6057152784145631739585330209769482772009265961341314569060,110873252709,34535439789602837730150,20041338341885045609676095286252393,162184314905398927747515689561710269295,110874039152,3733769820882015423174544135025,113021457266,82955899763,2535592580064145896618587558773,20041437374661628856685563049284476,3783443383625320961880615785347,25475914766626949073676149126501253,3387146614605051960202877408207,3329954961705372646464754578291015214928669531692194606255305286128594,4630195248981087187,927988508145836960159571448872895479048618625301713883,110875087836,85080896392781895029846871741784101860,2446464524013057351916475519974,112546643971224168316295739601948923503823713375209,309520579323717079025488874,268413411801764574463235051,113277394103800604322735580997039345767875714454522,2101811205665332498053889225228602221499391]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6529533236828653743954743612661217858333684633012744238302188127975675717455492261944190965864459108099873343866429143308749212187307841565445741011416369026678046463631297884995675927422451021064895026417853811202141256802625809479028373358803805658551911090457706554399139394452585013559917666483497373360282557618830127780613667347010822043344750932710280412704705603103543073546426847496379764773071491713642247256906025960565118561178067703777478394235884474814347216208119766350086732292214034669316569376084401552909809341387217676842036335288634678871218431258811391633219712886186649441534228982112131628582208458582956458089408083921127552733279768383321874287732176237181752520030509218826244788906258057961135992428123574885916384889785261193315274889632668292551403849266309686342079787103077306614137765946256994237227751430591452416365249529121012296814490158038245985244344638977528621519452467351950030350182500233011910748128093212321091623921113505788782562715770422530168693917169952785141588379170089635458750122611804595960957810744477427896114364926656918167374934659632808961346855485285851544300190672026058799129966670417781521186899390891328687971544623964340639206251817887833260253879624792902801883021370687397174596855539101967975246308068355700275472101572465053375882580624839785014824461469247811059798054268065319651121435945696788024696182749132373599799625386663195850465434407166448095920548946632043137420391041812449677553456010098097019401564099113238180234359431483929778524584702420888560008203249297018958954637608611162007868376515128116444193794630339176479149167133515045500884374123106487192243351066855137024828550222614105095314587962631594312353303846765813472000660416802865631775035055722378888837102869472171087711079896987998606496608050607307472153877835307862406405808613632684929932896337357654351541599161308466149792424233406279617296457672912786059432107402692124536106130578415276169120612999302743182122380508648285848910166816314958963990471349743519949670934885667212184781167676315521899746056170599812600920972665386190697439111041940105469730405950076768183928897069044851095286438687185959885231476659661871261278909309090021161351301289352489054652703356201203201414873601104467685144447951553081082962918103842632714813701306909749490268751891564455328302174844100070522736838718150519544404330240295252728945523770005668529872312840558738545705749957036045422241256974313268034008653183536471840496349309008179941417729913161697756222055871993766496635928233035694177280452555541949975787774110305025838514769962744522575490572653611336422287129934638514983015036396636288287651427314982019050726604916579050211113309271552801719562444917870521577113913779729882309710523257953733550439114521851570020095212901712756372483544500158880501786112854687792418606590700901327824460917339129159762392244162014600429834953188375501686562822196717830625757789854036634765310)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [543207871157372,30830530399284500837703066202313853,2535592586410600569467410289850,170160738040834823332775934248253658301,3477185776999666878,3783443398825456104031044736191,295005647204097169408267554,406488642786324323337335683452774691288188290546730274060814423336,308311358446291260796278058,302259497341747723753035051,302259497341747719458067756,4233768524702356781,112486946094,4594197233455863087,33945288092232380028208,3724005335744968292979558847793,164175317331953521120513328541959886132,291385511383800743386158389,406488642614660871305925119361351654213500293270568194690381682165,3837508939079095798,20040258774735867804634979870610935,2535609513438290639127016084984,4594201648680080889,3109856503267827205040684045821,406488642614660871305925097583280171273438631614593319057216148991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 18392669387441812280722618007700661817660343433859847156570353126652703690390720489379410365829036777810945237317416428037386370152289176601170450972281706528881950453131716264721305472059784225837197710404476879396370498307558361651260052035309013536966248670962618994588763320926870823340174215433909217350582803549081100457295001462236696474484325002483681081822066241147594122658355953960092880850574008763674788986431839601655924729498036208787593313406827311427640546274119075982590792297155355755274600689179952771283265712646268695683882938673720190488957861151173289502343457886118637219310776664000289411063713790421114124699441301106957782989021545704706015699886439845715643831287774021473609192283255807333154838613144228961926008720058895042091033116377335493431952374294433800658937991976269216174970403945114921900909867035465448229322797727655869085570723740248185910469295918688559709742489836596051777786191225614866238504812896772793346882427912128142621689419340680627433820753958642558683565864274163159938047067804892972774227909467991959328913716138440230036631329128746094472149951777243426731933937272565481946250772187275176989462411055788181200318778596750505618801417739802400779892284248893538430778073766233593177531067294617540614214358475307360451909845864646354931592111846513997347017043088873236083538099912267830798905051157965972108205817138180762110411034921173540102769853060625783031639681046863289917109259864058641242411859033588944774327364852400264969637789212147766539342290957104750233644507235583397320413174809785698908907681808107524831219005738535784486917866973697042089346557668846071833600081546907770961303787368893351443799771845943133870355490336830835179974543872834474738795214779164783916353273520228215974008298713431769038031124920012607981543868035673423239695454941631300474474477520780497594508832925442496379273686100242251158424810821978184479986640441882803160041340576457141370016273310309694536837514487675553307292201397549059432895777476788076344860875443639621855160339361536372441757143079048731077045148050682575997374211851032973699967560642758937934767184349971807504035891883380604591837543976750868950522337966970197462745266169507284331010121331071904010478895256811089737208627160749238817352176226664594111082351859790069130340139648202805590490763079714696700326436668712408654575416568876199228586808028478822644974623004544583628605698331558873197765280007952931983066891423262857080828110172652879839444083552306233695956217152465019520690387282232056356599661188388397713324689716651829104623274396147952323743241038952416336892703988524538463211789942700248270050448189218619579739873093094085908141946132638460679459761330966818435123834969066117668127060526142056641856992821471753942515749528149830458655894707866798398987243891691620627695939259983059488835932083726440895008610684)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [84567365122,49620195631672469641836537831240687690466720496628495398377067,169496610394875521007324708149417383556,419653282312539213219158978113881804769557421722629341516642817750,30830530399284500837729454481381079,4630230433353570021,25475914766627096899847914417198937,27278991034771880818596818637843109511411738833770173416468399249263630251,30993433484724132335349618262874034,2446464531097345688535568324535,85080409585238428742427960376222750650,23204007592449161826801109162465211,23204037341696174111842369117296572,298640688876356875850487741,17038820248588808663162994566545690475504801735,122853653859241743547153409809878033918919984918509825993201250182380055486702675125016575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1429692602637031274314835922155343638833691987042514087510889129618013722652444463646110095598400741608571869625321150999916996346172453076005726645854031848459216290328814760471549883081801265377617656636537756407709290989846690751915145445161931621799213331397914570545070816180666234959487743996764020649695620710943406938800928145116406253690471832959307179063494702247483111593076705961284811075157610574221739316684086835733097975978865590607263854551488760524254332841666721994102988242691308232721503023676096079972658851474810672353144924200032056620168197378310661060095215455435243284301856937135266894635077579985223151980894476248478455459963624401454386493157588622252897325061690070841131287226968531346684243921849598276824243912035733793245829338032562710471580130207979423072500019191190445462030298668694130730402535529411085266491260063728554851546292046475892414645458113545670190082357706156106409406188182327107593319208873479153565381850330426920294910273697389828814882937279243646902623698159670051625836758385760713180658104263257000670480113272097756009121075143598682683837415305728383305779648227282012847613647199354224878649851262897858273978212096522377072263582366425455612341061180224551014616740694444888731558755266048824847763092190697256611838620716550780489164908735111670666160767845241769861682836267499538016720700502372250487225506375417370483512771565658716644866595915933388334434701060524110536682404077262482926966905723496556212727812391696489085990844519333385503420870386698617096884144080438085454555564170032758234708202329940965416828899979561476353711011246263978433820635672808176207262142653119950668290618825101714633648484158504959913502045676320917542932750278579171591924468136627507922567758085559161905935600436248248703346174257302597263260415799688864042394283421625899535304513204586134541692467882764738517999497430927177413353401612317640708206626410799473515456269645543824087948693366641997456881333535279860072416692046075357836452800146980566479459758357898872288055883493576878788910368543773744164109067740660912676024414776052914545113697566813987126240688813043088681815210801920868064516721564602865805062753642670968748519265920387957738066855825735988005407084937370045504477453535860518316710060575331875840343754616717305137468670881078473430616263987301148165044426445503933337862938145472465353908762633785598506149577910719160312219478941362888862759850624292532264106273692085852633777866511633932589381639377086726488087517630699097957801733420091673365334276723078215134125656873592735058425867451261679901703392301034717977247100448975618826222009181214682656976808839836526547976133977083022304530917638557372343410748510510649974694255086431127068392497887668339996076733001900369588729027862)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3070237594866759871129879517217,25475914766626949163754738743679011,60064508428173338613856,4100212171067032228439365916769,3070240012718399102587788531872,25151406184192814905302504451315873,20041308556360812868133967560153329,2505889280203440895351949498611,3070233965875691740596769233141,6057152787069393266825749246977623009090175841859904903522,36601673306234560223588,19311131982071885530319834742987111,1709746774412153686617185782105441393613183,30505942512520507714423794463152513,164175317371640146782376423177386891653,3119751561396466806824578521478,3437799688704321234691350214708445243418557368033920997494506377877973,230706831768500629951213903547298489048649536552651694349051344710955034384875,1125519960302901315495755351495924477449901168597408250,20528215235384368305688152761932286,309522350535486509255924223]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 35324635727555653828229057654762682717799485888676139541946047055493883686125468494685564320650708588983105862053508232320099338981423074131958313726153668588492612600370925133153338841795119729978910415106807540758051317623814514091460866104420145265078667068951041090687138971206528352272430073207486648453001863997893642600151918898018844393540180373989926208084206503762644064155604447306607330064211821989062204460995385435537776789289449063984926889270916759737948605085699136598983428725778723951174190838925126279220682180937951022336033003260771654248064185723331844682341116586390408570274871070896956535518423222256063623904105744888671754028990815972336774673396976596247843359242065562637483570282285998901090319872713796602669384161330039911602393473729652691664897736303787408138855974120256425465391115213462958214551826298078729036813300484164851901132925541863638660860347130208921971507456640600491343072836563097233781356205512131700700456639678364299411368725755677819947736431294825985686793819484212132746180392865530659552554734606943648344880376206930683427454220734054472091376436137869312845835045922125720851784977953560394428779475181156954100829682362272997150213532858032079342928349474297064740441290467097495278031657570565322147859069989196383624663630037387977144956372104335960954506015281351317698600729328452286374868289452059302758694922893726027751097236090289996613273499184092767819968565032593239642628078350984881198798598978524189202160671731116157911099457739833605558174799779426467765914551276805042843606671178411042448943319635024190076361258529272327935374872104749605153036595323331867769767321726411087052951792783215598111864153406008687848436609069754874777124421749298159392919055969577888223600542078790557168021716439886663180201116388089918890754755135750476904217745164952350859107206418873137236098965244746436702121509565862477563086480146519894112316498830523997618531983187782634581794566054794769107089463357918013660095029351105914993376663690138946125052017195031576654854369293987476779797105861919306928665489483152640185955784366178458048988279394344614515353753559443880482720126391257649444834787218270141253434675559031489070974710734292937397576244033652922037623761694085442244189207274528469920983224645794445294960329425146040363718985047854749736341363345450852389138376679449673176337187428453951129524009241892033715975035883898470418341713862937100161985423129181314215043459083599503841962462296730579626237281025360704262745033265284841038296817775715150839934550343949557991758816415775373727160630624316945092352387125048165529353647809034772070605543489941172300638222045804982648052858103786741923013405761705241755638150137001246568184633251379896143947781980925464251325829687730879872918579100176468696749)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3329954960299301857737042273174232985883356506562210518866036150671872,3477194561013029378,3477194560209852932,5709682305685905000865890118023479454730721799,18554916987880809282425836801972385876824103436,3733781919733707576651456387597,921985396192463806251208749225414397803166146776439313,696982703330828670541331277584759812528660,3545662180540912968527198099989,268409573888073368427502103,268409573888082166668007960,472702687369727457498831388,114741705684033830130734413679283952974391093238307,302259497341767512012462628,104432245285,305886274782583806887565863,229723504920526464594123307,110337497644,102821304877,3793203032468739777818263034414,36601799413621734382128,115708041777,3179184781248341435964895009331,63079919986804681733871673931985397869485385559955565582326336,2232416505401050035355406680532455640767046,297423793991242605182687816,297422907880871151198378573,848832104045137,305894538869810857854868071,2535607095586705483859917183592,50825472802477636857281376254922247035315823402319153181137513,866424290089578,873021359856235,295005647204103766481148524,295005647204031198442166893,2416692306524521650802575186543,2232337407897719323949993558984027379047030,3109852876785516261938224765561,245917078204851665446804386282645035642,383170293290869440673397396374247520719503084033055385,253892933046530587659531738717314325146,2505862676308218966950254975644,107114896029,11285516584033928102555692421955183499603122852,33208048929988852325030,309517775130387494726539943,37339615137756255918763,3441152579250166444,166173459246060642724182800826098096814,27893711090961402862257,1393966072005861603025018141508533948979895,308313424643772492255566522,295010370147111160102132411,101210692284,4268572015819476077871829359293,3179184781248341435960600042174,297422907880734811756534467,25475914766627096899854511486966468,4594091676042730187,25477232090789476877842319741459155,37635375470912281025237,163513786309909755584467315408288717530,11419370049242648361624268570009117486297684705,30507269711186178832010646824688357,374784861645812063100148454,4594091650541492968,25477232093217513443796211951639275,57112416776864827710189,2535573237251068084749592992494,2416730996874286876257057118959,101210299120,3134643893879937777,3350816675993721586,3733781910583005487027845077747,3855347388884228852,19797810808792142836257160755452662,86178110199,696941492394576847197334737096691457792761,24502240312974299003035039470787322,27747505077725803496247984981842683,20771693327046291377819240342887171,102284237572,297427483448143740028951302,102284434183,4594091650541361929,25152713539559085437913798896753424,20771693327046290999479480192473873,2846488287203334930,170161873994442465294372205366151093013,393664624466710,116243077911,298632423996159799636761371,208707051418449154710689428108804528925,25477232093217512236695176133122852,9367181509603309132287339497766227332822846697238322682664,149812393067934484545755346517851862398563823557435,939944328311675563910648229450047211933729727422831423,3783299521305122741461758974785,3050387024349290319090063153986,18287661981695822283105577121369513093571713867,25476618072538994457226647624915793,2436525944407211570102243269460,295012731510465797989473109,30993433484731068329155527873436508,3477198975971040093,1881891328335399011481569401696,1881891329073827319744087923554,3070293210325411401241468672867,2535573237251068093545417579365,2505820363165887938671947783017,1049894059179024959331641760618,302259497341767508787403627,34388316188174704974700,2079965362136947034016101014383,2416739461273719753917286456178,39109007160439287978867,8600633083084024581014113005083508,696982703006201152764478089066827624717176,297422907880871151735380864,3179184782133857213492353768321,696982703330798930958641621352485758180226,696982703330798934585419080196373282265988,393664624532357,116242750342,2436495720818999346603846376328,3441161381785049993,6277865082452712311009648246244630455131629139576640248722,61873392569053578320676551531716297163178808853264000042834835,190096966100618814318202097586798402454,170161874024157863711621393336489614233,102284041114,115170384795,2991152077334816495582800190367,308310620360366529175755680,3070196483567473486485089393569,2079960525695456534581293456291,39699302970797993630628,28558900523671824005096054492928933,3773395996563116707419159272359,56497220452723183958112934563301727144,3109854085711353904159242656681,23205196053572945155724280219900842,642515589602803595958675721652855070464942,3387117599499919468162947455919,4594091680337697712,2436495720376259463441191377841,111947717554,47857481859109981452440282353535556531,297431321235707770099145652,921985396192463806251207996538528289527985093959654347,14005918903577455218296457596034950816995384269,231612120114239074327233864801244209365898351478191851527942395046293463276500,2535609510781779247351735950295,1388480343035991466508737271181790590442476,93180988773555285264885788127982626868754773875695,6253318193475700494382481974468075235607432174614900284400,4575940928966794225,50624580874355817453513988365992042534960912602458798120934388,16771489008522972374407111809215103958408502261,16771489008522972374471191223388688261844835318,2535607095586705389290102627320,3451291179967686497868678569087956726497554777584123835312069266512895]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 209996249862899755988594477546474749252083338301297053730146716246019305527244878367659482876228316700688430032881856226869489815944184893428008331682554305020257230497217803735976884754993037828617621764505422040450364196096880696086309209344923666292200588531956763951264312104607239197192973047375167163480329471889501816624985584595098163361543931538900441823702275954053242332437731787318470109181646248173390657180452695538661227653983898613685848951833025188154613221975927893435004344597383531731800023985153122339443748537026443135744478478234462138322491731386435931263386556875402711552181260821098738432507996896822055536141050496213870598233907709827604124717528546124482844613427063222258098563659068121151111503207523778322149844592524880421349309551107571524296572696021580014782054760087596635187447440256843747186155966839860694517292493445342619533606027871846645499159115418196440851695389561595873302994626824923071456230555407610931252546317444508285731314669043511861613172319847616576966285872412000141796604899886933354166602585309296568203226042144829050406016742877143289996853061443032684681876469296102585629769460861350124247435956875268002214296600762717305326244839557466709023836395740459596804001160693026873546836650079509853157486352357779125608360594422680049107022793394895416781635098098939950371768975003188940603472232621096611021633625185115791961238091990666240064479081116115779322443467464108365155525756804379299856801567732053968578917205594126088435033268620484131780341329490052492620016089911435453923684684404949609910964235749565403455005064958507083653688243038458647737108226613550972194903294882082598146831368290029356778394397829362196607952490788995845498704050233581514539659063202161574155389631562087634695470431613133971114647145131133888717468461611243864612615113443625279168606212259571359365991057727940255496800168647133360395760220271381542894855799928407254523830433808044206702601208375652670160101536738083339959011551425967514194692968221993749365836102718074553821655995256122726959557301671084272198227096409502231646432530552293693248950263402975487105251391732379881356666487080478783002976012838230464711340774260023428764538076290053090762935305187904321554098048702637492179057320839859010273561555706928690211932894962785031042004689870599329305463895422099156474218473879241704029641845807974041541284957751971514268564966728287064609118327326488925909790351798987605823967608792745626337902914822521182296390712165070835687292475751691795287946733225386958703834617210443131658850731321678173049377002797514995535134173312536981942995930867909032323091527378636014352596253947203750698245306615044700267813774621987723483652939413773159984820289670565166581940977168723177609158383202862142855325244906726258326489694958955916497850055309811074944696485207362758903112973641282103044579751869342700762594318510235818510845761653834206443960962098507310818920708504603595212113290622411160789166023258545879190456780240841491357506362112817422400681665828335178550290509145346986243523950651443330846529345084474600399516830379469712887388202704589520643029337502344138625031379731367812638940858972827865998597854605119610156642929591982143208298998792847826437609146454999415906326656025949610999111135959082296407767367204510099145287236809428144253463827406188195102910598243722)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161711646019445847478137870106500208,1393964742615557007960996494420223915990133,766340221607830099074268491983114377874826180414151807,307100218765186205999897731,29518267666326742801541,3855428741468232838,26947356717651407690292628161452296693681885244231737684368565261214588265,421300394028667856910047553572855914895489327596432053282775407991,19311062657428357257337145840868728,516739859269593178401133923793386183763947697667266266569487850885,208704454953063711630667060735558720902,10053844278560641966815183577941297965078200855231376301456,677998703089139364078935625472311716714823398778822351442427157916,2525695109101813856376252472734,20771713137713992640713695520759201,11419293827322010605523841900147991065182084515,20771574454571847336582508207611303,416361669958588107558944115659418396875140232971010257091155631557,170161873954822339850827792395515403722,3119751561396466806824579046859,231612340916177602151028416626471375451631961857269049848030840036085711936999,1227286875599762311500907668148751079717304770826771954,4053716906638188019,2525695111463248951900774833654,190100293683600364851111315795809738232,230706831768500629951213903547297284743059313218770605812049668804704526573052,170161873994432792558910821177806790143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 114189643341179612753409975829000366315672264560475624680831408238971544988814448504675638472618592768223212438076817052153497224239458047638601284195696067020558568682268131212334721466924570778301132140424090139438011063138963063164980785823965866131698968084352393004759780387462248819958057932044536824749122209740898170047265473803842664279256124720609937177861473269310744947469300063077139145822433030256389177443017456012880931142617587749025804994778987917942023929862874415922999950070297428973975477812311852891080380863870077113760092885333675963896263456292418883896358324887984725077165649983909422605481543414493591318095909365096482293850719442973032146699947844756013450605192427897357214749779579896959191284821347789253854594221119653501331733607188512119869233090598721941415344745864336760246176823775958329661931585240317449698414606643628744424626168306811501725517579659873754931318049169392111502443014332500370228951737729357396517942371397653471750025464477897380302886460501169632669453683323097637623470145612425836773516886443492261757410585477936899190416415742244136297455946815698218416648552230746624627484750816806587864800421619215518533448236571050406352984723016155001505649042828896098726273946674421631501828863227529677199424838566376790945284011972083544608589868071760987948145716984587368608306174586358115661157926482821749458961491968376871381644461365761129646958498664880260861782260482833295343248934785343134033729004764178450278605829816587289635144090006581459632891661121557515078220089272913102875421481655727585197754203862591191253219813364488368767809253459732307282420485068193570122055388476018895163046607763418534815883539166497293751589082757002149908737869521602186461953346100680506486593941290262452926246744254463408302747572241414443360478120620632797684251053524120992688980224195057892936215391269532751217683777777258735337518975028740890750487293824321425950444776950645335766504031770466395176259351419564117748037993611655435350086784598756557314800572791796961598508075169124617890771967499757193516009781372492755635656560730543810145185654175664947916363123263586264916481174707110943330505664951802661849421588118043474009344150953820208750069922565983300899634330856123386542643762208110536310846740007068036752065294916218489390921220397440247578794764249126412619773437359204815456743372069100431333810523995334470270175227426889716923204833612610094051834448735818542218144695042557947942429486841487179370150329273486251024484671454797138880270059884427311136966356212552522026114677187647171730111485821289388748111872363825506143879899278166382738455443102330036844179035927704165499534060465255588725164817927503092497803786592271550753118937988679495987927884184766900676430482675075186402856414163769803324094749501882841699606552480148228153128)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1393966071437904609267349888834054372466197,20771713129250330969517005964516888,20771713129250773691374776335932956,1393966071437904593549247964258858303397411,1393956765705960696545838959361300714233382,3289472255572558889435385463086202939627400798918757635198078208089851,20771713137713992640713696326033150,904026463938826826590348542637734860861516634381295363,127330231016538106419259218185445138641752175337965851139583138682419884441202472659099419,33207742636835680067404,1043089252487450508726476510483672477770620619362330186172316005327532168528221235300008894343,26947356717651809449323621562875403917938522969284897026139626086064889782,305892768721132872779898807,2416686262338794028546111676344,162181475397772231453370286584762605506,34535439789602837733315,89160208999414403774146677927179907531834786226131,401546906197708389788428532126186156387051750026855185596160057318,27585315141253940307407638193151975,20284846099372637051291845802958824,4522025277860913132,19960169089388443691848181800869872,127329927430053198299213625581499873020308324183348600149176249713971848509906161801011199]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 400904789423815822995615450044794239247538319420051092255036351130307507875864413289790692387262712269714276170545076623802069669499151641063346732224784453205577688862146036065347424195703684102605740764986684423243148565013299462422327353082596355322562732140484471328465859000499910149981676491471612857620659724646654935015321974368760169035934175810214783671685411033600210166369567045104256106216518942392537857543166975679140751696397834159035070722537324882197601580241324992836106741921838116839770818732645706983788171811199061644560790081277275346582747261389365940666336379138102851051274998245704580221225857062553869018478667423036003954678174856511621467713348606059995252103346807041689909519655736816420578454122990118685021291403663133904941967628575477661514471299411859880040398129290509193203382375287472222780679232538991045594600394619400979095582578886958924448776566919548985593713003743457585458607679005037522216777427755275870489827274985424585424257237084040003735146661662542697440871920122903387362563727933651339457620572483944015029545940077520638037551929009187593558669941169570813849870926355295364744600533552603089601806805666909109667368907563928137454780982031177050227524391111024119267104278862304912090684533810615289542367922099511291385640617634630706452071001901434069653090969431947664969453842126276534611800304121145077893141875658223300784354995939345269546711984493450966569494744219924431414091288283722974259009289238539817939636609577519634333313636456584007671349761366004873812029157108143726402442582997490204646308520442531349148438861627985003613970446562614721415409654966253425890106730390476249765695499983271240962976269198322528400999575230974175297666527415291415990719725833017494646724096765733372634294951031409240342096975207343756764139392259034455403662447876078921242101658246837005738874232522978971239556558954668729962691634691084627103873994614224146608252539643700485403265467246909189885860158712272677170436669506623803031081290154240701903659989657639942569330104445734930332852134846080360684783538522451927368032831354421621712623584779362482528355144925078356190266429955674812223631996068777866487033217750717248744315804246258130500318603469644477973078238600022792184131732818521209113002330035427088366062112037503290224388026273086008676644162393898916623411108542176134379732953177938455975311567816832681903078313389679790947809913266861018219185499766797256910474195337197830174502212186752855915575376573624348573694083342718713361888223238183439607805691459800953988083567223122071903575755231480839763653162829244778560387180128002239023739305230273881124272778258579754068788744568840688397466202835631428209764573110471898344055150147974070175902888749912453738840111375534410309428)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [49016956322978893603118890253276845689675484066099311504433194,1393964742534427373173167217498737822539820,51428270740486842351680002423391612552267563007062326234587205,299847991904976554378928198,298640688876356875850489929,3733781910583041524623104548939,3278886627989823564,2047372683563902523174201533025431130644564,3440877671008903256,3793203037191682791817545261145,212686864998865912905658788873795641434,25962752060549764298605005357621340,20203726429768160349068166264692835,696982703006131824495057818981187177652328,2047302898851339090753274864371582627487852,1747854415960913242905505209831626601406575,25963376018602061139228494931075190,3169340499331282296842928005258,5149929095313528188463321588075937926985683509796691454264682839974039,2476109802223038812074905936026,36454063190685164282053,11374725009345759031199186670856220397343252702,25151356648453666738968736727507167,206051029296172733480382612589713793261,11017896739323701456250471368882077628749488442,3070399609965988300788579672389,18377159001684374697641399404562706712275689802,3783443396465443939236560544088,113277394789863696179121422520314797497568177135965,372733066223646276905190830243802550256491482429415458558584770006628546027891,295010370147111160102134132,3329954960299449028195529853324722471564493784948216026320184829452730,1911609144309572040638007353789,45499641873003695788627649513592779115261740097822794882253506975911289296,298632719882923624488346066,2476109802223759500195002753491,1687964715001827585640003143300299516518876,25135168743536217412181098763949755922553056963871762836445711255026493133324060369404,298640688876356875850490365,2476109802223597364010807009790,310729504440446878503051775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 54444187696071563185931345676729808551271053434495246828113381434381784327312388602272785192357030726895404844887156627534504167951430746921661645649939161835154560814531232545952584897855174538231263012899495224052592146908162645978247136054490661776617990538056537024161557708397018415941507246808837008588185456532948463166295998135438302651119158158415476445163887354527902638007578252410028045103795693608919731833765025320132552599029835372898701179642387799667115654886584506620254880115386508698027469588852120427032166705450639262824974466516738273623199595510073862366840684616317245070181413784350594853432809687690703679286003081747020814491471456839057537893187455626872182029977078880665389217756311781287564095186461158436584540777278700388399702564388766523255380380845228108499206886247860147884788334330080102013027837303390559141458018313867775320826724104644700924240783936204616938206176229266683920300409332085157685678500012746026102434659615498126604130831171651508449626635273340296113337761166566519948234737030800054606725764890549974954339226800259188455045444133009157858596938909496058719417762153525151300578556015206200282204261816281277083362378060231339110744634670813652943549914588098650157467102703481447647590825282655561040369297017956902805247341735691570871857974201972698533403532041328704461766782856847305757610479743930164871722580482940222620664336654018252896527248267714089051902495546595927942680749875096352647433406266905477410873132214865880874698510356576818064650899575542110248531818943769041269754666672513716698013127179283732209832656063943112632528105731541218140749846691315751321317813014593332732286794688439900859806649535836251455405049408455563196030747924258541753094594319340013654637559335732786779990587045375988915160652999150386740460598416380189398636625799627179535698449483623444126733664911887487116319975690602520723753877445459063405745495006724131823764911305155444375902256254740887385442605913060033092548497701159617101044555612652564311873156713766029874572955767559166342249620217066230339734621609858327064813994908325715227873785216371165938300438066565029167314560207255035479080519899222065509684756744043400799844667082790943982217852879232017387649746171690531404560929734261919689853619986647880147579576895467271946809746399281387671998679864303092303906996349563176065598792794557656778135503195315006996402276292098730382613228990235624680202498214146889073631100099499091953217630207995011142610681365151226797233251577149234901839617904601444526084231118312701249362807937001622875458906996458235464161194897847250687307093661573611582200355726190900666944608410596772031075040393768693039357019426626229613524307558215096231684208981950350584512343610478280363722353075411639715714304683514897263141133855919818084034723174143038785751190846310097783679115019777711480541582727987605193800286429291963108762)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [49620195649634325790587419809090788891352552943009776456868511,113277929338022908812024056171721091163050648085154,1388518230091056512478610488508904948212394,6057152777934115981918937521635302518215027138299496932070,4659352216733573243840550605932368407233989408187833295628,696978715322273208258412699375977609831181,8430699930191354468898913707746744608578511635,383169562540061668909003976271445498949475916745974557,6253321185534838643787022582714085789187812514978327339842,25962752060549764298616001279206211,125622350026499861663170639254025839434,27278991044646113782902023290681863717341674459970414948546880343634781073,57850286539813209777042,696981374102832854185859927442766586454934,2416744297419774144179768566679,4143555776949232536,92450996169336223827591486604006211478171939677115,696981374102832860230489025515912459887549,3783403489073273679131273274302,3477194576313590719,401546906197831121581523420581404902554914918267076796949369627586,3329954961504701619212223725282160509484981817648115929564430572889064,49620195550849601818939417627282869515185308113980862409647098,90256246018983941599454038764627493506881174807551]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 890655185535112825533619186806431301245083410526259628532835515207228229226715588044114932894395993810007293689306330831243151461594925675079227635229415905624413065952324826261922532361694226945328344948426903147641166205642957591567167786435320967007191173131363281505487040159646031309351131082027091638382020145538565404232619063779713343124368321475112385160095352142058016964565318462183586765665774408932611521043867594432136449628549152775030404353553704557029130074235231448808479063032804092342271091404623968185063975704341914873118172866332559763230933084552156415978907601991539549868640793525650698573772989790694723935528548223009466276960347751365860711399910857435507801932860158207434503341409685797257617985611138831137455046860661375696714049135935598382449132634517071688747055525695048106175187757747478245251790629861271777753781107207548250067485815750603151251850599409233167123245283912052231947981853383216181605555919185763159287671290218176037483961337662860000318275203605431151952733129011277124300651991801271658562850975545862690740775216458452091023894103579750702822189016219634085122080115241514119493034753076261257248308970233837002762544763866104521085186944515258042841071383424220998346456012229195259798752819104794113341036970533885700434249101612872444788296246861546885696934620338348575024464389761500688081717470305812261090382074642335188545005900268244197484566696148275588224372209051137784120317569592434513935106807373419686817817513903221711984044313850842985798360447102553008684265061570379088098116387538319309337702400813865841550112705371560148683383061320330934603776598080595223512415414195367292614941561214278103943747498538761479751141768948448909231837742006308646958169330003031630471223272633094365080500280301793206098381301180042744034199432568332158635583442260892282850338638276550675631245980436256824902298928611404801796701045149572220330433494953556791634978322798831987902432943170666371424375903979489790869914454278076191332896420602527652037852886357195376533195481792660772300903308911331869929044400272535598454075058436713721086978169086613883439004552005907840944216501263240412947620797549074352089053435596198320829730334297617830667179707362971096426132588883397383443271308418540722510927400877351264126824793429663391143930425311245274984934537064156444143492559944929421447762306095569628015823637818287194723598765358576313163960342047684721062217196673829338133880146117740715917760646293063176358842156356970857384542531718745190346302332594391382928351854952946027377221367056110880522766848404156387596528329007255395627283044752905258862387385709161091361309000749378263256831393451982031648649666154529447647893179083978232609400271366419829869545404540538178079692797)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [30831174205483708178605316191986762,28162455049867004954335050998269463724716659097104797094499000904129094836,2816287079746086723948912276026636166977727175425346370995769324149665508342277303,23071023757279942442589489364253923262283695735519625257122473137827768613773641688284,14996783923793108564448113336857306821983770145196961287621191277819358740092984141058,36454639629449380996355,30587141486454842164229919065679111,46773449817457149634242121503742335274745552872716,11374741328278187860635709452838078340297827602,28558900489821458297999880411325719,27278991044646515664586537488485284998510070463092147806840882151218390375,49620195649634325790587417150472538044691593772004077885891981,5709682305686148469074583907332776355587433870,2446390768911096703298257462679,406488642565621012536536621712355535226097478620637992977785857473,295010370147111160102135234,2416750342048872217323494319555,309520579395704286870808005,223469494556851246862402541386823726939275365199173231606223795872148906485228,61873171856757464250791922116825499955590848795947607100663286,30831758439430249393806041936733688,50825399158880401597389611088370862176174129776401291347404287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 334665260853368546868398062473989398808626837868323186453101127935534737312317378938443139908231557847146759432907110463135167981568415883947754882007992598221426954175197410375060749764952975185884838761299430077780581742695366502199527577471568102863993612472808733301495200960184209650733830787203210533024254459523622786151835288266577713827830065080712027149132408281611427950392756611149877387157093412533879698756042741524409120749760842709591301797584302262023452410626306276029754102471961297404639006355221334559588646808751169944259218919755972636642207093842012884989708714448318838534327761784258050115249105944664508049032249229650239664366086939904004926075159239556493010558723786948585742220406037877214389948338373915396265811196712174926885531177710999111646263721488133277751868672122268713175114667503202872777042589864201715932325798812157347001324928706916463572059902644970359062972924860750660095421031513785803294985673762782897695416268995319941133078315842008563341570356824028298772520611107590240406217255202878232568958330463798476747513548000036293882180391068289544012515450322242631659246276790767839411649177008371874581230031131970706867261930219271998498294507586223362046116536554027810257189639437668321128271136273971181430492165435615456183786742003215836965824382353062504006752736726384875842069101296596431063601969752687340240503369081639800303604276862605697769505589393357571919234310639399643075998211254353267898345791051030944212541322151311653515930639448879970627681513079334445433170751049583285038011084089396303937978395140446033075412260125586823165898624646808951576546675868137720058605758296841879590660902745849928056646952116841907499014150864932726361393112190496921533012821362243208769963788611761678016959986031530956249938607118431610417170677270914559256276373733283337025253941239789701587436766741926158348949983267758264418464325142498422604608336447629453274969093858823285029711939884037059885203781824057869047088496608857571351400498691070424880890718095321156626222173985175966099974165448890325214617327314820296309243744211075019546611814268298535561468274524954928117981605920608062785574586771129680246118650891204853855812333759322414654269548758547034410619198291869518665379944381744336665361290355849645690825666793416845343911228384169506716893919207286640649690563918592849623467031058587592272848636259079917051036117559103235790226500844259105253633753240204931138842006249259670162988213940759637560426911521504173284956568958788264705982774767652834191514189582786532919380074700853621446111653714716765765864557066641021623948684527137438890391041788773507017110807312481766630490092658934240997542558955839723662358517224413228552315508755902647377497304173501874356196753458417604759016)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1128509826786685815115889089794572781299967903103100431,8430699930191922445722685432637479895910229525,5841967860068536845107952072795673,3114405127674331008090423922740340088298338960077605185070,6057152789262002659983815569789321338335113864952194967272,4558164037853521641,2446464529325719640744632395499,25962752060549764298607202233394925,27747505077726246326192145067976430,305885831952626452661905135,3188933404174853874,1881880446232099107913772541684,2446402867024847078016340043513,2446402867024630861236579051260,298633162604781393517586173,2416750342048872217325642098433,6057152787069393266825087310267733186888032558233259255556,2565253571358393237405417875207,38872361070713936705207913507909768136058534299449815845155493769277843225,46408074408124424391568101048736890941339315447604,272502124987514570634266953187492833081,7847134527796334025241673621774828254453956062709342447420,2416739461273719685723133978430,76740364914937124618967143480277184921618638768307143212738410,3329954959897665477270549654633752484015514023346007303204512285501393,27278990983755413287646605145238491934538157468255924217153045357961062360,23192440563041179072989138543265791919194595269520844842564905683730934787341372270566,2742246180641731850986530560356213586086329767839022627726975875322712095011547115,45499641872996262179742797025005713074858385198087945452723293492618700799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 768580239899280366112165395529118475373741207183632456246860604218462456691609971952939521263890856949740579708224346916979673098997823136748970494573595037224852627207451432610719121950157548552140572891503334581761464660912527590533786255880572893917609645130364379087312216256659707708851336693088617647193438910598817282693952515118760434977177675144637522402847106309821114276012123927161424784589550049799243351435161238540852762949238227748026174005251918649987360582553821542311527042866359114828037790056735571601012249842270915320986804945913153299337398067932356829513490632696862885305904876343986008309631881356719697974164328340933691155048953173940038083927600393321160055142321749054566426237410986976284630197786698255492268920660500452046731213604489512343238904142316817892128724942229117736578244297030541822545400668202636288417034265391553960200110422705717919061039359907464633067180372467364771532574347912064593251958711644335355125163508210619086029627609816922209325053600276829199155043147002320191549951358824451677834713581809521868330994862063375785722906791093434850433701590396774242439876584132115198912883273696870812912613137756678612578455306152815009569526263294341694985348261008542804807539485269274425201563139121592753183829956097937963255478806434631609397620112008851633111419533258530994664054813491149508929169479016840617793188204949046859538931451140935035069058741742600781384448924638121569476378284899283314329639662451773662555434492714773954588551496847761107438078399012402337861127473896683183604781095488337283009012368704812716956147931888334454426602327151070965320601557146836794138000833534209049771842187073988296355360191604522373513447479871121930868909483837098256438492184030828552719879267291028779048775094698318382369420823553782350672356730270545517855935282657436302158614225662206352922692454543107629244263259619630307092052808022437711248182235062271629085518215553170475023149491304234805569970714139901399645556165728458824057278718323677750414599611431450359728712258513876258566655550237264719093594571048875937988823130066180738629458170286018325510151347367508166353098689815945702088293794015994693183451390738020763279328526244636751698809456405061821531643234613286179193729604714345418086551929097234987191145067778528509364864319964258237001823782808666620462619401826787062711668052690539521200829855779165699849335361374524104353898913693502295311269054551766268670495169229186010671326320970062942814653876342650763987504048191702768437607924581759956786483120798623123917494338782690956768779423078593470164784478594605138736420866563211791384634078808457065909117300285294732283645566366928819020440033313366222373635860638841005768696730826502996637068852787566724817637692737257350067445608917873837620076392)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1029138175072186824816761927208580103973087,3437799688704321234689157783846487300796306326208463959126410661898521,30830530399284500837729454212950303,6057152789262002659983812649112403458780760157683564063202,83165297129568042569077875304137373741729554109924540674910699,93546988865121673836628864077450411464732669651440,93547390294870795004303412169644019394133082253809,1262227814618836263251533060268919035455910292102840267132347321999990444114614917993306500073683502239195893420707479780327527165854503387703807]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7340472140341982351363642975409050756653199285371437833162130871451133991251523214728713869211431284397680118918711420707022169933798479049026438325478641239747735007155862334977745597147063135938547917749256075458196565246973606761253016149435773046461735759427447009394312666589196463735288162641080837588870269533835699525154374328268118900045469469964651922096511201046728094487740964736416650275165796172113625539998260561008897934009495504645737613890491473071408423049937245815609686172913692123963254143800834115431098092799884005204341878560970147494689506471953036787547109268485790629960678455453671197118928048801336412369563725940043857600571822025862290549918257739664945057371093622317297572513477620612613095461836127558418872223357982818276745402856563158855424163295217325727287519217195806541261065431673964417768815015994033913800378600406213781911681611128854859415703949475684313538541347383848611657917679051077671063542051662915201506537962207767113457883285265900248489978604904306327872194472156723304821624262833933087608882942564736037538012327757097459376065273794817645687037614531233061334482505563694934659461249163899079209000900142795276862736184042761422348028088949780262348835205601264886376216741794315786175985308371303132485732338988268589361486909949580716866211013529519206228870824418301054696715637718434281864811276064555088047518236313572391937318641156309042593293845792430633386482702544247257222179265370799576893721251110484942522618654955790146063059000658677645336934068001818807945556860814166672230609482124356846384706189811489868176502575315007512085306550225591986384903703033118428330024063431079685020711382093742563406304582418019562124102285489152964491942160423429073485435299119969754829433382567731120934348575888353400018449238247629085347717802852659398797015355216263479782733554508152996210277730012955218629010584858581521385322125495598724342976804660451404064330096004142836625377071565796428249568830288955462419599276082940117308500060986867059894712865605397723966727033672697042116084286624191458596266430837410620749260915119750824032621134565368232719115816945820724572968524245411111193664123444933772828620444983980783673328334173397741384122516668943745816403467391505864967306403115335949261197364480261914570496231213619483580079477609201268018100076885373524813128365368581860920882762027876022966048315198148207237801852291840962223730733025156580225483670805733715233333273519717782367305031250759279506157510790258137556280475470616365312902826107847398004706012733838395740935784927845110570246650605135355275329781065801077962967337564929084540403699209154379437120154454797821440922008475598522028418502630660724010805437697221454234041059858274498742194204)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1233270264150701024643830110311480784444346035626125996,305894687524834084006570669,298640689831139785914067630,406488642001551884459376548954516934741342241609165807648545352385,208702750844343544993996754340237454019,302259202175821545871092505,2297538519962910168451314287710650398688221978908023688567090565680174177664805724,1383072383479311506881892242318220659239808,739398533845459309080055255018603937839448261435239410,2456343869353191342443970833397,28162468534780870110729486283157637848410646451631006570795432591525587967]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2474048909150797329693625842243516207798485807862338025554661911362146753670680740127568029514255805196610787959904870694772703837234945144958578751158597765091719329785718578351148112512356608959096138246564568390602602600888355748151365776594449489428121422063585137008820280172238507991711249918916231061833288058430058885591099256522557930075199085438859375880849900184501382320377698534750864422847329040241070226351120534458891294766427635436526399040238059819565589423198433122093566367607449408260202812480348584113815662221908409866947048561839696079069028274714200810097391339990729757901259897329215993460985122127782703512495561667065313166977578198437823250788007621328563256696655730157284650164725465852760268024338363256029900084579307338138365730732197733116082122326759628083741023957458391124013400935839424958294586417363787179963719905067813046044604949043949554015206834416168358801201862138272305492642282658115609012002270534633316498254617144763202722525268251369429141326699558020055879700832707219640324679205255842486896746825450686182973518521850300860008296931967151638756161715385206001450521392199542597973007434953146774503192827025138996312053314304945835757764906624961961858892571146383428744282113279853585837763176710844291366204853665510748697467351931871749935004427386601825159965320003694883422220660025366437953759781058071781404449218159748599656155926118141901189192639918605830306022221115462387355260594249958209985605272936688581605490895603506794656355811852960061905959039031729609580205454385131091074756323061969244540665784815283155304226403468112039182502808527671102398443476955529517739274331405301175913918078229433378519679290749035372705622988530079159852921864380468049576369042734857247350068609774115717120313413890641616770919882842655402590279199868950921472943880060791005456111670582868395592689355664840769100496388646876071971877576180691990666148238852247072750388411954545564136574893752006449189734481575082445061148768632799894624575940791816379411192563944279104043068648215259679582868337418876968942800002667792552741391606142864664910935085224827615761413839240097716135048413594621189592876168301699832154930488520083975114004233021181189402719403743829678690157169966593520628836220051444048244517191234058777244317933998492701234099631984954101079997213705695813703428117529573015196381994884042164351574986847461625624199351539103370858156096994617675671213114007446408954154082252457555059002938199605176734523409725738067147290275196830743623639257802546915800886830183438853756134900666767192483132159646026062391194540096133914980251131999779967203849872679727910391482571006015512222418807317531900911359565682411319539434345551179868178278309014876010143328198)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20041437374668122488901878852758662,3114405127674331008090423922700724794130872431336231972040,2753283836166603112553646894303,298632719882923628784168275,739398533845459305090992063810808005539198667506757029,1677075683641209413532769333460613180796338,3329954961504701601245252588333365424923744298731095497765687705644489,5068878108174731590130178791575658834559746346408838353592185258946004,20122368977741343603408396153007574,2456343869353191357837938994647,419653483253432358710016989969406994777493589119071701680121621976,2080011867345974157466462842796447872036316,2080011871077947438941231208268982317198813,1556418339573451083054562892822541175213290621385143658511940385153691144331265167754364104191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 62865987601954198774557992249584578796830185154830205409139428617257476179090756216971936829843828900952401820310954174074743902166122285806001767164244971830739377132109389369664714259414960642120583073786579421181845962523441581662762850809181999151052601834471279619119717539102205817344501845025140262419755440719621621714291590372314844310451092333929856242272072521303276032307227532566938104206915519970875557696909111123011177770373674350846673393299543863329301416561048482413544439182887423168799834751760868536852206368972124884252213645826521451792555807638565504598455538244148332136643290846429822577608230441379234877495609864186542260313137428659948125408650703289111443555098612151086688149324672534860378799411583084400569680052595229591588349017010193067014465325394318693445693281225266882910492311139911059276026117027237741162532569377982384901598115989012390693953460994736521267039426461123027510896946867118474855868209344731197684846546072365589005223465888851359526483142247633148380250442727271219939234992402277728294247449974174967649712515157744811926708276706507935958618527457287069864709957657817605165936682652099145413906589782115917717910230541808879986345536820287008428964531138429575214417754338922245730262792191434806630917686987215343941341459747240107916495956479103166695183881632202675702549435843971959850761116548173483161868386322969563733278328922901996197833980962044843062757850840062664625621070128629964776750399979434781570434539167511882495033269824404581852519911914406784971033714860800104622230677289825615105337962996707249160367855892837662544360707307842892596138944696181423648186112934848467734218294618347182489818215205406855662851496499395866731308972262074539877902841911537359955629527064483088654248992654591926292690630910431541737451796962717444357227818952390870461695906298868682980965859938222673822617185519137968032456977653889036688599161731350770748701537297880891473968878348526908819864489277455664281359293231533680226243351242817049218894707836767486361001074560241632794373823352032297868564273895165323328244758219463613313578461939375017649983448141282576475666676516545942515307506776954895389174480348334697992267490811143005788440746627367653943097527336035927144416574676903539715405044382770046231442581182750585218516452116720220514088595962580110890946345231638689098516864453341888230420788242578963701586099998597243873202413986581070025513050020952543592232973691552574850642596193496223959673332905964253280941577775153046024494253005394467189584596398549971885087305834922562469027180072653691068377833643415650804314209359093660971172890611713379677181466343619347052880826373000318655657624098903322510006286528421205276685627269345722605901902488772095346608722024445)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [302259202175759942882897503,302259201455140027139862112,85080896432399607639446655659763576418,37635807732898591452808,739398533845459305090586415618734972130719722481036980,6057152789262002649094779909448928922113808122924617346759,249905248999749881418699834699969441480,739398533845459305087341220147197728974055245834268471,114738896242078332954965818400765768016904768630593,49620195649634325522831448856651486019687190109563894191009691,1012765404853105649166312539454739117256605,242366093081612226563100362540986600533257819969297084632163368820798650175248391720545987462432228624249599189176647453189779434,1006417132779218085884157962333244513547623668790089154396594749471482097415672292006358331391]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5528980927698197661392975460863914741337375992176468695029633096992745405989442552050830594425170586103032487012812949961238836742144454413058054696489046621921066056139979115480951581406060218722956295456720340152664742102554146900109425986542315167737036109136731959218682262008472114479269571612464305835540842970041844328147795536498010928496773913305779665236627579161304383577097490999852344433051415640449748842537555725690707077983498961926742181348255789245983956649883075488417254312519384536057405134318022334408231733889980833959409371430613235375675046239436516939488398358958482075914639062739706849906581179982440900186407057570124124596425278414002216595913749436797247066531709299772535150361224825535348332032754808910868935368628814680205644011429624487514768394409757538435262022033467706615921165261968956408795971431709877900840151877104345134307778052077870346012910827938539389251012830910336210061874904596408839315702401126354756819848917253130964342610669027110809884918523796403512197953579728694981184045974456440336690291373685065520534261516126462774164737959708035540505954110089147367390386550214153880723886194242447544522976204492294923789401053358346631303028949174755515720336642509618515959003897433150968374059967868427699414441567204837801667737878800325332018164416578725859632823452376697997464216551834053586697982046185613558486875426680239359718159003622909944813267623272405511920817543979591469198649552107459145687349558325896243046596333560450854966408602324772378313121647263412932167803664847929999285767089615017659073602241271908491468729382790839300534599524252265310585608062489674804213932487481867294271828375494180862503607681881426357480717155437651753006036384848473299568553212483619503250195983576753906343045728235644151823750051476627241696914513189894548180363133714299972607500182131581855301537960736772122895265887570046898516785556378239875639886234659150979036291505490213485437419408613931909014747654783989865282960162870921804981752353650264799371062106490285259434674507095380925444855921172492457558187670344091457065408342904389495155799017658471474642021905866443081814470776861891141868718887311121631778590025284049978299294312747185405484968688860838353973013344830977895912871226484658176699365449274286945176597390726114905137766720652620005395742310337548499582305806220600204892483685690821069230743998857897792359127543556577412372830218218321786387384093989810076424630153519490385875849292382536980884299711603575751288883960056358239957485562019518297562935499056294531882167048422180479183849475370724386542686760107811172464695945658723523454833020767779671860898134830335030531474538419518404565934297308995586366557456880571205012730102973630694192716654117957577)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69064293539572116587848361849604149212712532881525,90258610088557044078044582537499632696561192841477,4070501601268664959395666342150,204711253635235128333522956478534037768,2047302898851814514132383516296899091771660,10103348094680785784847311996399648273140171566547461746963,1393962083835076601077429069001603451367713,291384330485970442934989101,372733066223646275900339499373228903389887682142515528620137740099424638382470,307103760972314731852050824,203917887992017192823413183745678297262491233818004340848232042866613453871115349225550247,6056805547795283637678841968809358742809982173391350378930,114741705656808581752764157055650083207239662285236,18287275372409204407965951959859107789603942840,152007945772857442984475133914417482723233639608770,1830662099409725414288966913297795440168033874059362308320657862540034242734109155,34213782475088715806484518983391612127578763313258737093704405857063199743667619377816854503571559949996748022300124719788543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 445190310276759330396310079757542903971707662104789414873651279983823950184851442948628646298033587086546731102492724039877564794885402315784428061599318042787855949539444864068726621758908371984008102925988276937828426269190141831367870567642524585296311008141852311901476235767346965873580889371091988810496295740469041200358745613385546819365957054545453819432360249091778346640604804323932801531648753052913691654230781053760626580515661632021792138390302415647503532803452680837828898042593341367833683881016368386053627398586562675739817179637455211401767635256437696937074251078429478729109980079630622104785606634031046569320428560976832480097595168509678788502119701087652074616698681704458236906525035700371588739708605591029429122384851306504051213716330028569642780892260324888904546749514852602074391180074208476041440747888336317594624908498968338071981749758387465964822087762580586339743952311763269258737460585775973294086675499351782518256747373685844058384002577409190558912833420368043041336528337682238141161273860427037267141605472491069382284752907479325718911802191341590103538491739596396063546176777362227472789423201226639225520418210372623229013046344748862587055775271533854076332909074425823985092103563904189328981466982976638818254760494375235203514945588927636436952957629268157773183834505800197046880104518382500258697840219120952742895621348196622213355458560147522447908927394661088623030646707310613625593416277032318745994035784464344551533935138875677166809325293581502169944965336178014436661336362972004693310669151914842607689078132943694791616846282194059116563435822457543135853438598894553407326463674964901627571288013066123511175366642329654627375011165759928210712654115800485254637830944637005756853057613499288498606667032337383637262502615597131003654902271161075392210291805003462169179251547303087948092988496450043874978021622155942304164139683572036502395507156072826358718663586255899118723991295979286695046003948191091641816304452961813780142981377086728445998261518518414685383173022177249076806079431894416603888775470303521621695453936096443383213714973491515079106304467845324806229276313733499718052002210581600037254461899490587509762019588383951173732848347469853087867792926646071051131778594323780964837746549010009724462808014677163275310542757885360749837149110170445097736917743199484002871842080998516861472287977452945530541567774067830142014050945913385567284982017944718949849771190441228481674271336810127130861137467531519134188972499759808338817662581264878320515218621646550430183400192973065487648001059173035372803773463661775909359260862824371950597522114310688152052793155183811049665610122260762906686198469729699213230823548342588390629177012691583662686318555231185089)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [927366428139212253857846672534699849634588762536283921389367685994437685319384120689342959904153031062022,1245242880389322186357504486359539926188499116819198475,10053910102033458893395727403383364992814758609892006113817,42188461771849475629841406348748643212188407848073631765522164019568718382,1830662099409725414288966913297795440168033876718061777979729398568450286678880844,2535592586705766489045004104270,4053725705953751631,15118222979730864058506351929383804287751351626980051467862641238050868831139316806291,10053910126150867587858478109423440476635765447972141904540,56965455423790133949085,45499641873003695788615661544583606370835898699037540114762898930618249886,9220415155956599662048734536453202318500697907224391529121,2693854249143674278552602620580,4907263237595190588675001036110683806376184680414055832363521295299239,16771597827093312231742960391860971021061862058,3783299521305176830842949808811,51227207313542384426134191696307588841473040076921585340953266,2446464529769180157029519602357,20041437380712751244714648259801783,25962752021863695313052503131992760,3070273862641348312204681228986,6057152787069393070796521259214228913175024483791616783037,6253321205266404348873393336747286643592333429115026584255,295008893182348863134642905,3723985993964926174641589596890,2505892906980899730442037932791,2416720115655295506219149472505,2371652694412004182904684839651144555267906756612796079278634528199341530250392355,3038616033928106650171149343189530134152169562774354673522421991312659010703766330,20771415987368700346638795004621748,51227207313542384425921836887073699419021024403349796297814967,41634771763529385087041122267881324125490629680263084204904431329001518030,51227354442103273728805468224668621993659847824666740764095443,2446464531096480953420741751766,302259201454988289433875415,83570145842181679585315450663196524257572748719100260104352729,3109852876785534289526578066395,137392171805815618068635831792293706556071181300701,760353910722894945827624218216425515696742255284597738,78660088811,111948772332,739398533577806791943177196694006192195439931958408175,75733012356781091992205897407573418710334577655380033824306175]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 47810375929355826176823937646774470718705032457498240809898743212646236135697249899955694918803833345030812099418652889654588992431978030695450915552317864854628527320247351671317938197750482247662349998110116350189997802730283478213299456850381432666536073069000951696862279690788926611634100691740974205685601970998532642625474833194595722778119814478254010587014959440574753509153334569879574782705133792252961418113155616981862609462551118581538725603664348741464790822183673544435706187609151448947666580418058760673589818753464542577193611375919050277584669335421894730408021404653227414786814676926707519999784118721955331429246845267601498587316554529233051826187290700127996334174052641299638960518459299407935845059958460318617414291537852432168520224329855927056469853946413241716581210906988568165036884077327014468464164767380848195978307826186613250880771327475561185980885649885263195940027043502778269193370085554019477359513456861285442442678342467461797776367487676382345435881672551887506554695030344087541658840645360365010987405963802853803570189912851237679746543257852265443543298333201984804254929011054190197526604662717429553101607397669184166556363168825606851870942611395196721373696870099953457110068214381267911337142270479639727566747726046489143102645466065495631244246639971586364061335723920711901637768392306063857095638958256670077793454691893236007652391937536919926229757584979993345782853025099367316740864313064442662740640786013303554032946699203866825723100847204198489382529900589074632757497517642115738411416223459891218859023740277199915632838229986468338551293937400933479504056253198604356180866049955035265640977007303890032870315681845652651629488214542420065633360640797702322720270364662130140403818411294401270871953788099540092553151330719366591956933272616952818688786807459101539744201305386527237614126082660108356590480032923811241061005767284580026496427874783559203073989254604714170331126245049826432396512537039610918899256782122148956618157243335921519608463251663121983913257921919467087420092030857156583095852319427022891184298620010196933414590404594363548895210160073866466711410937898650140705146278477087770220568785280226777324634491374968836061484083590360775320565763733381860063467966048667789004220026857837926604727417012088571547709781348640611153284765417148050631230883876985747864027071057476340083738149500834946618983315019479223112374346460765471943284777146330026248171060497949804451744577365993676028853924773236467858985722305324908606089752842490101099775364687782672619190992343680427291256781055478886841814252750560717105061991224832344583606883350729891458564996365876610591780677982321598144098797811449150999504716020657005655796948839687595760200943513227180013466832043222877560524132514037914504552972232755705428245289323109788996891348236015468456368107875679547712213758741938710250620)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [150545686541813016110166921038023980863888538121250,27278991034771880720391376514699987175584344218940463334019920207237002276,16815458861065705349108223685051515636670182449,739398533577806787290230174339483783578548908936049746,3329954960299301845750900453454588278512962179321304660643129743815764,2446423419649656614208513094814,49620195631672469106400871685520910279619491192884582782252354,19554471412359263558652876796736867,19554580369218378979874963997865316,696981374102832885623687071989062169441649,49620195631672469195783522235533149092204463827546941158241719,253900692985118360414827960,150545686541813016110166921038023980767130441135565,83369278586649305800872705401653878932257473344877410999940560,4550854537794043464049950558193003232158019831580370772214405062325172163734613864196627145295908657672664539,203917523711930887754354564323604844122954968892742318492249861628628884257021320535913983]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1515602545911809655641310644697064788740781801134818142185486447647002449749755594700692137217464091355016230386392104610605053789482039566619535953541921905752736731351515006182649818815397484463731443150110734828847012252106929722038327612611056365623134874576705105174857720906981949248712940626392750090155879405684507730746790790330453641771280748981822327229789344288665340222224211116461477744476471894991076054464498651910686481066276479645281639485692232516000177358956807367913771094050430065066578496611797013626481099780743412902476284552304373398026673554551457870358317039406270193333347210418682746374619441149897819013386331754883612410026914753572474905835999080972051199825949861754212320830891843046934441205881041915496668817313049036344333631006153705896311429624364967398889219084316734815948240541631716831433422616661015829323836223006166736959794645730580817239635131348952474246931465634980422404885344493061813590446180803513667771887556767489079592041497337430574182233701279872166646837523835350922875513805268882669520523106283988689104879697268738569621003630305945176654980120565428555943375046993551345441183833436856261370888428014180200982323839944957576378776552174148965088732266080065786432610281363537112701689861634759160956279263223970839310480774433308705975388039555000966849287003438142626259994951507182865521145884446141444329266404673149247907888052043769031913016762056032383745326164016060585807436599504635224473688752587073266323949407850621570888071409854934518320641340105513847663016801447303863323266703461509135791282772529801141433986123659456174096802805668194447407062484901060386748467962510600798614384144762898527057984854205863780733703496508196546638773691299913258196432533467202961169631488086069449139386931943554812844893729169528357351683082046046136815198166460477545449029082061946884307976713518091849017032761856204785493761433388762016668241104961971186721856440969980405040583436457790405125152666221533382067407367254626127855646067714969620116316315453643414275564486280848168575931416988387019238390407339590333675810016164269985190270631704337897921302858052921688406300649897132055637481133038521465109587292970216284685100078347676220479253225357470171950776059207578392213023653146597838742149191312723244623145348171317781397903486589774686289472586770393256595603309944054402308940735053738901917234647361131584886431805205166813479633585912993604701574723139327120655324555824620113067563091060321142585145941988312137565380900015555243155091901427541379288899948028097522294564418935631732267257361087339614638263732223414659797350282445195712819431733653353876375342875178629354077450862176657128279618672358714520978548845031970656892163028974770579125185455433849341)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [45278785989906397747429726728328782575399415777210797463821485835685901888,2535592580064073812629827597890,3763492480381408725488492262979,416362273197965653940225017289466592272278093967152757674800494208,419654487589710026790990266393057838549786131544449763152430544520,33207742581858219570992,90258610055884617588891836357930285976989173987163,419653282312608058716045340169470752461870035061992399279456434069,51428270746471326047363473196551479732645628886227761761302432,126832422068413958219798449321052239362986813891471709431583770640417392275316857371539455]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2396682505607910182515790605794861309603330709667852581936001215158953468870306925063757893012851201468663006092374933027047875779173471268835119273220594129514833039186926728220098720578326423636450988422949357007430934604175293724480754648443989062627295044322814727317881922335946446042717181891107911154922824944331284694654325231444332068794332910150326300033444938111953111372057021260735245076945811407916401465826566866637385593765206479931038715362493747912181392853239946166493146519807575859507746135570156453224549317316600055153135577155323990989688025097985732965529785206283038228940511772326171287954871944316844713688088058826042223690015883806788744814571183814166081879380926458934504737644661879260742849663872905410424291649654424976668518322931150636802508753991439663462527137976516384409235782160510349382361725636969615182656258141819771237308956202964194101098303658082422072388772890284350089748891855880538755791899049705392133366325180233775324428691912297612292416935382617831192455365910494714034492484408673378964148616140241995813331723649133762677874077229904207315836789094462720302289281019972211125334719415256850494412523492967155519859305376949780109792493712971851445670404504284753284130544922681294736722979198084221049380624121481361125247116385259121601341321935591252356446019156650488161304488373799423338944580223288495963928027163573851180282111083319118322159699479720808222066670216871739239685834547239895059875051344502443577213481440039342072954035187199435489662964549731053366120813239469172510011662199945309543122594391740333904347777836904075123833396494956334270422586337743927784499220799617706950916766615602937792182878964060777984434958101362692682341392363949673352839153290365028667771021639121654705041004944906199124218149742057943856274059588257332572530460607238694847704227744592748015759515840108984116812602494090798577963844271876657756468270812642272314985220174673075891075650600702219047912919542639278958041653062692047691154989607472882217228016782181212506325073924194063897104013430699754133510564865636959963597272484352842841477611645061831806533034868580048996469982133681900460064301854112124951302981656762659405092442796863455509224404487932967820430444651392542963324462262391032854313115216531401528252246513204118406951674987847211164292223462340286437608138358672468103627250307739566242547152714613865252015804438636558468765114159835012796895788984637365479384513610248435290480024134011655634458049393822119446934608731160505214003378207642642909628622084203245473548051392385602781462823244550207556131476724349066344694835148706342965434347195342838115235882139979573011224593286896843770734984470680391505044475212425224855037382595842779557534516332)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [116933868942495901367742894009619241693907814627511,374779844185467209630333242,25151356648454109460826506562877755,93181747276580398512891109725521709004207921478016,5527195555408495818761600295528833629494839667633630133817407307692466,33882971988159965521141817853767655570274528860948202345703576856955080261025997331858071540243228698936146431493494356392396,45278785989906397747295029620972205092821726557254698646546047416776178175]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 694673441545347503722131057343041940368855818600183120336939755810465406101678415813020258016592002674511092709011265996780462360439255475351636821093799475935201587710309223229679796304323387507364100263369811556470057652314232139242007551418038578912324152930454256909540390397460745929483817979145787876154175228837140933827452620660962357029329685870546635846740786377617765112702032734414262804515235834153634127387941901581626682293990676883851152155419314580816064288079058257554966849404476720014107900344595872092923521323257671122747958615395526225468857761093079219423413218270104109100130045877729592427282739347370880569619982059436243658942413747090956452512321692560777628876018976657654684829300367291654668427609924079651662865246947471601989495920750909884263194662379896517787033448692795315254301372778126151885719451199651387696739658281970390191088882058723854803223914933809107799901848476756609816772017056447443419862438794882681289473136702112110653145497550093837020278219663705358226926750158773993848653801314947026936652785781367494389005938025261171979138605916758220042741062972332393667549078402394895895699981005260971711312506120346041797037616665982346088889638079063535765036530480635438271667360070972621998256904554717764552045365242222442960828115354613457909730613316451503498601508843811334289506150762481819232357643354669286970695885633252944490415792998706948657613673375886412044644304566153463570391196446796115579708027579749320155049156955014091953795872937211953979904914140551411040167382548409431299802235227205656227272888029092045621748587804303257014760397124491902976722475596154026315573933185098383483293247457843273279110280938859315280925398983492098199470732013074085282237432893796184115946008996903798620838684782746321610343495141408525428557930512599438896306894341168432812223706715910904879253538036969446699149733630396750645028681639341730037103892243818074222845438042821072767704590040293721075803548038071605463040969646203957052014851399255656001508210598572391844642536881984506680307904448210403338887593160706069856313983050753255218861224719801361881324277725518435618197254144573506563795483593580886471948771065227964900407321187354553602726744826749044255995369168436485353077417623991358812396160834569561812965696958381234098816311435126557973938081024019534413555468924877185088447407501364433356600361211774739655715499725364650813500684920774930451419918133358236448887771115429818851164012483799077262930751962893697780968251127140473418282174519036839737060162194033480021867075634216442861044982324863807423930518732135500635475472730050262566533036489478660501651166043344508519200931480710972073493895387092951118733255970432224582851360829442606884004411684599768160049328975576244608596)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [50825472802486040848600509593636632537514289592234521436011082,757358562983239246267886873268205925994451023757752950,1099418915043443793822948604644,9006469462597277129992961671117543,305886716783746862508915435,4152248149014396425179855172222966583105710320546769137212615329495792,6204281347958695905429855580998076773409882794704916888349,2416720115655295435849331292992,295008893182348863132580673,739398533577806765355858605852229446509270082308193234,25962128096456822802563098969947092,20771693327046291413852403729578967,677997497811968561835481849443070961110946773496240371824866540516,628632361092332380572393831589387292877710657183873133675354700778,16503215756526754685400950203700722912374373358,74324023472034993938270272522026601399884785020730541715569652,23192981601582335899277226647003643556919533235613185468059643248289038119343932750847]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 25062213413190802155394995551413883396941254188780119968014716481452064865092864636466636588814355508673339159743039761930361834618509261870723832350608730957101192714180485533520915090321257026532767634501906688721822537765018935550701444595321123470190578484553622449125818069812506186109447327234699140967632160051094441873700418572116526065126148261380411986443806085897085041775052529522788971148594209544694089976704080962466638369503553041479421332613687385260443106082012581345142028501853282203563789651107862603690611879117147182934969646188573328663840017002515458827237864557610482297277560794650712022698286243983703915867912872651622278189738677566223560474140982356201847038460493504828281948163048293789564309310233169619416798350564590476593017283448382405092671810027107731769958925662215855606461730095696595430868222135687319514564143832023871608456709624997747314318015776930044329004111222575393827087038312913456556027470560170878921670443915874691436677423527886808623433284668853521737457048638515226417247476285154733307617254669248575521029326645395196870073240953773637286004669885176796521494151482137406618999897454584656045015902896214179366672828216151329349097201623268064772438793750716248470403088894101645220770070224256140747009135789876217654036274572321980367154703584789623708227275894819168941795272104488581436820835964311240513384596092092175630352853391048242966930242890034317002347064244964073766283349334876579446855916458591522412411690243521765857924929717953195068101932097752408268088541152012030018071701402522715088952001374029200510650904572819454138065810936403001081046307725864027974598963120912114349795715941403032500058967607135099144128517768513052474461206982555237479363719842492482360423996658849747847744253213875138253972601815251872039301140154021064472949119901400107128838508593641373185932403543175723413066266392529107296687014908058656784615311257400524169483317784342746871735773193932469373737076307406139976747741890650437410537564275591645961892155441979724074951598800647221975054716359411176032269363580019219669064536332026578101345441121580368905424494586009962806093822552343057263026904353319473087010821074637162196594347052148448832907082280640993898911153962352167031481454087595919413778639876454131417923965851481068759373290136043355823191453740426631422159778435602125745338243548169041194400623485152382619335984575725780268645359708796184272556473218273765283185809115261595967746628939017944058709282042237435424375479666504657124018656644124837711010245744929675236004241906879831535550568367311390984776493623591489588153944208081322352695808197448098212390871396829360386088000642346427172691831412277968451522997932592476703220797033614560947596646861769430888811573014066703765864)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [6057152787069393021795194023749152595165631749943861362037,739398533577806765355858645477191478902054655900958071,9220232572382765178649171573981737240129236613711109471681,406488643178643181799716637257483281869210386033695400719073328619,112109182950179966546305777668586338985872753813444198265643671199470415832691238297865390673959501311]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 117721352826345612801419885178148937612606483278220370058895423292942605908346787688033307824630868516401854362745589141194224407030389316871093943489130508027183904825065281219238444814087673552401979764453974456800794273510253568593365981537308526797746529697199842237435002466946084351943677676935191805604567619104147293862466130189964404360512123921699891208926188706072224105175681601571720578590318404511084499475617686332285220422207311137821806598624862367090187512711381301933858532405445665458769355568120292621449623439015395723489490711738766696052308662729614633671604984135950306646746508775443046469454131634947173260665546554844054930117645150989154634236914983924310813989481590275979548801682712389361687065588381734044129716318910184774628008557969347361672504821795557685934614285921591788705950544826930539577174761005672041086581941607981913473692586364865760829689779268285781261716012352325707887147296080539075558467938950273716412708137178167872469837908425773013381854115396641357084268033642678116366696677731350243488975790538750240815003555716167843368717329496088883354720338594581838693225520650454894949011416838670856313534597820896710381072530459465404272726530099968547361756770218400867667484088891856703481345608732286248036898650890045071919210876022261452599239249755613475999708429865680279694570390189744185820003300986587052141219401797361466386739970742859445071339446286777004797555943944723495843047405260178121633550252544402422132907685931591440257012570895150600736890200604521328562260548405399579356648390384131855060204660190156764881289512995646600884422450384966383222849055342101433296140930565183078860290341858535961608710971701623364544811178066202516499720532318012027551922736792527427476972927174462036651799415175071905978760200239192026085078766503275318820138265214110001332936992189018996667076424910217180670122811899825922791771619665980816040690632161109099579551995238168546679674620203717127697737651613625037918091460676539440468834318746041087076101145115641382528885897843401821129246202904822590503935406766366421188047868873993131244135461755708327471118115534897222070643022573096169314661675679851219029786153808733480003002871963977123677158463421737204812488985468307042846740285012856311160259881767182017464031917532558354617993914493089825057867003506177941234864889084470601677135621898411016752609679725944451358257141362781596603390521235389598355258663359920719628716114272731409054340384512083775000863544966598558000376994332663628761953690483882122798915856325979357013738572467189166738290513119913783355668053038341223857623442027459695618202099672693368383035755714946458654780580209761202393254394315355741766304)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3783433726238307566280238644759,25475964356764069755843485191028358,2535607094258377719380438400649,90258610055884614911603833722195977357088632258507,35569520432581857263565,51428001000315908193153889778381767820340751213111153754292182,82763366432131646188653863824652740882408746347577773975846872,14996783918364470647842584010484510803459704881567861236448007351431103049135205302271]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1819603203744162683673464268485321362272020891798303935417666209890435453022841758161045084187118856701141647434048078614375803373046604113092682039279442920792321622847823154145913006645737675476828120111034956711441276488437692327217461201558940137288097795019898198221738254921641745626686547278940904415226149111821751693410087440431222736849761582542765732014234296895774079613671831223915737675560280677987623721659533613969015564718420098331993938086517587530573741244909586588880576094339443534740044278431615553739912765419310895265365688705729010646478176073106159288060018196125524857884623577198270226547294805833413919057059980218813842435741275934289487728299710458557735620975247562624829727072023316588439886096389752372438277296368800965008028585162173172788479035482979850164815108521296263383098286030706003334806743127400532242015840148300346066853300529799437699908773971660506897927735752587191148410636137662023751241670658869624255082730766846003493373576897181525360386605839314557105263164999556461414270281491775132903310607520617678514067474508023740906184376962490364320953325007067674094189085776224901635795884910299981909822766193179457645286882101975509223545859417137866536854601496811182000904716601175458596481337604019478670232037815742620354324086652011861055409582103514568569625335734812689144775070902431579752152391091937687605093449567491200051759693651484270912426486687681311772313884736164828847491682881867404644065745745353001255425963159108725971022489991463882018133943506640503493751181124278085749728728337897972570856082363086977979495196912909390651107984420385755564548045207408886134947671814603935529650665192437223541756361641338059782963484303977893377464526821528545506693469250497612883445592329980145739257288267777269218203079036268935152933961370910756709418437181520942220202912743450810375555767528438817520504075536840433777772770395794462134181426461002961200786505643604610335184984594763205206968700936684166339494525178125269426665057259422284836195513354168555787747721474560963302907717523122176366699430232661106310265030055216476718896299479797651598421565174012744275237781648399246139974323571679806747117670907427977427968937939680378095774191801428019639298448186578871149200695075660227127713745951403245195640040513435095552433091638296679152554781724081676051363433310477402271336317843763147425906708127467890212587168355808780388110205690831824991608663912343825052177513909978015216517169615144568412470366971918296789554320436953586694192665063907262133037641425413865111031864833259119128186802618619202579493724162763558386478203186058488503890680795955896705426694711817734895717332062870594877602166219489294827207337555157321706580753275551957945113329995833569203166659240)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [302267467199971058545213846,120899075936034176599933380,120899075990083970003452357,3793195778471064201276532015558,11017896735337477406201639858666501142221865446,4594091676043067879,2535592586705838553247386485229,2831105750420137349337870557034150542472986569804241221710845213135213862813876724,295012731510395413407613429,2416724951358573955940830986742,295012731618618168333976055,254557546984997085940683361704951366143]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 15330519880755636594602613026760444517520051291447363759656299300852533751301590280329835157105459174099716430424998083589209715721026419232850678429997985333433404926341040935260062015437179343103657791465777214891040699173146195897637787752215385808259984437859090622002122143449531589943794264742184757462098687002869687080926076507142509850961622085237192743191532286324769902314448039789752476549666527487090493281708249451203861469375960506415588755475303074196780212147740210500152150456574384073101976816659243060908065979112508436880543337856944792566688094425804186790659113422594138499140414241691026525948632831985557062208960589408689642854199885310683407781683015208777630210735400731894034691378970751531058467540210380194847836772516171764519695847738492122091765515294172537520074016766901691400778274794512325227008359869024989756212832785618757296690792259976267058494801811624451931229424349664033679744848278035137758950237293453662692336744975378308647920544280762904742948939060858685939382193977872093281445797412809304574462603920887892058758042952723209879957296220449846884448430883870348135037517167265251522188883587646611860043089703644415595287615874214641907941837119992916386136006331001801397442432870385357575602290274605591292026298862743059704208549526135384059669045289285325287806836885132712089880167017507051020044444894415992266751076339117572876322993441483216788045733877739729280328627663431799976507706333401715665856049735970970396130263772654568312425397524613238069499401095165975367096592265343896808093974775548166421263666858890813736146426776715895049009740214919774846130618916400744913816052487096296560274316342534176317698169913260261885135040014966526522378093572632795095536374030317639459852187376679172932995271283203578040982440418413765357462577555985312224000752729179022143627094086501715540235241419358698099119364958221334504559558288052054562765667613511237563940091916839080303663519999042239341128893620420107404590910273341407944221208166469089660957188015302120352466901451251539021058198552871252172277768813053714016141304342928528872895542757916798197736904262841403566535123741477804048149394104208458702416839630116060009083980926891957335260431064643889609579231985889078546282547842188208498933727004858131972849311588916386012478557542914956419966507707893354231193340619196997127413912057482375347897099253014583444223876488256648450403020831912063533861110628786621195502454636295208192797414167449006089832256212309759158750876749294214676259933231682134770794854266954150549252677198556529512840266543527811012066386769357730571777089673045718759720589762219934033677679382326038162122019340486458439118860607922550421302964233766033843593)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [30992789678531565876379086517944833,302259497341694941020897795,2232423148458667239527538471885413352718904,295005647204097169408279097,295010370038993982719672890,229723062631014259792527933,2525689059749898885415436730943,748377999994423353413341051412940621277121327997567562,5983515176144482847263275590084512584144321266053593088589,5983515176144482847263275103217546785569428790384381575758,5983515176144482847263275590084512584144321270452713341519,308304569161698425573065298,49017446769451591750761868754865611125163251177908440862212694,309517775202462680950522455,3675253993133490776,2416720115655295506219149476443,4341982467162587745,2720497454436794979,930964861716930720564104907504117656496488217524847211,309520579431865049446629997,3723874771756449871246980301423,229719520333741153487635058,4161768112786195059,2416637899401988312135766033013,295005647204103770776126070,295005647204103766481158777,696982703330828645150346840363058431246973,49017446787413447230435923010527688168802829776480535407673982,401549718731814245378107226673595960763388948801032361626362102400,33264419554140552963861178661978753,2525689059749862854419394511490,418007174663052839171800054568071856858601637638586006040491246212,49016956322977797343059199624860082686455703929612296237531782,49016956322977797343059210258684048965782687160068778480288392,49016956322975604822928926673666479275793042308675574770352778,2535603467922793871792566583949,3981454775251780239,3909566506004529808,3909566503320175250,3909460952888263316,422944894028948224617832708242578057516376383060264206303092458137,3404862071351427740,3332804476239757981,3333035376365945503,3333035373681590945,3333000191993856675,3333000189309502117,295005647095979992025809574,295005056800169633320157863,5983515178337895214237842642517756950764900475478213575336,2535567196016494986795332616875,3405128181887943340,2972595670350185133,3044796213784887983,24795396734090349036210,4197788104585790131,4522139643713372852,3441027209422127798,4017487967631131321,51428148128862181631816626117260149120988476436500491172496058,4305718350764524221,4017487970317320896,4017487970315485891,1822462948319612202672417620679,4629977519638987466,4629977527156228813,309513052259448694551626446,309513052259448690256659151,309513052187373504032686800,51428148128868027638365949728932963860319341568579114902667985,50222797458137083680307617087802791514997511046675567832122067,393664624673492,3441027207812301527,3441027207811515098,3441027209423045339,551988661928669,3440890868369670880,3440877673156920035,3441027207812039398,4233759698275746535,302259497161586142177215208,228505427822304283287536365,228505427822291087000519410,285334240503047353600983795,13738587658864107157219449966970807342635500276,295010370147111172987044597,49017054426647156506365939520894420225045322414679651062301430,51428000991331326386964088657058663466889163292012662458598135,51428148128868027816815480752423786965087128737587876085023480,5983527151690326721968498314402470373450426783389868540665,268409573888082164520534778,268409573779986977370620667,309517775202462693835424508,2900529283440001791,3441027206738297601,3441027204590289668,3440890865148445447,3188794839132422922,155537607316069944116486389462314468111,3441027209422652178,3729294964137345812,3188794843964326679,4305718350762689304,288952310179846366577509145,287752387290181791840158490,287752387290181798282609435,229721881805248148834566940,4305931677227500317,4305861304722604830,4305958048057803552,4305687561752757027,4305958044297544485,288967806904047753592554280,4305896471648224042,4305861303111992107,20771554662042018423106774143877932,4305896475406648110,4305896471646389040,4305953672291435313,4305953663701500722,194659490793035626886120245,309517775202445088764478262,309520136601859309996360503,309520136673969689182356280,309517479982482315373724473,24795432762900789838652,170160331798357776193913308014047150911,30845982844473566053185,223676071791196132978901828,3405128180814594885,4630177648204596038,194659490792965258141942601,3405110588628550474,2900654636355502924,2900637035579523918,2900637044169458512,3441165773926581073,3333052994590622546,2900637044170572628,2900654636356617046,3441156977833558871,4017696894975230808,4017688098882208601,4017564950893380442,4630107283754337115,3441156982128526172,3405128185109562205,3441165778221548382,3188794843964261216,3188867424616596322,3188920201175384932,3188867424617251686,3441139385647514471,3188867424616661864,29517979400753062626154,3405097392878207851,2792555040958530413,32173914026069122270065,267204780931709796948558708,3909566506004595574,3765451322224034680,3729422548558627705,3621327334833537914,4197796886451733372,4089701713528898429,3693384928871465855,3693393751003251584,269622632606906276981490563,5983527151690059047660000026205748978913539006705571906436,228496573277049315358851977,228505427822304281140052878,19311171596151813776082063695725457,214004665090040764055339924,2594387858308449176,2594383459725001626,285334240503034159461450651,285334240503047360043434908,309521022117658833593451421,309521907705524752689808286,2535586532924921348221964862370,309520136673969680592421795,309520136673916904034288548,309519841453954130643534757,287759176700890805498823590,295012731618552189046375335,267204780931709793727333290,3675247370293920684,49016956322977797075384923028043784803042116733205058669167534,5983527151690326721936596842503632392500735413943140271023,285332469507516692287603632,3441165780369032113,3404994014357373874,3404848875601019829,3404862069740553143,3404994012746761146,228505427714204695943627711,3404862071351165890,3404994014357570501,3404994012746499016,223676071791196135663256523,27303361114261061026767,4630116081994843088,3675377153470022609,262366420385347144805696468,3909335605878342615,3909460952888329177,3981659314748146650,4269685155697148892,4629973125887443935,4629977527156753378,4629946733313410021,4629977523935003624,4629977523933955051,748377999637567852823803369378999936240555189416674285,4269685155698983920,265995560072432523821073393,3440890867295929331,3440890867296453622,3441027209422914551,3440868874915890170,230923574501343532229313535]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 34267430777519515198449847867525154770481048566180424501789102544398170224311801155288376646581013856648351433067303454296676462293793235820883481454027053760462472787333284517608696459127756976059581014804423787574117411869213866342147551411270235584901755776715965335241756026379777425966799729236450565850078782060576958300727031409498080169480919902414926135780197777049381104024884546045445413814414492577947149024568665014615734142739603501418283275264935334414029476283347072379905268288691487270269511204969305282975798958043165211225999048015626580253639994388328186342452546618401478512586647287215510293458397101145650472854282185245317407057644982205259759430128551906006879615951310087946596239835255729625188908801285412727854812070360123561593672944190585167690209933287659515055693669526880501052997954117866954840705113908766126458255296322585006630830312775821433756329944158580166798289610371365299537967802698159409226300354600899929757484701273146988179829860123362482603747475714070125401799161621321294610333350980325279119843115774940000530414444493665395166950378338326769621062455428487445968805456178246918583230489103013939349510254198667441010040119003139111950199118167304789294064948129825842459092294436652774657290222267511573403901661100305562331751830571268469993790599358680068493967624147785927208748292759091475873147554460337521899098506129179124181034908030012892014736788696098135523908144393323780617760170269652120604431607283897337475792130200289202246523222824388502791581347289155263394576029290366466326647418062251067285936245193228937352137615964555322674317483802790558129237419421481102409486804893841660205525410294330295159862098583874615488885785741546470695769718478901219278911114319903301399406899164804445867738656813995128319918794942478042384197475932400529600589344988744738048059097291153831242386591838238538447680644925085749487603858240544382037653368756138356473944774820166532226549692720734783875528121955115566584098704496047944809771643976599211224973409485450410665142797974378728098286987306510385570592340479255477049728631754427675194268944510745382956453191200609631851706294205086132747341713109576036798442998309015070687460645934058256089479602027531779738381960814085131113225472864254585360263580326909986307629994347512360621971697116030043564032528736582390000996046398018476887061647918478412438698526677951704929894918484354392045581228530492498606174842768358955945708739945824419697383603177305194153761938278078909521308056653514663190337370879393441504286276051987637290150106772374030700625744591156939986107607834006712134908943157334302697582249767612803991754229753126453217149115874532263059145898014622646746242288762134583810897152271209233658205411622687585087484096864703593874038934310930735129925446275694295509024614998896580983984411711544928263753167326119736743199068278733588534292259351332422942815091336500353314921123031367126651057970451235610753102372011434424769675196809725312230566654675118157458085589174272130091931468992711705150342989717401420668125656204048411794986218318651701704367408586012389158553259522297392946331706580433168949992821701036101494316845239821874954070870035161723625672939205911315333465241045850997382357169017918087741976124486653334308898330536678267571443742148837188312468161666126794608808571702786063776651318686670643266452813689836364980800863515860341289060495801639506717490953243218872377967874526417002882331197045225068910756705562729730651619706002760922686493965088474837859407249160687299494469686772832440614851089427000300082094637284757947719638320561970928943260024341554705110148677326903915687309814633479666341049262107560675603557798527505582)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3440890868370457601,3440877673156396036,4630120480041354245,3441027206737773575,551988664091657,552017923556362,551988125058060,4630252435397297165,4630252422512395278,4522135245129925647,4522100060757836816,4630252435934233617,4630252431639266322,552017921393683,552017923621908,3332804477581902869,4305817321573139478,34535385691398438568985,25237794139170550498333,34535385691401659794464,34535385691401659860003,24795432762900790101030,2720497445846860840,2720497454437581866,3008628865952597037,3333000191993922607,3333035376366011440,3044800599483171890,22286315170952791147571,3621331733416985652,499205662721078,3729418124473877560,4197601170697634875,4197796886451799100,4630186451814728765,4522135253719860286,4269898481625089087,3981632903652066369,4017696907860132930,3981641709677200451,3981632896135480389,3981632903651673159,4017421996933465162,4017666091199185996,4017666099254084686,4017666099252249680,4017666099254412370,4017564948745897043,4017666091201021013,4017666088514831447,310712679785004508343485532,4629977527155180639,4629973125888492642,3711282790689916003,2756535063924130916,2756535038958847078,2756535047549568104,3765464516363568234,3765460118317057132,3765464525222462573,3765460127175951470,3765328176921724016,4197726517707621490,4197726517707555956,3044800612368335990,4197854075820393591,309512757039468324679861368,309513052259431098070615161,3711405951026447482,3603317335175971964,2720363305428272255,2720497454437581953,4305878894226130050,4269658764196856965,3404994014357111944,3404994011135886475,4269929247278515341,516831403197582,4269929250501969040,4269929247280350354,2612402256549463188,3729299388222096533,3729299388222620822,4269863276580848792,4269863279804302490,4269863276582683804,4305808519037666461,3080829420392891550,3333031001673385119,5983515176144482847263275590114234025862430993034293200033,49016956322977795737236749323979112774656172667635451546223782,30506952683683298844723240940553384,1881896164923706841170562729132,32911261507815740490926,208701858448072649331527969200734651567,20771663609227956093685394266277040,32026574447594496017586,25476598186909184560250471853769908,3289472255572657076914921082365143715346741226817098767631420161442999,2282725274172023886972876328376736967419621752132234384843250772149615354388071610,1709704233517105578662106442995171943433404,25476598186909184488190675033965757,421298184022894535601284379446820486853201879289529638238341219522,11419255707056040893447286419326240565765129412,27303793582970590905543,3404987431515079880,2416681420879464754337462371529,25152079633250167951996918132884683,5983515176144750554207645867383149240285565856627345507534,51428000931463831694530937461294341930447024962855186396529875,220752746230995395084337990748116965164349070326903036655678946234030625834383,51428000931463834415455980573845955706760358252558346047374739,5983515176144482847263275103217546785569230594609597302168,229717601331723198111106460,30993413601521029469472809687664030,282921554708838234358564256,4521897732362552737,421298184120974250217325915917730442649538319845832889829352719780,51428000988336709175152227129885393570153232224746028036703657,766339490232427210590618439223979040448831256431445422,49016956322962449925345279800559833543341278007379305035646385,282921259560937452515378611,1897358344356518598887946118515020758052103468309176770494463494328285428718683577,5983515176142877188150506133660599181774134236139880367549,421298184121016157315542351188998655864737264549006874633917351361,25476598182064921902456563477431747,14005907968678642374657981965327813658442384836,18287651050789317766623762421277597601055032773,401546906197834109987308568834407250960537773656096656450372158921,904026463938810491707183427022628987773834298867795403,2416686261895423577639788103117,51428000931463833568016773993940806301200341582962974660675024,49016956322977797342895862092705191671705212808429070472627668,1393963410953444261827167907325766538380760,411425156286624488336263793466328646340669460916262867069718939099,34535385691398438569437,49016956322977797342895862092705191671705213312832228738123233,49016956322977797343059198295550699760716277724392088235066852,49016956322963180720863440294553597875774255548474968081614313,170160170093738539136098843215262860780,2416686261895963906239368676847,82763587144417893338083856566883558498804645039820823387096570,766340952224833404297828700523028720814334711686448639]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3497403785118293311415214902060464907104353905116340773433314541495550243347735532531315794544776117256378956218708828039338233971541253245589669134956870780996484909999642827321934676619020158970646117397337396975002156897322811395872131311367856045427344852775369538622732057149497463174692110911866060183128093444277148134039094115871333534031482922573168185540320650212878115505303021649801008020849815602895774484848112924360478881361235100208760852173061645717864424066941496192537900170177461888071509519602480868374582199891733078118453346085370764520142368107964294205400510419901725012004192091961371432632376525235716808591881124373755790529231863423057736496202551998992891758012003933115678316003244359739017902325007745056594821310897413644741588634069586578975256900522391403898529257017352871092845289223037665443020415750169277177608128212971060573945306648457616432111881084732800303049322421539484322396142938645493917940463354149302203430685033754062793634608981712475985203186558508715733981660090534963149056764133854772710386582668419988944477488682629894766421138948702124475841431949671523349123631670388523508569639363377109973217771492236214569996381779994162831447404925447797162616382568378915826268642054178411702807223997247438385846298080800577786838543543978651770382561905106705930264315892851828057931092860002364802416304094071648164877323214559726638091405963987704825965932812308487420459321744252136953227386640259941510524532413641356387389088214557789899914907735724203427352903398300224719827944085734744271459321261403589827140847561111518101908209571227212722701358754729101518958849100171495244228329757725034708216199547956712595128231644666561242957089023861509434624247805344334334615739153034316095127240091597420886671263367684233995618797151997601188448951333583899488882876726620195490656358958822568336711536560608162198761363188268062764001233102686980584861788250385141320882373981878052235220045829548289889766275394864135506274507416292755998403437315101207441103695042116923787043364788190264137627585553746275589383512631200943926062268274954324261501724467401675799453492157795539272739923896851825382646714503241864890603650629719083118534715089018640239161566604348953953393967792795248878687364833610268220471912364460496846021784307074032790208089870716756944130096951471036210966421354954427061890664902704242011287290592101430749608537141670494980877819310516033525534817508352085243013636849791822410872084869309144381329919676774653472797271178129948699550946846436480994997801655612457205773602983197077864003784778936192560291143075341746528214355847948518723994545307837496011880459698313710981609889794061423422947101436503161410403432533537006173874462903568000695397012225628840300172423510875107014301087614862470304130021186340277882951198325392723971198913138354841442263628821020410043435718197208119424863978311337674895411855352122183218093817903095899581921021683978822092390352082531529822187203846545746596826258772375900067342584418312189560329694238001793834720338763511911161249320369646012032880002450806085982298878748627172261687360122831421463139084319488947523345539774495003768162620813262380224569410513997864985102081705429654100221454387085509560589529967702798934220120460493071860519339152448583246677502)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [5983527151690326721936596842503632392500735413943140271641,2535523666421118062492677785117,19148892524370049631392208384968224,2535588959040701918089651308068,2720497454437582374,69061662046190184176186545216447507796380005352999,2535585328722621186348775065130,20771326846014315668791144641119787,2535603467923658741049421612590,17607013427296508956954656413599282,2831105750420137334521097437166828753245440632771671722151884191571281127859471924,2232423147809253759747949811689700572743222,29517817290953390507576,28383270450258370926380937452619682534324762499150231328415767170980431449,34387469458657462339164,2535588959633159713592530454109,177730839609255547163625055,51428148128860719773029783349273647959177113567151096775755367,229723061982438738307532392,1881896164923742905151954241132,227300783124642770018190959,930964861493596565605001497168629137781083881967732336,309520136673901510871500401,295005647204066382814266994,29517817290953391621748,295005647204031198442178165,1862084280032356804901777852026,401546906345013538440429389140685477164287692371082433552974792318,5983527151690326721935267533120706653074530264095023416959,2416744296533897946716294497920,30506893262560675222619929460885123,138853539115979013685747405951504612095500330387077,5575828793952338749215623386406777285230937839,115168233209,3119722547176363657377157433083,1393952112677739308835643495182450819909393,5983527151690058786321812921542083299615635355871839438613,730409567400253563006897009309321963494287010790557559,730409567400253563006897009309321963494287004079671190,49016956322975970153638765685277878951754082412334454879995804,3289472255573024878837154077951010404665546227602897986199481347917759,5983578036792922874962964753387337359094539200372035995628,2582550353259316698575346470893917279200834407771568474454004853795214747961158612917371779620135548492408084544451692528,6569346113115087419945265069587531181356259712068201979979914596152255231049316557190755598530065645917784063]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 10689147412042657579634507411212750991855143602299611067605926912799812456803448956046259532842994455094723121115560078977491443726998671052822975763362464457972220025852951596410494411104029620589780005131707831647003987673321877061655375026810345328579464682275941708617500779876876666907156530787055339994628635965161951894671869106684125756878962128181607215286241634944591927828083045482659509277506104297416509815676171696053273565541066438132455578781985033339636393653863784672487066950699969057613790768292999456626340088099794762640784760334009744214212247849533266603722282706144387089624617051400507360852351012835199406299574312827978550078860972831597105705977682065141416026919047626321879148178239045175083776754777003561124916251435972263767280980743657401987203730788877150243661958396810864578860997746525750017598103651655091850319584988204659241658121093759771501022697746429317453457204048798441808994740137219965894136341077857902040934181351283027947170604641354601399651881981435381930125954215667375074438786146556375147217601241085412237323636253730797337778740490379538407692075281384070903150254266168513699489052779087373820854090024351645600778248081952967089081372577501243102631994356960632689195663794785589630440458457339050569182836657548058962509541597077377727748388855031287413432961152602147816459396650128342615577141752291624323918661087459793869115690649660661074741524189217171623996031826945111027519486286119817251351455382215248395852165682214730188335948349225481975225066305265443725041110208317112578386021711105796433939893708463207654849334806317984449029608732380961387900094640010368615859650456296240283622124476893281000989814098555049546672734638710767406522114058330026808067114658549855638760951425966141818656066884851487592876848827992408173491025762735801267963799167374374109060905807133095785225124028697015018244749117378894833782652457535830277505011003461652183651577711370102637681188703592557731340873213213443230138134650318049919994446299128350876595691509392593944935306895754921828584426795878158402606930696667115063680594661730443418635815401939989836407828494869092366667706288643720798513119141043540618220774622091540748906842099542813916621121429010775462578574943563099747624808819038680734184114834885495403333592143211701731073442513159145847732380762773497386941341026368816581096291371587457833350591340369667971391651598406206297175773117412948483794038965378095144657148294271441034414081189622431607348330133547642064886163041257602638825146438683907356809691163689382174998470148586669035132715309161876404447473777659083705955226522995642480860466539019292581684934727877355680445244600196677614624828419347512217941349847710608591988802839829907997424041741022966143294681779814712370891881109459001309738050421608725931009258817500949999984418454395163276460239256552463150212274403674421036436385119406835692514494299313965811680920835678825232)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [89161324145538765015490357581704341246861206538388,1203320871385814162893594057709058897397915,34978954355660457265309,51428000931463831694530936131822868094976397175620030979557543,2535603467922793871796862077267,401546906197834102679443466793595931864885060877187359447943399774,3289472255571627129146806669031190839715598876427468651564796111407461,5983515176144750608652824574812542437715027933111000156570,20771544752477517619692218925730203,4587543789306826139415384502323307234912908294774156874297587154987036662910095245916761061761825875059198463]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 791203690223204183636873435523375458450308434566536705736014524845441273818626846097969721506841094382256180096009977937235654674567091015052875018013829262442667109526449120285264757722299648782409191594090730341013186132248185791497144160013046087079333330395988840103174817052483812086739871613424249139174888237108908321188873866721764426761738550229005814178381066943860258591156382772407978032871033334301000874256453868186753003882348176537450252836180889482322401935605363257915056330186065962994403387999991569397135280444159514178103253289095390874608825002812731993705559857155104712698139926392368519440035449774017065878220504173560819795911129915012350504595414218876565850445157110936357980733175307135527162310016633737189560983321467139747088604609865608205513557338699556857981360130053544721637931580441665433910265207678563333648337223495669962198944642345017217076882692473788741872503823699147998252422280565038446537561044909750540539975128590151210798331000563445895103730034363996293390448469573393274562032497353909907536755552328919012398102812238917160322958668734976085685255455443363809043194437398021434669594855270352217838424782193264435688663494798861284731183061787326321188946773136716930897375370791974623111202254761832919243298063742808157112486708939749535361135854594258766662775344536185484408354172001904717020686962160300170952070016598829655612020633541710318541831150539987622554620825603010105028870347176476866247165392082162817320080623057005773620962597100045230966206941067787994514123598433496486117030113947547098726476964547002395421290126376944653917401112997408200080421388890408189522377099206533365874109305513370166136338720822514649635354454633663760723929908210242322449625634987571858855853336853317743995731438804649408291710504971082818836835785062070078774462136407602659170306929950789296200532321476018919926920113923781355096157773241853888919759889029379716456729509996284504261842863905133952432494792673263820384360278175218607299647958103998369883296192244752304163881747370188915934776259306070486586896312294423832371845680091410634221145297214613667974281539562478083491546461649487199119890375632619264857630372800461401630899465615772989692491708025366807078608359590602945727936899534600560106251049313675002145414375894099560537868175108554673439573706663324019856041698290953612752798008034694828543174001799721358678532888040494688810239673469577492822211269871400329192276761242722702175052248103417209993878996495119251705783672875787087365598718738597535642900961352112807063351324231905782320205098012080057596248139549926067446973641499380008617179932783075618886542943308077040323614441885738786625689804374434018944948973358819081736829433243603155671915801237403112513569373556869)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [25475320552990240451914939197475453,2535596210824948373963807279743,206049730578229280672846980363557882551,2367208559893173670125339953852,2535588959632727137108580518780,3289472255571627129146806535177716993122727936219850106468749928221601,10883950701359712526304974700277446673832004523,9244779436511348947555292360749444049354013621153892322234,220753077622696033018475779506016420382652436133599027813198798729902325418963,1860304874585870059317463646214600941959754431366526265082975103676069265965763583]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9587752853289001137013338231366737175778008152627298786576554303804139600654151926964905908224670114816236543906682351669543328484193436934390797712840525590582562781874226097080254203175527041674125272802344906918820775866609187373923497599526848114134653504480940732295919709003730191636799402147438852534001644499572571872689612844011820594752506781388209044906508537231125111347788072178831560583144241055271867295758473341596579566999645553544644853916033883374081958267222557684516360823682021092303472686236846486770398302759467798847225638574737223248073750783898673876399835612520095209747243976541294076516302089426660088733017176627631884805878581501717921315979917270661953828657873755714978745583496873954640007856779086504713912274830540366021223463152453978900868447034566512377053818274530134311946566424584564488589603460965838489683665152922125859199741648141379951106965994658135146872091935977984567511645548112223939156154973693480853816856839453745333770174664672997816641504087531986720874950177271387101760778246368183591342546939960805117053242195901288760214823429870098555070990795511615633768771183713458292563817769924376742542032551267427953572391114128981036746962963212397831743284806924090091925953850701698475297268562823284090252237708841515715095048828487512844505573324411872386319231191087501498024545258686484467472761734918057237797768102458532073385792271585457374331267195942371167954609840580902688109781312114059023313992462853264312818005977731595933201726757584655107457218454008162388228385067665128385127563002487932708943391892382280295993253882526047833325023165736759999060573919034661077416491041971385573860267982520655314141660825583957602430853621972703843487564774570709916179339488153823489993936788057028763096472654099590477699255795332745449589770466767680910824785849623606525776840987475905268348188247681629813021347551462533855406619522223784599098622156912302118161099497671987259581186813118888095913469686646567238902492862121078080617047553213888766495617098412589254592240023613130198014161295284318531956117266902873132188473641440949986927203604017625094963311143909319291295230835667874785764732895706413208047059746463230278804997539089154648463470935791886884705015759348755295285336519816500354492956980429805990013460812737587700854845926329192184761312866820116799713242167434989010558852649138784602042268861379237804206741035677806183858903994601765097566966275316122846009142659141646456906420830847603057408832332509352411214476849594171435690749422208452741280481811207270516097074252765335279355911965692751723163466997144060655387025872951258255827968712149770908795889691826299588405556860934629182073647396151641401444507976503279588199883919568514845505668281392629577609013131622171337180586869563187958536999608858196715535776265724300584)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309520136601788924071300104,401546906197714376465313308337500944533358117014728657616518433801,1043083779988929108166327473099498310148057624613872722380163717379356456031157280716448779288,85080896363045942512174709269613956124,49016956322962449925318057211206158466269078087308814859553828,51428148128860719773258453766568025761655492993493605718871077,19797493848986747690316520366951463,64484372541068127683309378796790030906652774472025477481417784,1556482498277850756858306915842067113693238773379271205371134983117187456278671307531287972927,4165713308588105945930061448790053654995096617305210872924284314897482,5983515178337894952899655537854091271466996837838620642396,50423664653801962772317207829537451323848310409453405987589270,2823695056709030020637510595484877177352218476416756280519071489758139464448658591,295008893182348863132585142,4139814153767620153341456895159,413070660843945679030822599215318981302216222517951374694271601866,35274390524226546748698,28272842535039402423189202021623383271658466235045656220895259032516742431,267204780805609007382187296,6155232501684809908730127908879083413555665918884353854797,268409573888073338362645838,413070660843945679030822566539570801244964149505664785262054395307,204719042229119257209067372012783979950,112546509981583533432844131525857501716338145414575,41524357297012333224935311324833174094714741339177050358920215767825698224,64484544258393669616029959083098028509616950827482243889286598,573443287133379368040820894279624486636612213527408043827198269302116628491935174112802278439871713299967]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 276148011902575867084929402691069693931945444157544084478214393082277530496729792182615657438455693201816373841249379541838663086657923756115676373976756376901280978239641111722575531353594821492675562964815780480156655031084346947210718718316273363149668265145841135740974361884444504172095599381663683113557639633161003482190629895334044128482769256349223946928721144036009113117590776049493983800980212791303856193497913320375647429808200143802984852994983812344358631828802999534044420590108731692568511318078683966391230893285326846164690369764049935161543994633016160475041107249881171026777394887119844955407267833223534488325622949842003954445096107321878059147568896803345169620356301590697405609497919911989294166113371885625602235731921498177702616422769953694188204607864189055249805595876971356623893771287405678133659541037737814088473568657296495826305776218997242629430538250400958730557460524495624090798398602898154490441937893050451649610126395628977404483502729833372348885740366477868684167376028618138777805189919828475888005951713834456801736086983034415508215499426818387645571890372207415240601721657967095299290966550714146800969066138032408047430404708509501782887126999068385430583998998180077502287227223911698268413246770266059008936049366094515015226418978640869364461848154530094640930662467375925648277394338810071582183654876205158022881449293928692475787877369880645968693670709139819058108012991183767304068747118660543032967248202085262153574312675334238927458621518150965910719491587864676922523899219212891471357700215911755772439485374632832430086473033828687039951140135195392092262632261766874641872439017623233745447548057725178220512704349483336657298260592474346552339290445126210414169038079602624595748794936462900645243162074964135188969599411471085138103506325148545714203275760542133747015705268487783096567574634451421298103253592495422211725321204017211952997110666647058093698037518398054936814842633457033144281450753959072688517056815964368179795762967936853329088947881453830479661918242670288156260284985565837087221898191228419458565673771378221008503750222869159585170192546550950598154321271276989407736215852009916016225106106711914017276694225759954103174048851639723819925441008169129587514647431621721997388504207529742318602705868023315586706510587675879614215117452281910692521907704102141264386376801827492272552665182906374347888617221721256504559313084586463209657391459590895054057874007639619386496177966159043139119265162452602390259691311952809362792518076826510661907429454495242840120565274205350567108623181890565402095886757396598505807564208068453186861195757180037056578310401997026076702101508342298262200589533059308417275752227136248475466950178236928264247363557884876200510822660250538126420802973631253651629899568767546825584461)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [34830839625847099543055,34788185462678075091673790044519755412589294097003542267112156304633417263,5983515176142966396589775020843922356727429190939111771746,6155232501684809908730127908879083413555521799292057472733,208698694075220725545703741108014206686,102820925153,112547045232173291310914938691307573117677523095268,288965445720975649736773349,2317687330217467204192226004710,421298183630551724587409347484005464910304483020575028569225219816,3451274720301479727820057374588972768545214324904550940347646151151338,2535523668783165995058103537387,51428000991329864528177245889477899632461768669469745995501293,34536232504485276045039,158861893953037905714242434320496479985,37044989691937402343154,730383988311581134003783671530461319723799430008884980,2535530923517810612423181618934,170160980974133719670201426454016315129,170161549357012704612460995600067219198,2535588959632709263450243616629,413070660843945694743660171507110716217593241857426537497748230025,3109852876785516261938761748362,4278475537019274897607071059851,421299389471627016383291478592475308226294013023933554385964945293,3675291376528838542,294996201173923191072837521,401546906197885001666260670977790059161416755253690647828864356306,15543159544302957124279981713265519112126169926263378877932734018465605399918179962845,70000167531882966118430386690146648931816919058502193135329915978666171644291711733281778015197384703]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 26178125737923919800133500698057006143946300173508738854624487379908713514334502825138156441647845369976488252336619775374895717213555568238126585275347295673254240466198939826107921027654886226483161401167963138860788246748317379050729993113694885719034727035916810388812937583494539318554291004144795742083740263154639320771107183948872484980202914653713646583410993513655190780394546996018957484872140967410893599868661750823090167049978578572395227241824474657012445942171262794205986500281632094536773256425777867917517766983418570296171472859978135057003062748251310864172319616893912030195200891012900266262632151963757832314646846016080529987937846174763308844323423675265320138803417896970754340583798091901119455526390378674436540712725079217394859306782116142544082402768659244958393444966339240124701757558005834542209024624927638198099546135270151259910377429885715855270039245462187998444783277725157557756404438873739429560321378820443317899559387480724015087882749634819673380679364249705386767327467277564388168979641759591509104633996806519217214008513996396204993262326057908426176045679507604252021052390805593529198883741707075153371200313793995676250654724791070852079758939454535811872161841611510902176631189815383965363667846769210137559381248168654022678801847894465057131871518441818122002735809719068365119683027103746441217380890637999509673635716967364079301865166649958824470614058054085169040966426655341336235612601978545267052419299744715284909601542710036263860430838311973269723145396722368680918775164126289580643041662572697838480252228756765114479521509950897640300847003746928728066367101868701884886002086127929199356658475178735558176660611722319369912674867218116355264394339584087916688993484903528016799865947189964821768926018760506577697922097251090689111915803830149975552297551219777612743673575547674505241548841819201809030101416092230300472283017845986465111425417531347920441969130022087432819905187264930564890078367742012420743420052608869006085158726790491146145350032220836951235782494662114774330354874498618132615973471362259438378494884820325679414668303545633138235095409201995694186302743280715466004323532386972462056978658394205733404484562379343896644757590564802117416039029385849914384438009489436061864474773154865533450857094546603875286202565347410551694836967076262341012167272584634327769833285891179087743774052192815173779772929134253697436448363684110673973084266946754323159228537334779678270602728144856114233496743050401886998470891002989916720386738213450930703501388397440249488799080757513093437458343841294059331260325217592061467208853865506677304547817943400636927573607174560772012362779822415072535158110260244882388923272213336565357767782812625721299871179242221363909109719909274238904681184048707130458692930994932397741565622421030060297747754928128010264408739228845340115508)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51428000931463833478596011818671173008607497731533516923916315,5983515176142877188149176905664814265901392569662912253982,2290135967883239083426650992217083735575492096105137580441694537556049353761542236,3119763660248158960297195819337,2535523666421118062494825795919,49016956322962449925334392759390553657062307506952059478790618,518382952512502865728740610562776615228028061882688499312428503550,2794063140244012205963365798175102768499662004415703115641495463128559734878032383]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 363003644246838416580445954264478652863843774499121177555282417011461337935930576307140044843833476057709279163405797036515082541965617453740989719897830607044928327196972831029915118873363369278364190165853911032194254120821254138285607063235735278695216296597687098924963370526461488199413878273975902663970897441129648698755180417558241892326289565513427312738352774918305965195120887817103567744899875614257935938025442444245448147465749051369843755160126346752179291465978119851887608975590072622327756590779158074213852044824992953840237262543539264446749061976114100732496455320733130164015413493000581536929919642185000259451189969232980710389537666768490675179428179252080293731321403530429520798437608218355387572286312923727454100558787934806884006239038611006469667913238283390253533741425279285138711599699906130465977280850962040396041338760425313861917721118617838412820010906868129875758500406620478681550112518439358219623311586542428143355922071036545707114939790050204837143937020129441184530264420548988110661907381238442070720403095689070134645925789487756642293733810577104803347226508441371362235681198209114190764352753569305062280441019292741385327341958284749577676026442128214521455429344372531205661987318942995980689711647224729024207421336201060334319534377986124790005652287846870386358793216588650364691001473234624642398812245394622371666323364951304522486085642807263309313855943255258733229235293540022521819225004143482730331090757321708214757472960585549478085316548223962436798926999737341690653858577822306437363137072644079539082920593425385767321349625401132827189479821441175138899592753452516839143046850079219997566404233059623902017140267699439107046673486723071912232023050303081310864478864156974572840325086146952567331296609131482992417134604267135394230150285374362199727627459116457134094683320898660602741765496253407080720114789870632986168816659556428922913118456079141478834578980987150838819231409888305110341879181734246398655809044028195695802860922682280332914055166643580079643551345056130308115174099581918369899316646757223332122475512854382575239423804445752554141717781173677237398505084057001859154598790072539500818784335802662059682887385001212752411721234440639175907084768967889169823161307288639378531356774985569889984325257135348657929874451702880884328927122075905722213882163303535824178449312297787069582730602935447863654297612453837313797105680427360718004369342677154743020678358357778612473316868973245402495681991126157499210590468687885147339118978247675008635104455206365491909232867300582109917749521062621661812311188061930367287621827853625137908571232639360872153769002792741801451157416862813920246799230729521275738741225029815944439280506615427429683821730594843581428002279301265817624986455641904)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1881881655748592841849702404765,3765457927076238133,89161324145538765015440835143101427941045053608761,26947356717642769441946692797402022397198978161538428168300083271233884987,3188858610537911103,84415876716961412427884176111985218368,2786704919240606492633057625588109348864809891112498991970667512136955982171263817,284079416267008934667889528273162710380800547454070578989262408072466856334163,401546906197816154708720132574620353359110080134853727369359709012,2535588959040918117274539840342,696941492394576847197334719088890018091864,3451274724319021057759870962291533392012716963391649048872188218626968,26947356717651005024021274104338537525607429049856093300546373483769025436,3097890724022913789538639565388366617443247951076374565517864915710971292326745028,26947599375277386180961708412884829970226930746698641007987860965291906017,49016956322962449925318057211206158466263322541004036001158136,2079954476638923554808199599098,14006555869632711227569907245027196160460477435,7601944219622372802745989931370845590812259738355215062015]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 9286474187460557722571773970326556738121110945691830907564551266052197906911170224529863717287487734342883483726518381615159453223928020330906548363503405693095378579979140582009900360381214747225142817744386239430286153534200344465402231387315129701309143948243149772768437760841421521215504090701958583957625681793943295604792577560393636555869414231618433136819669217096739572136466109843694733107874443442685133529665793861763892980095919930080487784119769618709822776059348542722062090483551511043330112996380953449423741784530699768492161320043441664193959483155768265465066497970895330919053098546827035010897513445011448118838027475876119495256098395979203493660366459600909966516081728111479766730744378345585443017118037975409505508884651139992057176057010321483373530809447606829491857632661998947039785314020627446693779400052435219963061415153397780849966340864617908034305775678173563241932021862023683706800786447548104334964397389281438943227850975677755081802614278551514517987701731171133731067586350978680434463212377238450074332599958058286183782888761375552533509313290183101542438356342840983835714122806602695528702491819566083351761178137705482111367533013037150964669118435584732998805816282664339332557999824375835971850643719797874026545873044062791142927788924348231487657528232219926167318203898388960538037892111882184011977413067967726844556714489708281704998505296884171538122368638669816143180170186065261463266870126682134296262974504214403119833301741547997470394645092763361358460904972449485827679616656889333171122827508841835430267557471346644083451096235948920435289501586269312555462371600670703584695373948919822063032893071297690592458208412488349988388845020093566776254396730013639964832526403223264067372705199004564668815452061865351826869868799632598276239095153308770345496110629424606902139105360340385668912628534449814074763790008189738488108814469674998997070956133409722589367135479634015050692959526752729184856227342927787952391284892031479241695078711953536953157879280264777259903900536276114051529951862935176474280496734594050957294220039781024717665451397756320636690466336700511496152995206048127820775744916750830455662775706049496828029341902449270272153434161932352655939701023942925237276565331583310123814541724845293003618911290217237724995313753840715033674613794408849681841187873714630407970201882815051758166273753586989589573639065171580026882868452311581035646887323355442399966598758762827076632428450680281551195787626058181322035371358753066746739294074567448524905457206128502830226462306621105081946641182984870910882550387137749419959255748749320215215120721503644926419888791981027153564337274226381492864841511529080381842455428603126915210752653672360546418248204580766800120651664995804761181993903050204900263771205745053858)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [28272842538333223728448931226012824918866866183102670034574732809919714326,3138931043004267146539885868558419523968323892216165487651,125622431453288615953561247110061872173,1747775317402302949560148850773945526768696,50222797398269590861142521043537763901417000467135453778072634,295012731618618142562112571,2535603467923370332549165503548,35450820511836637091867013274791465910715971391228269453580457168671265860,25962752021863400093087530717992005,401546906197708389788071671200354257294600913580188488636535067727,5983515176142877188150506133660599181774872863864043525205,30507051718885703715301507660010585,2786710343902712725871093041013497547072817215243604559075896134058307876035679329,5983515176144750456205657470764573484494936767464549045348,2476167837597725522666743878759,1808406497123775015064161877378294663217344950105611047935721302598156474530059415,290411796147174664105116075496387516330591956372862278777831355130671050708153,285341175325743610146018492,11419266602073470573962859063873631278196511936,25151386377154547522457341328348353,3289472255571627129146075829009547252833484042554511627964416602854595,401546906197834109986996352939829257359873405437083756725487457478,2794063140243796513225589664378172731988281819297270484293320705835204933915170003,15543159544303619745878777989007373059338586495236845404013711658844228509435119457501,220752746230962478364572134058208228351438841193834372128919210486205216904427,23192418307442427962525428772328037319024494674491600279904321661578477939031085602047,3289472255571627129146075962814019773245208762283604624030058989671704,3289472255571627129146075962814015785317773071170279736920546550404402,1328607263836966132951673516227455456564533,1328607263349574256398663730489543078368567,253892933046530587659297551529978942782,5983515176142877188147182333474673346134729339109465052552,49016956322962449925334390764818363512515320518823297810355595,14929309438116340506527470846694797,4246604670737069713339085698793915455638301946866264168918418818258323,401546906197708389788250126167256610871579749170154944832190993819,3289472255572534375493408493635236002992377684918523134187451718751683,3060342537476944929570284131780,3070322220855733392577748817349,5787364724550333973612140017004199885478034094836012635609,8631870975360497286130380581360671057534839874160570062303,401546906197708389788294743994530354312371350922392096391149049313,284465176771251369599472243601946105319,25962752021863695313032711385404904,3289472255571627129146441159768384267393503828764190592744366944474613,2238261112567596923539080604653766944637832647066713261766157942430100389937206778,281703477394408096768480764,76737275104575031540769999045170410637110760704042092953785855]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 6635447658894219074609188094479809728490028225844314436564361620897438689343116303328871540230391328368386195357562421491424960523383701535533832821553519733606253798640147260896089831514129682177970132860512030650671535188259378453957556144034707482142947844026905909095338181963542499459212905742727057318576869324016207358698090061179865828714297670957786386667443371353448140781494825107157264448778832164518802314429070601125523998647173548305449265493731666274268792081245820645277720392570609709487816272755579829836613655634897418515027321731020198513379002636485377172075304677763443350781295752270250613007253253212164273463911873835251146345409325257059212120102967306125107131878603162301740748935915693244145965407470240858299248092924945780201513054680847728742533892521025218213312198180893973115880360013661212359160167797958001048094255746715269398576244640555984019020360778667610225589714312302236810606784132278327880966505373712042733433049666625729934926271697870285646129525741356633993418703746339392027752425392095298244477270694701814145029871632720198946110946218551967265077246940058006453186194106837184885568869013900638975875826259405990708779871036823623035536903715519230198378377190214976191764922736322054924622372662575912458016822379460249981760673953841580248526704065099412740915054775081538309169601111739117683178956351380329832712101936918032551262676675737936466232496988318567249096859014270196737945856478441008214293588081855042983295310300230993832308314616231061500053780963597712392648365840514558884992855609766580099085049202125993845479169040180150119598332901905624718181395730790999859736110309650754585867095452958499702246903055305783865821687500317007977945539270766807619316364302991359370483832664946561966644080655753383409501589555830938326615449379942881739661825918711887296082405473157769155727021897980407210998779702202681333788112293208698046224813399871192831778962000555974228497074634367499308706353401670340664235140171381173465751125460900693865589749940845830196334706810880547933872298880106469047963843405303929157946616325888353166171179704479110085281521062222976999404219836163187692166512266461830919627772325764099525161664915280596848662044597368007090765439814729130637034757607376815554318564479424374976355518256579252045575335512779097801243350307180126442527319245119641305338402974392312631016983790999701664999968689515412177035586515000713504719898159452770852927363959402852679091611036265275226008363318183218146675183528343626719047159458957201385593740645085535856428805188473874879882818536708823203521771276224569412550509976111308984343930551358323624450645578118867393882322497163088436623448162542130152040239653670744271259549383534753909613223981121508203593785817050211226314322780041424626957646737554311274881654107359218865983512693076690673516839144015794142670377888896456973812964753667935444322699325884232581306009278)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [76737275104575031540769999045170440347671703553168690532767232,26947356717642769441967645980822603918484906087168568053171715504050460195,23193396611294506605670574651829274068538374529879090832148416703726852723530668103214,1676988607523698393455331857067281700607539,401546906345013537709633860090491127932031975499528820772752512564,25962752021863695240970715811206709,730409567400253563006491321492286897693027892366071353,51428148128860719773029783349679385286561081813948776468895291,51428148128860719773029783349679385286561081813931179987883583,115098963622114290957009255160314224250896265270873,401546906197708389788205524674200850155633974549641496571969197739,696982703330798934585419080196375429764808,696982703006072368314323423970137694262985,49016956322975603484780751640130333411936470383729660140639981,64481527956934623697836649403619835537410537358376383091267340,1808406497123775015064362793673684344710231162834339463924750611763067978662205219,34075715863324363482611611899811653,51628868186996207084632795491806544203366095451442106560599906,401546906197816154709433756420973333299639223120082878091521611624,3289472255571627129146441382841178443490204690183271054509458366322603,49016956322975603484780751640130333411936471068289997640488892,23254104951750098940011352242327925068890018710754617542923087992385660737823974545351,20771544757311302274575918110889931,102809329035658664311465916125936208040649917462965091360030462836887937041686223473068460970790016986,15543159562398342409816555213347743582594131718237904324660802299385693751871043196894,5709682305685905000869517190648236322510100448,87335204877747462086345643261692429570159877838818,262355646477944606484846563,309520136673916886854195172,691137628198010829757766697392795566472259298414582815340347873279]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3877144885295649645384746523792754395914725787214456482780151459458894986074750066546357399577101063448752448643034690789345410957063774115104525465960106989147010548206998060074214233036682212770045965816408533959876948216813532877320212408240047645316941944770828836709132983404580169178575151885566837933105849413708498298819501026486903905228373355853106120706739007072270525247169379071293910207781669141083045724403027035096623404510147791494143002054633055843781487198443179644309458805701400062639313077769194509692530459819078359338674359793171625606254786517399040859345108193382140931335399175807552812727043212445193167887208558817600315739974081006910040279769401294394629796042904323168885824142059636721319460882761055074470824581364518356077506596511275606537903405428770619010857077536381350739849161550083750770836333567074098371429447226108833807041087859700535563527985123224854685462397499551067374821503678732666466581718156939963871756811020538651793689108842107752547180897018892490667992930162823186955162406873397272019356007578490586923118414616922734427996739193573538973990093597851818559981989053021627294755106653454971159812739218620924937458804027167193453414546423172925557038191796178014119047243690511299186085194705616120279516218393927893675899435299566726646218181023261198953402871329952014422594248883088463755578962448652711797976969948579479470275299625398650418198688184056123339096295324264337672926620155074953881160167717284024121405757606535961542625781432570025190896954050174701936987797071474834108081774358701249722776023943048284536776480769042288938940712852504108653192526399760020032328295151968859392111895119753014584067194182635720259215129300637568913915706619057301938714400295234513591737689034516956093527256971357417158136062748707181734287645781530016823098697323298689196198401258080904440589597154862214896194353605061874450126734495261993936439383861076076280596083610086027258251745744993414166954907902580691628782501278690090139759701557125140069805859411506729746450430810207248629683899575967954446061226653812841964606467672805595272162911429882792529986310464361781714089604093947730941786389259757834083189731551594703851588228357568408315744579955357023795734656717487456712384323983634707259145882404461250101032106977726291970005380728450933213224582253240610693595667224049616601006523452988496797381652028047601521875499117720695937408379329652306197716172388766339879970373635874375551953244343647207764613716419854994392979595734363094422207168568707139648237040718860309913616444738226210635865504033290873090471983985846856837852926275074239260492738824323983985918903445490008887169779538358503283320557311002766413179004241457551182388587785321507454399301924075128863925735525572042036459716658283414907372642929498066226016901062219664125556179548)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [379969740166661409003034259212582934619053366035454012871087587898361323116548,5709682303023148663088691133232748903168727046,295005647204031198442182827,89162127059518079595422930888229362955247265208500,1897358344798230365082943224218258720377269962254972349563977613748514619726420157,4139933847164813947007695345854,1043087262830061757059117675931879006346587963517137602955836134312998864608632755692088776949,3451274723917678913470380909196026396639329549765326642884733395982614,1043083780960345099052540382408115301753246905341104140505745368197804113055398665871535561018,1043086765506825347272475520549630859525747863060986805608118693849021971449135743158713243973,26947356717642769441946692797402022397198653524142525970176793729192352082,20771247559810670703081429056575871,1897358344798230365082943224218258720377269962254972349563977613748571795941677445,15543159560587103150759470892795975437330595530792733163079829511535997857383897291145,573441373021964206860944877910865551827570260615658781384227428476421589181718361340554872115657966541268,51428000931463831694530937461294341930447024962925547624520152,26043228021892487259820856322218459,5983515176144482847263275346695597340324276169886726543846,2347403937116210759795708221927,50222797398269590325924636278397071177175794289240241536424424,15178909127010632626854049839525547981677281943752351748008511961103556533255926634994,1904774467147025133171083646847466115845026780716617096887129939841213091824982527]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2298323183055560590512645926417714061643898721628695762748704588418568915060716347544649371733053740990318558025785453458581159286576704110483215207460248726716968912173630079327359746890795998000373803432564020848880267450002112869423997810760094400652238205478332932092751391651430352616039186971272449672428561994493452797469599457081604326929151152830377891572350276974707391639880682595242009396596033776159658182352392140048996926155450326081651848144931719024790124381107650029221440634050982942760604938194572606942977537293841978617409482523388197012967137353819889439889753620833744567156915053143713893429991269703296379250549752491074324728019262758990621848320792607582534311599997659498140795204919766919671858688975111439818477040175784410354480750010305848199843606829855516692501044809601092473442994889213104553286177727553163512546410868368577347324357433023042204060662787910023073960655756051303213996261412137259878367179705894011390735354849193669958476405726736635210007645487055440125110533047616029623575638757587642831748385273476534074209617648862109584166596323047784427181735266174225085050994329143580720405358937470350002223358550568806586822892205127483465620854371598304115588175506600709178890648540544334601761970514522312035262661507488520831706362979530930458334321601328076510704026772054466709656062359304332146139701406903025705756510430765678318006102911149753214402117087727515732163302897775727421217354196688950839354279971736188194407314724744584388665880736434504656296862533742550721088430500376006868227493607422195882767550917680285643701656280850315639221743537940025378029444039310681816684977500507807479966624103083345517715545529152810419244140187726109561138747871790859949047821029648216873284527513586363727589543048933292776175418541739869332915985914490265640785995904357462820345466818320635409028698782003839625968486920067469005365089536591602420317365390312638445048467109558124449322146877586315978425809213695902165640651767168016866455720226159007393747305323760897992731635647088183989277455440537514726402121526743709244221017742747323456410181223570099139663127279897138236916891626658351883405808143086853884291765437510839667617290882411929146842159032354138872674314387206022898348391063634276735308289102956633664974196365540377996751161878748517407116279284895909382068762620776804525421042634061124901489222867622315200480892053838261116719017593890892251996956630066195963690512468262471700704237898490143500791330973080490430279637623493596648945149083574530895572952325985516488124380913634330650144600697478595473084207652495354239924440632978074904698586513957326054139073458996371755385006311904007657968738771118781010167755696641225182321598567274201687388675668070183823746222192381283030296915759762681207813170695210243356994687370110546544478003535476742361963971584046130689219688)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2535586537500866821995699329614,51428148128860719773029783349679385286561081813957572561918582,8337697723321364617859797833532951315279452077259712256635,730409567400449566316317791344677409707553239635778243,6155232501684809908730128152357133968310549329384351652672,35450658709371907288436909955276708982026477693134881597856068738694961994,84415876716961412427884176114132704098,49016956322962449925318057211206158466269077871114036607638481,401546906197708389788339345484927415558654421768749669146243816419,170161468286681764747361955881830865894,15543159544302957151203719245440291284960869369016836683191126098163423436603426528236,4477397620188688609570208890442224825331812134282871227498763724473650184995321315236051162708055580096781311]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 223550598286267491392994514212214831206912980164051234240525665666660023040965749869672482146800921149830534403706207248716783293884592640425639457732233632619131814423838240023021797396431785506667925246650903588990869007206967616796198056644486942043300232661519580715015138279243353090345598296145648034299449822769277930143533715923645911279570119685724484729188071083143231678759272355957809482151252165428171500024323497708651587574370887992448823145086072257143596143718034474957958595205532428946593904464942626208223840238541837194929767968149049599054952917331800313995313166311222691089922441166334989678925451391306982935099153462751861189639595304751396503549743277933436775535056847800659282361476166609870304175894296826305609111270857849553430860766932404098159256756126316260392638620790099784861817958172285099055007760075867608781429276983806862347484398443232977090074005597405925647157523221654121739727908485402333922015956597137571837435237283189914799700692774120923661005140218225446188023001504986607034569420229535970120835334352622566042663739763926427039296448717080500459555859370079330325819891421932343443484774464169428450568769419280248195495108338430618495854443372600595245736964497794058606524988192667388589809578949150593676965337073275602346113263153108476724054584734347218132326232709639605015789585413778359371556793841352423522761534899539945335221659059704007593000479034798934010840017788666789257819858196764332093048456836023494323538161086994704867754456710238078670070478953893075741162328820172465244127591027004377120614274452377133407928026605328417896073521663384776900448154877286497113467081250810393341324485483392673822834809797339239292836012350651482575907332016172038606893184746322492850421314343800808945185234111803966134485420345852708594983256838784661018337210820208681972220296673012892524397879684655383309382843927556654067924016123351741582773901756607304282940390945346994980376195991483195529935855481714255611284302090186181144206355251523100850893126700133627455309492128308296227034928538039530042549627386681214130833738256643389655533942443405401124340707528039125545509047746403839145899011716225985550146963596689860072942472259380406256957039888982047276962345612028309543746522913733509470934228449601962709985236545479155982749375760859041234557572574166887310617031867173448014550815508592175665476468607920173632253661997289162776860388366717957980376682663967396378145358805943103435003544820087629347428134485201253682417962654912249190535537787653724421139312015429808176022272345122061433480561297548039471542040738456295918734447755726585889747972834014867234696688050220441805068131412975976723211500091140010412741759163606970910209657993384465560003396525882286800348467440906529338162174562697)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [26947356717642769441946692797402022397198653613309272075215978612258692187,730409567400253563006491321492286897693014695005314266,25475964284228668315065507451952361,49016956322962449925301717675824514148013764518995288707226862,253896560878414829542399229,5983515176142877188150506377138649736529161794817060953494,730409567400253563006491321492286897693113651051814317,5983515176142877188151170991136542194465613698347201125839,401546906197708389788205524678188777621081588440902666180973485543,994181985666628064481597759958713104765307129720283191231670663586788302197405852483854458367]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1359532963848244942689810707709473730813566774139736611757560000431185573453679201883759234353231964598856590997474325681818652013121668522447247070196287478932377951583983549823894196452417981053498572330900239582438829712901353662112827070654920065053082508730758427604682329884203109679475180674751141780529318291173596805134985236666575044151653242329856809715496939663884783864990885036674709872527970324783234860754662412027249959271262858358342674951909023773294141578044300502769122651434019139702925494541736117393541997611661710588100772482823824716458838324377250897323994847179330075704513013522597191898478853528309862668526435107105745490384366755714883052151015364784182567560604488028764875387494954346659749234155215676465214516787005668750450856369739829734121504850316159755350756851693212624231247969786245960762974259694423825466459478165210485010193633274616384940062929922712041856363795846647982424972330807585400683658594418080941368755880197030446621598656859319629864694242726413083034037306845821679838798450674637347150401773806384754615072066237392862162718143549374091868177772277264405679617104643304188182061233411445466123637062229245975709495234965921937507556711759653112954294193729908731976020912266397617345557395466771305151598939641055072448279132326411995439617357793434945334226423117488561713994731102296217291731431179860963449543545250832227318170887123231026531688560744205328416843473128190316721356578725338845074065831950201549493244703411415870839166942855207251925382914459665359014990367204808724748441593662843258246354375801659907439185497465295914321148180289480550897065583592125814407937331113413155796874608562755153571572045178444750361465098415229972831942383248727664832217950327121861472855426943292978333127109155557434037600395362836030573680400098124542467277916210244477770495434311226893786397386896773482004206222739229639054280017033017685938194699027933089478175747176195212143237110936916597874279049513567511500863877158789641381341894895808839916034202494590241365389244964746336458385424271071377286206055088100379054785338116327831478253654902672600571503289793374570288945180202298884083851179548597334778557699392612582245115177640138238281477600791102175895475097558342859564601088239430834775524522621466814299411996129733102274237078052172377769951783570894176990859460578337922639331437918709686941135254675961815178098873306167642173868902534242681824733269142327957873715497442913431859449759205937969753699746049542087381468424875819006487606113934647412050673377349669951131223157146047451761851595054774316598936156020963886424781926244525038511070127351099459862189738320176758324810655348685008821358484707694224790362938402666734321395197566606285736462628712313092420810940680787713565568962602766535560452)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [302259201455001486794645093,280460913532275874592180987780785504618316059871040190889779539808822020202088,139949308749822101061003533833106374730795984707189,2831105750420137334521097437166828753245440632771671722155511412346457935225740921,302259201454988291581369978,3109852876785516261933929291442,3112712111445290262552856676007368082766882323452412470664807737407535125799821054,85080896363033853696772495933120110386,309516889542451198296055603,220753298478579118666191573754511983008346003121884200959202322325775015927613,230923427035475130828382111,2416724951358573955940830994350,3109849250450833332205639360439,10883950701359712526298930071179373527958478808,3070360906481564695563203174362,10883950701359712526295301965500893336139915227,10883950701359712526304974700277446673832009692,344689338246779273872360926116654716631691225820400884521540325468439223132155,5527417701135645955804694159331122730516903980972809276503734628278271]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 396737298449780805151651168184221069955553027306216504703186598414613499274361321259829947593682238047815058545199061665855519131394207054340416433232953815367851218907048457467057700455058584233580557594227594287530623135739114826860520964669206656488797025833157118493577471321496830555289060691883206552596344029887985411454845982853913901373059393827966207457581101960511689862308908646248757885959484819581294003372771340682614615349113015445182555791948135887450778063700692863935492934223393844548544737487916019294582101109270796261776798663775422348119503651610654394227484392669511988404303076208397270684866191378912442923084516397535978222020875499999456813030345774778413108554840514809027515872737907884758971851189946033655486613360377995442763703827952424182619428574366367786294878640394589205678683817755758447261805563488627331651944930129265307278504882090640581610086445393399109863723717909594380502679614058174826270327056157958271004327898176035794705552259728194563197908503898288669169617984088194831185536483958467906502437190373855114094485807293483961002639457398947115816897770180475621064246654691193272294568953579113957017458067495442884981961542853768629292295679781057813777939605430054876948922407155435141847699506888646803605030736024214565429662530466840928674094428970132983638974613142440980553836473875349118711299146877177353718065288883777745713888103884661408190338503917963492336426888558623133728614035660341574054943615571957452326912351461226904509262909311376959069874622633320726299277893631838763458044053266699504639585298740876608969191659853475789021130706153705373692059359218306960689730318428064691069904386961045100104676244394290369853765042693041619078932921754644912249691524150714114668078665978911017712348007634813816143499314119762730322504699306516286310519329344186448023409061633570384736876412536607302257635433148075738483753668306141865786936380702445965394104843552268876768680734889634512653327964342533072016706929707215796358930947757369627970910771615460795868941969806862557745313689021133017996938656882680379581453149491768740926883359638532310399864258618406850476059617154294861192359772447819695304030886904820372341726946652341740160884208725494127263151697490646661774473842712366852677387016234005182992764761116599306884409452568715157454147957750779823878566606072085616459401339166439860640703130697029988249208897608664193767550353179117252010954834298866012107530720907443191553317994054014202124930475052116060079494689012647366557086971467168017997212118732751633333052059984027712024829925612011580324618702006081693514745317381555365425816226526847716981922152947833904226383309216410162043935238328449231551069241345734902109167553966714495567097568356849705646865780934882224695224726675845921012930085563860250919867499009289624743434817038527128804890663651901)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [626986253295702464510968592945115360761934880126462408869253406744,295005647204031198442184734,302253149427737035877081119,5068871520330517989787187175688835958677677676939628640279565018521639,3289472255571627129146075784359051541663952912392157738500514793840709,49016956322975603484780753633972327089310280424011585593204921,401546906345013537709633860090491127932031975499690950359069417709,769330087110343657120670130658261583710692562430779631,3109852876785516261934466261232,769330087110343657120670071226258922751913743157747953,5983515176142877188150506133660599181774314415313642250522,286549955481165002611777889,769330087110343681711469380388026124773662950482174379,769330087110343657120670071226258922751913740741829072,2416681420731043986461926253010,2416681425306701300229326922195,51628868186996205478973679399117871550844830398142892617949693,16772076944665936913099515937954661782795608575]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 88600616049049360557007947670367156330032164114541801995513232234227106786433387268080839841284215192747373516168237248098168686373649830893384633954557933986014072620201190439918392843827799202440645071516893678879758442433117925853013482579785564929415233860667546113571282261684766875361005505215685428318727761491704342734298160112749399192364106259707941947912456380221122822424520350520462173244960497007206434354003783899287352239760360144980056616960020510001085327080618950953141276129708415091650079475378622456882442678309915429524276021207596225163013599367681753106143164373550504847475213707672680100896932682565905436470469412343614734334657221059281800431638425315620261933684285504007843072288350686456877443973225761901749673411001017007262431374337412895895180345019784749182157699623090911267216261985787254663788264308962493197329440489943236762573061377844899424514528032154883886228979251715374391239596966732409887386418695529286438942653943135068171944933896126700877070957409178374744383392382293210292948827010029582887159791684274791851866114060568705029789576123895841757466361901473476812660153024783077943785098490228147556031621379593423123420932250892997269713606413526781998537603309847083590085813331984111574068547925148475355676784613863820925951110153661875189642403920973303227955867469446597884271718045458098285643901221801202877862736992439439463730789743143716114639947468400048239576702849088015685169057023360625632737216717139022581461242833265357391104728100128978861050711491341321473277467193958523190523101087788418351402662212612348162856396691257404435831468711866350959283158528564690559615717576623977441028473175090935354335920523585261616299160597651574007134319923464963399034844344854647747743771370134830202388333396688668619424943074379232439419175724811962052738936159787266646414448413119272031474612673190070652519138479790202685119489364979152547674659415473283778701969536159635803126884430230094142499343247985279361428505251298583540069755756486383753399773733542698296802461892260263673489297208370711559021245069280718413182203270141966831405671296372048008464539409325057050644973196924619580242478298936780019721959033953357380240620065470671375772427908054433461777675021179335561093927213856707966512869559929006329699832554031301041685484312687277579184391489280255216435479366477513788286535579947374103962927970401250138466654127961923825167007161646581028204487165751109171545843587944851485806248404261866292702342576751202454728600930849422442914706888354294254899432263381920124877523432488353653800187264846337482228022740725712833855489716363226247804025244918824507266331317673819666219565363099862480735378995467414274948634836158384095465827640950311307088673014685641086101843206386707344161672529788)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [26947356717651206773997238479602549555121338954560761028296302087094854207,93912364149211872207113045803986684906239469478496,76536407873010554749874095818495527436759628237122568343970414,10883950701359712526295302703424719281728709481,89161324145538765015470548123224135933204471145322,579266621133387489288474453977863202248260372242790439121792721771,75532071595348685827660365522854964157901176104746474250625900,628631757853023670553123562128338055520701997098601929499971871597,506864420611254423433655809947998479498640373718259006790907650926,89161324145538765015411113701383318288840002560879,89161324145538765015430931622787144914248687084400,89161324145538765015430931622787144898853108376433,89161324145538765015430931622787144898844518441842,75532071595348685827660365522854964157901176176830456567620467,89161324145538765015411113701383318280041762055028,89161324145538765015411113701383318280043372667765,579266621133387489288474453977863202248260372242790439134677623670,64283505285535753898866630875979978770602311302889781616108410,64283505285535753898866630875979978770602311302872189430063996,579266621133387489288474453977863202248260371947570458756215923581,730410663883631082353100764170700479617147450287907710,64283505285535753898866630875979978770602311302889785911075712,89161324145538765015411119746455300355927823016833,89161324145538765015411119746455300355936412951426,89161324145538765015411113701383444396213753799555,516737447955181659686585630491183523253014494893865524460717532036,9318303298032004512381756254136100130232426037431342392199,7699988006877625877955341712246595070643282896445481345929,559520566445533016782614823789833695658087926141512611807408087946,628631757853023670553123562128338055461277247107225200521510839179,61873098219147268485553687737468234866821958183174402596594572,76737275128542928534316841080038232186825043408785081270985614,526610475299108895939515440136027986088774134193273119586254381970,506864420611254423433655809945339780028970422145019978665742492564,1137488195560547425827851105241222570078889594550412183,63078301752341511192210159972068301178346495958723813266023320,5082351493664093309684520415596180802293343434959288238507732170105755,5983515176144705854715260409448962142752047165614393844636,5983515176144705854715260409448962142752155265199590269853,89161324178247078389077679409480599939741721224094,516737447955181659686585625040683883058874091779092773769472566175,516737447955181664436510689419961837036658663025778087609039250337,618758730509117409040986611866314171174041237609084980849850377122,9318303298032004512381756254136100130232426037427315860388,4233113173648848156152509484983775422488694779647689668440650030965669,5983515176144705854715260409448962142752155265201737753510,75532071595348685827660365522854924540191813294115088315114407,526610475299108895939515440136027986088774133307811394052028294058,41525220035056959478126362577281855746859118469606844390858416457190925228,341072160674291566555858113327413663572785649320286041462519137040251231331245,1897358342810500457260593016236251593979120000310431755656785366063674223187911598,518384359220833705241587609713395433328437580065355250797785310128,526610475299108895939515440136027986088774134193110990000474743730,401546906197708389788071671200354257284692557119797041557775770548,345593963674333170717907401997538302120425104007317130613770672067381545591733,51428000943439378876346889482668195509109017860920179436741559,89161324145538765015411113701383318288829802013655,5983515176142877188151170747658491639711342781792693183475,57421866695381377060886680410113963226780958278531781691615493396510919925179651371757351683194440188868321797119]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 226095953446624954401339227288687552022621706069540617636034570775321705441302818009425479644484456696157556803572470671849753874298150401874755124692772289307195403583560195575894605736941174755324179122330385527108205904835708145979094574238057707145771288741763045591029766748219818914823850122705425449538592738993214231342252630262950987111814772584477606335043817906076540763488418566583631779897973416729346535658165123663803605744876608404836415496782013791315681121383808261515668552765171807582628579713683893966843671805751809047270976171159144538697624928428417281472241172055825228311374315930274806214329615890995884563648740440245379414549967074025568780792382946474622492669299381702451006906648775949939798263127476175977310460455288533957164226306438927855885661607297338189494246829384600988660082532437122416733577613755047264208769547094740318014925544510923946174521623939176702538460501364567036830805745561518752305330865310496924768800147332189508315296886482089219205583706271718015558200703206800992659779134958820226029827660460668960612633518770299601040280043785493101288257138362062291755157338373103484449644605206495871143851172996969765380485272999962797603292237304736198635082589915411630508404143164766652049556978892897679282317407303739934563070309948459617027169171804418352158470208966932622886827477049767207649497354426465456243568449039970007674202603198588594626489308143501363159847540839009866051409735900637294248964108467951198690743323570800948597438932553245201721081974924876090112640203288227785757435413097194011526115904557867658513312983261073228662183538173269104651522256574703253932443639876728589504733277774973587431379032783555451657147370321348208147735932553742231651430008149727916234364752000029096670699631920141053822559113957961391182373778502022587343210225457168813034192580562478330590322973431782160890133082630549243171481471429538235515670333735394495930022093020623365479991649880513848828733631526563892292308263226236972804853054183172907890892302070646444347586088741081079630005934757891287881845070915831003414094164909074070010327520385735307273592803158232195619198405122492132693280061900445830522210846385862434633183538276301585695872616264486618581802354230712172169437696532681912276681235062738407804086859923780752470684637236830842989257524740936356514963382317281346127151045529177081480741941487738492044568446873606945798993661738181439419235621621979260535778263618829356289345342562185637452951619609917235619976322525600602081902998159113677440085985287754618191133524345367384290124234603580377235008089152920651922139205713597011307488050545125839429264001794519242251789204055058723867037038405235933564886325438002995193486482364665558648613002106868275734380535713862693637861962436751232748905408569537033539616893920658158772659549762981218781731581505472515277460230847409940834109394604847086678492678189380341466926691649195515562566597631954324498276070264078655858888325210000876583462126529)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [459633710785563,5983515176144750652210296849996352457163657946809406252060,5983515176144750652220930673962631784146888403291649008669,5983515176144750554208975176766074979711771006460161352734,28042365964653166322719,295005646843743228252546080,9220223583416587625446821963239126530785205522945658512418,9220223583416587625446821963239126530785133438954751583267,76737275128542928534316841080038232186824895672689710869701668,61873098219147268485553687737468234866817678484499505624310821,302259497341730125392995366,302259497017435767850230823,9220223583416587625446821963239126530785205522937068577832,61873098219147268485553687737468234866817678484499503744967722,63078301752341511192210159306724106818710216281620935300965420,63078301752341511192210159306724106818710216281638527487009838,63078301752341511192210159306724106818709773397633579686388784,63078301752341511192210159306724106818710216281638530976769073,7699988006877625877955341712246595070643336948436565615670,2416686261895405459885574743095,5983515176145598113193618928752426049862451508975317738552,6155232501684809908730128395746049212130594423350584337468,6277832144954081017398796076788435532213411863931458085950,2416681420879464708140525052991,730409567400253563006247843441732142845650584749401152,34681896691124915364929,559520566445533016782614823787174996188461496340519578103635174466,516737447955181659686585625040683883058874091779236899956422796357,68300850396183229587721536106832885276911213438680066310464582,2416672960317206907157919458375,5983572049020357809440174968190289442736423696657307067464,63078301752341513110079708179328311004666060962613144606139466,222464046450125795955008587,222460947144871453495026764,63078301752341511192210159306724106818710216281645125093745741,379620269830417386161759310,516737447955181659686585657713772876928091571521004168245823857744,63078301752341511192210159306724106818710216281645124556776529,9220223588897575914921659105442371615430355301665105437781,401546906197708389788339329145392033894513415841744580585915868247,3109936301521596900923434525784,516737447955181659686585657713772876928091571520950120648490804313,508509925364759026602790704198004515338244904500601943822850516058,401546906197708389788071703869456054211734886777879741629857490012,3070237592653150582284733637727,2535552680640950998165506450528,3289472255571627129146075784391720643541771952170061497975455819424871,89161324178247078389077679409480599939741721224296,4152233333647396236768508395072223477997325698212003575144575604089962,1393952112677739366869100441164483960562795,51428000943439378876423140646727734826545308696220175113839726,63078301752341511192210159306724106818710216281638528023979119,83767629072176010989812921245616575326183579826591985241515121,892812569175155,58145434444992562619508,59326026065709973922933,59326638665224956568694,108191343735,3991254102435333423181805806713,3832797777406804747994717906043,864225266852989,475121130313705348586366079,58293620997097221678208,109265085569,4090301396164705704361229640835,748377999994423353410907152325548707013588793934406788,303471374027863018579813511,274457154357111918386865288,49016956322962449925334390764818363512513844238863246738515086,618761141553704935681962943579024840737388577748179326326757319824,346498589614152392758997822106594433129518769565224419083760459702927205786774,34346541096353762692822050524640061837852261812528311914034602727093232793,231611126074002730112663967800080410202302797331921059811602760448553125864602,10883950701359712526295301965500893345803593174,3289472255571627129143883398098583996102819405454870896254910582416855,75732938850881059612103114772325005560248518801575465347638744,42076335202290848475331417446849696876957894369523271753182966074768811493,2416739460830547430605557753318,51428000931463831694530937461050863879892269989346298324510183,20284727257123847419544352668968424,1808406497123775015064161779271638360707136796411139083358638003236559621658174974,2535569612687488692886822348287]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 18262254432008372335015697613841469606354648150746156517644912631890325502818878873593548649258569330890483283496772770166725752642399136822392969230351785025227699829812115688685533709681126409442357916533043053836325459900302393617803761362981530599677070118150656577161962928242713637578028558552787249935359419907344079642291990503339021466785573741436689291375104391134227302580444735637123076664315950557957704317781707297857705724370703146920428576574871159604774299511516190452848652322877597336839618870785600162038442658500087669435128685506588822229132933037904571094944486678171242327974599296248475179594785322924317795316443303712240107583599574528735172063270406018511405516561772416540061934195951521889471481943241067657184647823964010109835886920225200232889131678348130458097432337443668336503017988049534614710392561724523918809969767617396712788619367460072976259407799202915755350523721561267445610913300276469112968352432968045910336911949256539866637939262087298006449688673607519775220994202368068176110035725894803586919957416513829112022617547535072081393261649356958111354758506135236966106051335398474727616786951216477155795081215629593918240443306835953301015840770234130503261212786122049100815686084458182603533100670089533224817097338848753521507558027406545270596785318878830294160799719486136114543333719546837835142206148102422883989160438171186527594547441189468081946560186380404431405739759800948579452167725092609381129150042535208280112496590584429431072540866480851271637448716330982237923907690747559545573222464673421292052504578414738834862169267817082818934264596014472465513187168348578776926697100727615813794437748485580331647383437380770681407176876147808562430263856772343940585970239709012429030061895681067276122097269717941364607216061090340511238820342021714696665225060874768134857329927690984696220208794942004555244598589333618970059193838098509247841884241922832596552021376544694674414654663760843953203523075627834691191927249085500575226367922872852712189607689633006988925762931958931815566753229352882150438188280076836253587081368932055431035077113814392627825691976618933835589270150361175211551249615623076363645164521696126547280930447864668608353285981550963656376853156712102380835977721517213616310663166554532826354035197528552412358329913172800372858822950956509708495461822090756387839833097284683275254979573122684766625624459485532258086941594699941276897993393441579103582504189365082646526288448628921263653166384616317381668265019485887076481327495986509675439196452966062742352513342011023577379944299876983212281837619394981999273997181970129104716555654054113275961742124066169798902138246096469631567812213678533886467268683083703420398995194903289765703070988033770536025820872050246363611130527923379937484284270871020205696198835356161380129731823078391554576821867258032040271624405902504721534830733054345193444136665880247030974536490287332426572794003047911425369685747034614069764391000079245911355729211508330155852559047267808959496724264580490275119513849910611244427327453744070594312831772948453713377223698788755904198379672773526378385440761981730613580105319211209240)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [421298183630551724587944570827245370293785756306254699375899895299,26947356717642769441961659670383721822052370164471193355555154435354060337,42076335202290849946640884620945366835711856334725827344011804050782611009,220752746231028305175582497583307859714562416863561749863629462418072766703180,49016956322962449925328946246947628497097987451180596331275880,49016956322977795737236749323735634724101418162450352286131829,42186763143839497495930373906066189109975312042411961359191288523036485287,2416681420879464628975687853736,3289472255571627129145710408949718815934075172595312750071223958824676,49016956322962449925301717675824494321627076356252636812338957,3289472255571627129146075784359051541663834067730091926863901570819897,5675470320341407513873241472521781475601425277162373409790178620270519,6277832144954081017398796076788435532213411874928990283712,2416686256582743087492923811810,730409567400253563006247843441732142827620792271824880,4233113173648848263906468692563178428070678089089048075992987186685943,401550924180546726160426732273949067269529374761867355700144826363,15543159562398342409819846624196843191033286390341057229994932938205181945484611086335]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3064618715136148720965611318723626029547174510782635720664880778939505314606435788817924146050590979406932634632424750607346638069403590095869714176890686274476948271186187344104859421059674432205723163668748095857226071563897735024165347684124124691567876166710981184743089096617177501958527780423864655859712775300372325533464740575469179706069869743829793545652987864276939799549546519619186159574875074272667467577655214056279683282336493776310562625520434238060782858108115222880449594326768449494262556878913545953838646470426371352350974158442637641703316579914464253262606006737114006236574093390022926006326012877042838215128763311054985784347257720347197154635900456813404465600466405515475700303241458854994026808451367695143199194901552767831345227716326455444414046806611446694294786498467138176453594226414836952971153887902760680701938142511803207553600422216493689284196154274869770670219309826321142154352045751740918109405209430090845977867118578089210423297994351343602838841101549897915588379737985006262021625516420860752831976722999698900714569209497280550984806585415096912328029223335041364209860662988862167938254591982754659465539540408496532726485378671440139911319402880835089216392168421581407770784867162263719393813877934457565377738775880991102375118660822022784751442175079912007630802277742123095462707224323607815867428053485072199180550200452512152505519485360951929661788085378701859711318815016134747961985066727502313876275880852895268931493880234019945670827825210016223858698044980239606662792805547857235183327677654338893074672180378205188077082810014555960270501256284361165028205229966670338800499163118513313152153481454367191530695189915325600570185147782327824442605405047590958861520009821474053107567416285362977258883293346859474492912393786433865686212988684603805678709972720180190148262711627665135382887198100760656573732017417763637401584668848136725694176013125005533326657159427554054553238124934357722249326924465776691618958267011924462908227256194609501326559416787620744019666130600783288400420139145994963663961112491222360620407048239406447775229783646427706318419163763244309350869924875381054751180719507345172233526202121579394493456363760318694984641599412440199341987503101887352551691719123492272813574769794182043224941600589325035589679710876385498671437894878299819101546540229566855926013854190314557026523535664633139986247630817121640368092438855904143436193262197011885209565873345078980433200201281290717459251478806112189678246182178266896918457272741502143581558140081006083738557642787442944984328440122634082511394026791231083424073906808422292845912039077003373479936439733527464290258793265465410841228547726125170837306848140233908084184068611318490378904265867214109098568517913820430719189930663711806023367361606135663802756754517563472283449685499188250831660156903289595360478407708472432411120057)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [89161324145538765015411113701383318216261229275273,5136271386998394589273854445781109099382087754635197370907754631194780,5983515176144482847263275103217546785569302669795821283674,9087599114311101097405150842481045,5149751360331969909171188220949898838626054515512132277416210562214297,9318303298032272458884913249433516703156533677031406102938,9318303298032272458884913249433516703156533677031406102949,63078301752341511281418601899411476071353194340624424575625717,63078301752341511192210159306724106818710216281631932027955703,34677663118531364095201357335210249179180652361668644165747890199061948920,89161324145538765015470545704044277067639411370492,625367263853653644704715949737980904264217108648090642102856116733,35341174408741335439822102524298703598919696541088619297190333275316349439]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 63132537072661925039220917985497928230492228332302613242902245819722284629086325149878778040491622568383247598080120573326205750192817549697577915347640586455979072484695501893608803435831433349715963812624565179556154182427106253075758002572832725280885326269844070894641820684585168220701841244132723071750154379641063527063236838088847101689803217499323430586034212539174963191417815333907481651212147940553841428316542145043418084075201452230944624294870379159144818609901550719086804339739391617598920668797335145680182643274506362498169091206348867895134914935543344395475841670923140028452655944107893360528630068033855456507201989166526398314183592217373753811837604136050747800997868229066848415096165449656955720833814831950366813701441454756564884136392672781280276436537275099386982360334834879298189369136402132699032915957883184501883906693851083761949922109844758392369991825569361237175586629923313342727979243634360879126675834995719387800805640044978569783040912755143636255987342137926831346664292999163559249006586851760170312078659821561984973854293796477465350121716243879228171886917167392577502707806346433296145823885159034524940308163792921212059821204409814993752659466543789291147914930104129013278914356397535991989417502950524855909954414765103621934668070772775899194905978330378851124171624299584511601786264733416831762372767401780681675500467902905686856426648337277578458042483097119977801383874687266788393726407998341168413822739389366754360171983352424859305384800780676911767787565811043542493259361809114920456733877537084119736591059880215707179499333076894640334007240570963123962780914482520058420695278084758526979942755768593669594095872875678530891486469946362292528289558097693784910848473505513335785077162149037849320807739490652881817536137697792757971581250096068882606322182782962858231820696508987914854798579826090251956088217274471213430086700658077303582158012226704788940919058049029850860318420328789873678330351454218128129428037535650699851636838110007231878247780752118658518530355044253424967927804774721230670761134719413581350756172122852350025275846014810547968463992244371386903963022946639152040370481943847168115313515232426441175836289609802203601110739352490078389226083902430607104967130656536290919959174338908613275294938276809712164279556708750253659917012330854495985206113351953327910747874407212100027609471482736699971756207675475599337617319091250600976131583819636366413409490083518865033644409814012191265224889088610943649248130482009267631950079288737330159087359968175549144604190830224632346809324860985238888772198368242474742794530526205165949158650747993661522510541561154159635298483875761746220360531279535836157733252195535109826906839721319915290909179551626346521138204591243213867411569863463738206520804406475895633484449673625448358030614324)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [4192673253648122196460508917724532990063317669015449346631313031883270,3289472255571627129143883130473302075757360785364735888213588906535527,49016956340944035364945538897213532372682685323058740804381315,5983515176144482847263275508954874169537639550465594026629,6277832144954081322320377024968228062915426699960292141714,49016956322962449925328946246947628497097987631375160034912953,618758730509096434300193741587810737502005783465731302992766757647,20284727257123404697686583639730989,10883950701359712526295301965500893333723999080,9220223583416900173440376100932265585161586200175660952428,748377999637567872097609308266326050663462605134162800,5983515176145598085971029575027820490445807105243597433715,3289472255572509849578077665439754678400039422881565915004164444711815,34677663118531364095201359527864134924656035092370677124869709273695349645,751371154990821522061783251433843897965160453142146037,1043083780838906053966538623421211326200532474955452590648967581617717997910538701914011266045,2367204931788954349621892049919]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 46293249817716680077143779614769722253616963789753383301378987465694512013115112241584411415153431090948549599383807461085184987885044342292331174248651746568160237863881809801059699231627487915185362713823906005909477526249612319501278189909654299783225474523052684214940146817532714459166331116975183771286872547497129379150763547665087391123212015597884229246561343185136369305397436269369290172758175387865197709985281955283531418430782626243491029186830619456499577849257522153469845021639773870965175722484482041079762243898001891859399366596171755090912626664244381991263361005357354501904851038284109266838793899004191551610392785971240905515848747765329030930245387371493559019774271989791744779558780978657365335412630467481607096225938901253370751718827042257011243328182315372519941958914576565340703109238925347324704287776327242204770219217090259776606275604027118036338328361507970200942318557323242971575818232833232664299722814964660563458957716533320544256949036048459705786663797919965794313793275766632624851987996489610371403286655280660099496526939198685882238109108285663871360703308090870160224142138162241907944746919050843349499840782466802423259350765223248972268306855057445829507954050863458035030482167132321502446848491844523420238818671191469963071826882676455122173592400089183324325991453885104657483393077782105491654639398540176314979276780093536325520530980384181256167193577802408301016611064175899387917461746963323916698727198055031021687704147566009594710227019288698255574982445242868548956940421989785851714052408614303774161471756282373640305371692164328563805218419222090363301110450967973091997617371174446441328020262487915118132343300674683136773070294139455841578413068685793781213986648965356250022916100784304379695392625087206432715860664409197833630158769843197710096833999277297554273220477929439869981990917706785176140000252705602586541474271550613760017347967674714792120864469537381069610020279883768418811291164121776626700909174976702169067911252373164652213315711314578945146372296843252982830773431714235961947950087787699046775817819727969543537697561705695173326330936613996025656257286090295317520375768095064276868041732823568944820084736978578950841205463080014892809202998132720423877142560346750901765038191556596898362202774214141981149879961958385033626551160312477722506341663320014549443609457352158488397795245728107599174158225843431949236456572929026579913767433762964383064027282648908741856364561015087133331088139097526609706643381524893121484660621420569965330188636818828116026433064205696513135181767625092551049254760250523157735385606020035982095340986448863772436227427498188933837598099054981036063569846168503804570924954434186164919019817249970023300477061993625337341868012264941508564356811265480456702367984812462901386792033670125538676463086067745656349)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5068891271607950833128564251987688108892474539487784373335195273587964,3451274723917286546717047836145910084955439934144583064071448420085034,10883950701359712526295301965500893335603047808,421298183630551722396405738677243567191460266248326057210778938755,506864420611254423433655809945339780029015157713116108362049580443,3289501879074455116159519481536627166527083361075782140352130244865458,42186763143839498525878131790012554346570649112454105699037244305989103038,41965907290362889944883813091021367337506362035348327039169503978549341634,75532071595348685827660369510782300810183251456093509777288679,57422857630133710891159733557913168725364021355443509416148193765727844372149397957586871771692268393022845021695]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 37929925380816043797517522236028167743895446562928861767716127702117521966850630378777217318008452856480071123911080280249349342186004871424620762042091529339189406258562852918104290222498894549039951969986608732003364619960904773948346745081591262126462276171082474345240639847288131467710774852887690382812963692098725507829023464585914503205062125634868759825258034990331097547700558782529820144644710425542709520138231394236128730256305507172208250736889190451831650231729051818008753343575403740597037839844304952518372025469771575369160931282665164866399678267584198338488212313566352212067132093452132418460476437884702908047620752561671081230662270762993836510396297854014130827527215716169251978957765665867768080758049465564630189495678319940419327344496103805051088967449122762450681462786832520571443801790105397847976160939013216370139431996434820523653794441239694047839828679541505149758596924626172353852025701819903129675090795579847326577184013679684060782971313470686252426405754452845019865482065040142662246231279536862170085809961367520238363769308993338822311718719397701117780122698940276810578088572200471885854439879617464470910939986259179116477964687674794927683494785647212857363296201333848957351942943359805406684938275732397717433957759076678945932830787756783651926981279675984774491388181982762105582449727158373720298153245096057507506054303495623989612483139579308745781465932932811595098450003515430947768126123142208889398371685905378431290993951122842304335337062222164268295076474283336226799507239577645874803461636934087231630229230772757590094831822316948530587274689694182574995781949740022209337048665945347687740574141470326900343073188995608427994161955207519603746880710070304839907902404566195945518709202484815695154601456144681888259115930761467202483374269222260544519262121781152638172808954728608868791570616601000622411874035853536652294586652700637640211320238817944774098421403984403880012938083705817298980230177787569634961580341426743396508530375103585142772697790952370523861668371281278258740411091742280813299895070481968068034648297227061780134071510034841382601848072766391749784767635406922787276079350014462034571668242913129439218268876658115278206067973735688300785073516915015220141436772413382060588542178368987716049331308824831326240671962912923971350452116662011293512326335458211689530340238047940510672996211823853651399934709025206603564748619995323377431494787639424491446069081741883246306175957591785606644233552725747325543580051195386796406875325767100761586892204571531942383587494144386953091691794505593792147008849054332820801828181301626227541469841563720049889473158147027272222820331845567982468339707487383684578519559060803863614463803879253101573718712216053935293009545406244122857868993621865365654875844334336)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [49016956322962449925328946246947628497095036026222579893071554,89161324145538765015460642184763065756567575916422,10883950701359712526295301965500893336408354712,730409567400253563006734710407530717738110860798128063,49016956322984739743282126263934136873089234532639169575841739,5983515176144750652208967540613426717737452726601403789270,49016956322977797387611688031775330905048988326218636624588760,9220223583416587625446822450046667579368072687509803298809,187506403286050151195729867022244252693309299401513056928316552003999114563010799957110783]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 29866826111471717269463237851702935391740653816171745373235956635066371622228006886225014192514573406264224442043021261400911786349923965994937139012091833146553007901776892129554357918093211796466486886268122014864043343559642438346387293055029956740232617780850087419038694660482951951842486167569666095214927868543938589294437405377846333143749148510635658645051913242634321100818475378881831495586120607097734622541086558114803093389145890726019771383458151620609628820253361114405107228246593929030572474075514540934799202075085008725954593028526071703864680299668276660345011886992083333765805535004355350163903022828290569191878127083341729191379309152653629847010668960318111328429758842126649528036852077197177162556239067884062971320879337860410260869051955154462695436214581007167617672378962392915811341298630905889588974531401228524514365134762079997440883060390068630710804497888794755819855766088119333342599889571374042528660703454056913715808265650616486062452935475896998960705962507876788001343676759198688344711359230907102694975186257033093083002914678434863687210729855825599845220292186856066822394946043536745391269064793902877937126874549605453044328032518398497919574069791554718747703380615959805894354269814880652588016208731867699471552083736417593345653794018826013332321363991341238259727326108140446799416770824534511722590641764110479997106889724116252580581899514654248904163982594000436755368794441166775199800163169143471637476590402024300581977601325760711659545715167336967726029396656279780550424477021821799230318406782895780605512394438696090363000189079669052155356393655070327029308209334037157078076759602132139568038728992570281831440229023280458207768697553129806472627469400793050462496527690685772365730309025017184097649961463499189409271391443389439273027787734794978749693886287049366380987982619334030922318327850428561741405503563412584083067151319373317711065241116293284265145051043158982480913793612195094294375786886750956132408118417705884211314069701754688492997113039569244162749076588612829908308801000079996652189139915462425930743655718083074130112596214811333226199589278020323528433168833703327304230319296899262844282669750315352888260986954196069550013862941720313496491971853455210354233036321199918802195198040656807067373776451262382129757408246559196295554701716257835858728505426545344823038540569062555708414352617140673839654341854816770241128136827618701134919988052040214310899894114163407545369900817101389558249415902913704703774068606889135850720464688901883727177365107500989641323977863576947042614962202645794544564014753063629271677033397352164656760450243816152864710483018364354879515904523547355706944579393645839852098677651480714784396433361580583648410070811620188791063403784956464964830436448374227924)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1328607263349574282995031978210558267551885]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 142 s48 28672 (Replay.Compact.unpack 142 28672 168326931466004941946023582931386428903182214184644281531909711174327148244589292077486883437732727594487439363618223915708447243574412325955663158697819270252991146462940859932513256693576134776681321841611211765885813505041739555530893187180001808226787105853261078378388392923693358257168310095098298636034436767442004647758364095156112915927053752656725585923537849758178985179532797581479460130233309663332889947812568367406468216488663206880975426515394123862157117161480443637662322124600276992012686025244638545115493942572737084737317195928404042946485524767342424635976327658344244592437776604247762023442785792461132353016936378111122522062153404993862401416004202530628548146559071924005319392975922614754090858402251321272048798505266207294444517969215276)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553459348820504882712846248994057907855679156161691438397203589103616 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 28813
  rw [show get s49 28813 = 28269553459348820504882712846248994057907855679156161691438397203589103616 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have bit6 : assign z 54 = true := by
    have eq : assign z 54 = true ↔ Seen z 53 0 := cell (x:=53) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553459348820504882712846248994057907855679156161691438397203589103616 : Nat).testBit i → i=29 ∨ i=100 ∨ i=109 ∨ i=112 ∨ i=121 ∨ i=147 ∨ i=148 ∨ i=210 ∨ i=218 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553459348820504882712846248994057907855679156161691438397203589103616 : Nat) < 2^k := lt_of_lt_of_le (show (28269553459348820504882712846248994057907855679156161691438397203589103616 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553459348820504882712846248994057907855679156161691438397203589103616 : Nat).testBit i.val → i.val=29 ∨ i.val=100 ∨ i.val=109 ∨ i.val=112 ∨ i.val=121 ∨ i.val=147 ∨ i.val=148 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
