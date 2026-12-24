import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
def a0 : List Nat := [43759800321,41075380227,45370347524,53960282117,45370609670,53960544263,53961068552,107756703420426,107760998453259,178129742630924,178134037598221,318896762949646,354081671974927,389266044063760,354081671909393,459634788175890,389270339096595,459643378241556,50583172648981,59379802542102,182525104853015,340889143185432,393666775060505,54981756096538,72574479077403,195719781388316,195721928937501,406860377853982,477229122031647,406862525403168,477231269580833,477237712031778,85771840229411,94568470122532,217713772433445,367281180872742,376077273894951,376077810765864,230908448968745,107763146592298,371679764320299,389272487301164,406864673345581,406864673280046,406866820894767,512419937161264,512422084644913,178140481753138,230919187501107,230921334984756,442057099481141,459649822462006,477242008506423,512426380595256,459649822396473,477242008440890,512426380529723,477244156055612,512428528144445,512430675628094,24430219327,55572860992,63089053761,63089119298,178141555494980,204530908565573,204529834561606,239718501879879,486040249208904,521224621297737,459650894303306,486039175204939,521223547293772,521227842523213,486039173369934,208928955142223,244113327231056,244112790098001,244117085327442,459651433074771,490438295785556,525622667874389,459651431239766,490437758652503,525622130741336,455251237245017,525626425970778,490437756817499,208932176760924,204533593116765,204533591281758,208931637792863,270504288948320,239722258862177,244120305373282,525630184984675,521231599505508,525629646016613,516831405510758,552017925083239,31947657320,33021399145,31410196586,31409672299,31408623724,33021464685,31947067502,31946543215,31945494640,33020809329,33020285042,33019236467,26577834100,26576785525,22281818230,3664450022650534889795930886263,67385397368,66311000185,66309427322,67384742011,67383169148,60940718205,302267762492004626020765822,274910391472255,266113224183936,266113223659649,274909317206146,274909316681859,257312835670148,279308438048901,266113761120390,266113760596103,266113759547528,279307900653705,279307900129418,279307899080843,261711418069132,261707123101837,560817778692238,547623101763727,547623101239440,547623100190865,560817241297042,560817240772755,560817239724180,543220759761045,543220758712470,543216463745175,279309511921816,274910928015513,274910927491226,274910926442651,279308974526620,279308974002333,279308972953758,270508584964255,270504289996960,560818852565153,556420268658850,556420267085987,560818315169956,560818313597093,552017925607590,30507269740195823584113080196436144,398071264022705,11151712112845908696934652481784009083721453749,3723878398533908750322635641015,75534817944105595665235980853385816397855455447795747406778569,402469310533834,393664624464075,27008753821368175268047,4089534573802983636,411265403556053,3070307716844950973030197301467,2476177510334592010144664064221,30506011840789780536712618972025054,3723878398533872721526152499423,2287973139692965937119448633569,2416686262338794028546111672546,2535607095586705459667439325411,2535602259293131206188419682532,35568925878272918294760,75975725290,567357127332080,38960820608334628917490,3603249178610241780,3675315566593609974,3675315569814835448,3711313577287061754,3711348761659150588,3711348765417246974,333671200563628255853744383,336089347386791491111817472,336094069753274360757031169,31584104822205959606530,340930363327552033328271619,340930363831955191593767172,353014013965727887468335365,353021097659567380012011782,33649960036470057144583,355432160788891122726408456,355439244338615427194229001,26861594246142497984778,33945143970446965805323,33945288085635041661196,360275537912893099765469453,360275538129070279925764366,27451890065298370400527,34535439789602838221072,34535655966783267246353,34535655962384952004882,34535655966782998515987,129757137703188,120959970414869,120959969890582,129756063437079,129756062912792,47815474015675051315482,3819501138447864092,4107731514599575838,48110946184425621393696,3855534333513404706,4143764709665116452,48701314078768254816551,4215848693592887593,191337842970922,200134472864043,191337304002860,408630210234900743977505069,226526510551342,222127925072175,508035851194672,516831944216881,516832481087794,508035312226611,34536448719079703908660,4305826106662457654,35273327472379380404536,3070233959382329738058779529530,113023684923,101212262716,3644649027093734715112788857151,2416735828444972180940004954432,80270692674,128152926073697920520622405,398962198239209832510427463,111413268808,102821105993,282920816586809944029237578,110876397899,206039913664162661956565979142877581645,113021522254,5263591170488516853157416240474555842886439251,2466275198945443945254684856662,2476109802223759500190706930007,298632719882923624488341849,36749967911727208599899,102822351196,19311171596153290128352630305919327,102823268705,3793203041324257920268678074722,35569376273417611514212,87048562582899218348249446,2535607095586705494856106381671,4341894499788001640,2535607095143983637087077142889,115170054506,3793190947490656690368984846700,27747505066844585657975383476113773,58441194949686898069870,25151356648453666738968737533628783,20771554662043051476821303970763124,110874169717,1146423081359709051173494930149916368470526892401299840,33207904797208590684546,111947911555,295009779743183624014008708,107115024773,2535607095586705459660727423366,29045579300823467150449069700649351,29045668442177702254745893687464328,19797890047835876091973598767092107,30830530399284500837764649860338060,309521907705524744099860877,309521907705489559727772046,2535607095143983637076070797711,2535607095143983575503419117969,298632719882923621263282578,2446396823280976503628763992468,112487010709,102822547862,691534862065476683527471031932993542492568,2476109802223759500190706930073,110339330458,102823137691,696978715322273219143025261026268733772191,84415795587345972134682132478004564386,4558164052885901733,3733769827966429944173468783016,85080409585238431989793608843868180907,105503625644,5397422868257550026254447765783847490593231278,4449804951267807666,3477185780220891571,111950074292,295012731618618159744029109,3654553756333927461526158709174,36453054331591537136057,30506011840789780536677430304969146,2535573241236033231813224665531,102286266813,2535609513438236562946138280382,673539249555000254979021396260738522033232052575703512,4449958882895696348,298632719882923624488341983,3733781919733707576647161418208,696982703330828670541330989334585740628449,696982703330828670541331043375582245818851,164169962141981975157975204101801611757,170161873994432793887581054965124141550,51428221697633456108280444312374975873729214005472146895639032,49016220629321862147103338465943117196401395519018345512440319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3854170034818867425478002288105009874415161749897726100645268087180580634614309343482342438337183635705632308787264155035150031924120902635705638726322524905843562622191952320922392400905396457294195853264929329870733570748811174261304691116941007104058005880944984545128998166177262844901759682671853664462173663637074788080459852035351647522525449751064715519680324177557942392133207283657113470865793478854243317422346559302219871295174351607856876024754876584004339407110079266160307328514523749245913852725101625180090982407400044860442910562008393457712638074938694529794443403836151982474152637896137868668436711750382208131381202701806500787757917519928783246534417786899433281082455899232901153124267878931062833112133191289848895683757474327261967284780871103536152176359367905788021047887227973002539956752161825182370732323170308273522549440330367376213803419492515139295687016795037703097745579939553729676038570579968278010615367954861164315485575933521083245519879125009843513003539124976402557655508186283942630317943836388517147504762952435251253902118581234335519329395757915171865687275858052958623656202834256403769167784849248230997096242858941718893876660155655461266561697337200607274487343454321056070608433648160784826068066877261644685320006715230400667882996292255982649688350465986964174594188418966518794352778819598887145132244629794268912239059875015070628795845594678034112450856578553964856610295191341983075935601616145660389276612752727012508532486584643671512001218471273896161956680805939738754550069035800157348821353341482260232301632759763447846705640888308220269961316720028146161085724902715786641647647735313592923091835003220264135453650169390325561268155368889929598376022852627932298200102535499129631832898930878951312459442069868598525726750094609586382691068603104041422584080910317645643109324777967441413140244957194087430935248159970607551662981469919794055960835293470769847704663186563591203979149416821768738635311208548447191762160526907563011003118016919443788427873454285556235487371604420048494810163191324989430479151117095443256257544080556449286649374161325260991529927014443386864947740548655724154312260371184165463661318775649496406142248735493936632293434192696431100181429580669736338356191418221076142458994395638069170271233172244575540821049576403601169645736791602153184313665631113889617172799764572081586497436514042623343280061393634690257930443177882615983518375278616912355661162050677600305347629344486857742634232367298495336618581908576091841836722881108313816855898928569832544590933463874131249425067334683193697469691984469811913495668435387912104054016764043095623824114449850002705407452074393197790894073518381924621897774576332345705369316469471864195949125040756724245311164887710255916259053004317517314331302040402517632371927696299194206888949427013470801277093193703287952264813504351205237136927367188091126417341762626404417638832351515572407386081086125546367959560571608038739147427859173888774413593530993294798120974132997393101659740328846165339895831952867094231302962815207069304739308119867618941344170253124842616885381291522915745292837454216076032786559979458073048915317085366119946933164561595661573595971425720259439469140538946194407461119514555433202616860497086485446857574852777408261429384781123932794623560440175118212487177969285529734156050086433555094560560195780659289280303654825612683428688899553467790844784942082342303958852776145409250611333278726313394977604738473521139036313285152890320818424598832183486133792193908959913613134972872877900197866415207256106273791037765943508002945085186673420542253070212059669770548182363729454987777961547167891874728205371277593884863055290117758917948244022641089680743549460508862583419261641346068350934033305520541247233998814728555003985495559966052969362191846504294708926900281859274393722236425578321408283712007533565490526641035175138396264295898395349469120310980383372103733904541175631288594093374511870996230285230169593583361501462817108140228610)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [287752387290192760381084185,543220755534445,543186127360622,3724022260706406862396331922035,3783443383625320935505759408760,4558164021478560416,1377627200182420534848886272984723813569191,101210362553,295005647204097173703234282,298640688876356841218675436,298640688876356866988970748,30992789678531565876372490522694397,123317222723173012348670730,1010230405321830141081739137804,114739163867353602454668956858591399681560283058960,6204281347958695905429855743653508926289530348310748861266,227301668694507496554763091,3477185746129523540,28485105643288134259541,4449694986146386777,3070233965875637697401241178970,90258610072206873331406646244887148441607922422743,139590177222473227047883006925876923121614013043673,164169799882636229055569761697606833136,85080734143412216745472401551610254324,206039913584936920983415799535447380981,345608541402836024554889259661766947239517159270870768568973362890742483555327]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9165382547325918726104408999513052069890147746768323305794289884760183170640198265610746821409825261785680523285560991311153281455326383716841513183003633866120540854531890954166073374047054828827244363218608729778767997824684650269701763174591775458049037908843725440932076183950001758803847674778247742724853118404709393001716065427016121776286581459669254798607441649565061554145228228186585457864161873843941748838428576119904171070612523131907368516420192205741776055962408844852181192880506601461556385350279793774999827968632943229330397198418443734427172533402084223429255172127943740744647333139066004723295830908188839471208477017699677182527037030467698506723579277555217469664845725826076095631825324705749868642819733397970468205197943303647992142033743600887424918455354469338617164001884520417651480533778555783931262031635782938169954175807533832271697601158880562071720221742101135226648390636441962442046888629722536956384470107023201831515679774243441611917265956740337764158124389076317468973253435290729493398358599207680242176508442187941560784729653860601167217491196680279373401801227943211559072930963397914329595209841463614054690281810788864766072040652355702723861988243155475742692906446370287412814547500789964269398552449773491367027253511876261857172421716948808167229518017851127269951870946410410224493298251658536018099196850963379855584312842440769046458532158700723238593340824167517613995667149890947559870741814339220411385026780466284178043690670656966703043593329919594011386380237299046436268103782817921301507144417389946146561449843923815803620870444504355981137218166912895481159761129559145695275186050471576833554266762360340836325404479999712508312564429956791776639660151045219538152016316511361041849459959657564513280199677248016481728589378114215051990805086100014879949560870756824133621858743127775911178183520205877376230938983279966647124730465159730625209363765226672899823553292165592179118441379711719024416525156020659301652191158300379459760780228381210500084964814445231042088999250066897776760627380344549419074779587827941413493235624835722925816744274998490577946116825506330986479642630806578671889452178209864431941596851580018897043976094572254204590172794762432605503599087409549560629205948872353672888236445255387212051531294055795805016939063212867279227542082779226935364967152088741186149506786446408460266370034357294191413913681677805213044520739960902778478245009424108818282706675910466970751233577769875383646616810151059722672050606003004237035452337929721640600374751007337244013258276490539943180936625641402637787438913859710302676253825595566297278850284751802515777151120053181454058512727118892245580266041177788676584938700358948767464442640150073571250884426742207408708502192204065272891980728469335043024635064)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36452946262794277950660,30993968198658628869399034602165450,90258610055884618562843652656876750488485057402098,4143577767183815923,110873253108,162184314905398927747515689561710269685,96378524919,3080137487223749159026731193592,10750260563047781441628968149718595423750821119,691532202473600847616202951691865775641857,110874039554,3733769820882015423174544135427,1344958098143114817350808078398927169000715,34535439789602838320396,20771574470294229302011635870471437,3783443383625320961880615785747,2535603467923460545291281634580,1393961419220890522387756268072867463959833,3387146614605051960202877408538,298640688876277677724144923,295010370147111160102130972,51628941824609689622917687045813494517851433218002182850188598,82763587054603863516938471999044843153484189780953392929969476,30506011840789780536655439535543621,766340221429402348776740237949963161507745919120446798,927988508145836960159571448872895479048618625301714262,101211411800,85080896392781895029846871741784102239,696978715322273234860389243648972665886048,696982703249669319146011483929693956576609,1252324191165446327444528335076125570471266,1393956765705960696545839535877032889947502,268413411801764574463235442,1043085273537175417034827263931897905590880530920654401966926927597675449104985714477172135423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4058077028654260268584060262098654534102340985590986581933290447832425376372121412163570731348831365696772747849243307580613207881945166571020948335005283862004333294873464796996429360080462109595937706538775253362325479168418673815209978524868698879837718277262978745162044547050361125641102541656788215515323196580318368323102387844978396022623640536361207020944567679397624755078179789345536621069787012318150716782582076818224420573818683167005390278164196198574299084578363404054758851090359994373041761269421092782873563663972578863368403791919351462525408766796294169088117365205616599792796240910987537521050958950886789484031703148759463926443461576235922551758070959097036373186736111986067008404706784047594251378776211351244430253278767299870079110264374225748270750421893146414726394524675853325677760493565884897999178446961107097660578024238996536032494255450297314875539397777129182967042348144568311651698697052283218287907507456757413460939255236103920137356140685185077120800475018472840167223342178647713797252321732457810315330858150622440682840619083903056450510120286286694058726702779760561900507350048880619202799994754758393292300760146841859793525730877165755242096493076533556216992581166278573527497043078321853515799600559052923905404258668038945440534210585636501976816706516360767913243862124250174130220143685649406496287913360617084234361983356004361431216922474004619392948978661433113308022774558454728202142383445094213125453607706415322475091616888606479384599671306301194805675847589670498860804124664319765795244249982267300191514184100508664595489921962787696274138961095972139695243160455387648071972656136351730718843830190926466474015041816720645861304367180267285562281178738731591269947979819759162581853564372018308555929514735817453800882698199228422515555152335106373380827742997654900079130416589263386920316952258195306948732977630539845392976044311607345890601861346645817685794532909539870485147426615247203269347764917228095122731267265544649473717533420689150760782447959630395613713134121966135470751309088745180078735454758743215626593056609076672665214993478235113937084650118764779840888525991322929091632925571621591948722962483212763273690117020911875631305576616226908011268987358567257590332553302618957980171590347472641865540120574346416471837937136497180352396029613930435587140166049672285687256270511920597112884003499645809318705450339212832232774010776518730596328382206536460253938884904021263336272659644592116909002046861359186313505363830693813891331734491211095946062084492898212877670116550414809070531376053980139423381885913583745429931162130370688598114604409874171206980459335433501160633196815598721045080877851707559090072736392872262108250454553050501405246001706822615816403221664784416800608735066087056699889430042542075517437919154574691243524092731346915368)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [543207871157881,3525793483219698923553518917282,3763604910925408868345193043619,3763624267462954343046103832228,3477198972749944485,2535573237251032055952574420657,2476109802223759500190170060466,164175317361724532192454917425088829112,3783443398825456104031044736865,309520579431803470082250594,295005647204097169408268243,739398533890060795488053706235904776418655937552586712,308311358446291260796278746,763347066076148659602693624367571287352440001818990584,302259497341747723753035769,302259497341747719458068474,4233768524702357499,3733781919438451563085982210046,103895570431]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3739312321123259697610177736162990872065310378784687484061859427486356879100539598338632320559688599339181343769318318958723064133934907146340327492447056213134420119028221594803880928437061274264591438312033381349891219101281325428175027493184795104038435752511073625704766042411026846812607350323085999610904312757925689108644629369918924760662517319239602798441543920364116666540069452069054121838489577590654314882159586305482140423975062811891598769131770852552255994918065980913175351740536584488932601116719415738264975609906906057012920653295643253750391841492222652838364701554060090359758652312364081998226861438099786024765147426950986695016132684241411545199610537388042431973810727792375236170891367681122350315103299486271255140096196694021776868113111158881830702977151755626151593111650816364972736575824285141620905548870591573748300058174260245942217179978729858291150682564443932208857131752835486211584414362943894665425786107340492070179882075451255935268960300937639573516452882848448081864058457364843538306948351149100038260104735082881316342084746612827839967740664274673538872778508534229514500695012884003577624658596208830457576838730599949311094631714236637243063657320199662654027813453295350809720255792132083166265681910119790659469685026331648725756063703686412782797343438736247377011527641979451960406510023204339109467219748538294471696014150799439454432852723958086839341031021899484590951281853595323338537651232697153301607569317136293494543828366472622255263545540724291798139087692160381391534386251510375389367172012061513921374506970464891942461284305767192223296974912759773746972556983277439280985621748433089024636016358100364633030761029688628052355524718073138971807931942133306365834068376842737581521443122933003783556097770815200975285773331574339375186394372187641201479012081423768243882425178460800743309921844977538827600229721395659999278903250202768425120508743216017834015911621574725235268728344079436587078949509433017369414037584672083052864371454429841201228433509101136533468177503089849612761602994347194445808256927775176148221534313462208974239299408073095576537322368103163590607595793616009934454419323447645047589244827653787291786193076778940475657415653255036723438331233798778173346219834574747370437936278703563425642317039833840233456444493600181108558299146596196502080361043621110290763978493774620678446926972118611548000891963146086842383910633534214364054012646298961695636835644740754801180999408131856257842925641642942541995073367219537356463795760279730672114351095061831675271940609726074007299229523770117528864532718336330093159770638094874766634551294707518305312382213074926143161638727293919756440001594766660048284291096252693372096695178540314940044631370628942079309965025371851701940053803966362171791803810436859329065110278214407246)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33945288092232380028973,3837508939079096626,84567365942,90258610055884618562843639358544242040650475641143,11374725009346164748764251115016503141709257047,30830530399284500837764638853994840,696982703330828670541331331641151360604508,17850540996661023403726973591624029,3369033409338677598,298640688876356866988972384,25475914766627096899847914417199457,3477198975970777442,30993433484724132335349618262874472,20041437438749455880617517161224555,298640688876356875850488172,60064508428173338614126,2505892906980899739239473617263,20041437438744143128164332646046070,3070240012718399102587788532087,25151406184192814905302504451316088,6057152795473384585961747634299271259434984005388215392735,272501313364277985388503495721095993827,20041308556360812868133967560153588,2614665982214546984629847988725,253902587483400609727662275145388497405,2476109802223759500187481807359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 996832711370797286460871131314000261022873892819661498230761161926874156261841882163709538333790919010767578855102836505917460472116481836760184277954018828775973316309588437699528170963165521215371969176630559318983007948528763104151754086381974904817656727595832499919033288564907575090020420100594436175998399230030926678610509026311359401494364856964853703042632778668663285001183019325125682515282405321287671086767590137089536551153506062551371828061555734235508856164217539318349678555316858493022946268523649228783565962465995301939562010326655663551034259303179932383960583657716607312816694201388882988942334202908211399723552468276453643296927087086659645785097819871589866001392716482818664884515947902709565712184694100721619959936887938490126146941839059363138565171340559298918215022568955688597866047731614755432683565306627525940887772455530762629421956383790257590878787038993808473028600249946757394649731136105559317851961538636676010278115150272681669351032935732498341519723355571938735513315566947704314190939540096861512022033949925780249948941030267274537808809206190605066626237675827879536613665182841844715435823741947799316009394629916964586466629093343662695281044523308105775946367767159688095844958311436152363193989328929068949391724028358126957955751129052999077237843078977685188933365114424131340671433177435673852659555670773037922619207983489297913805178607329308070526833979979343235772487454231669214582424682988224202580934293923298741160965614630901512202654079066643494594476798294754678728338303947638673509615561012081824057501578147940462895392572907267174821154494895844521168265342812509321502897024710469539035902676379645482696723269562445291441101918778675528125532924447082710448960342453415555754513764438848579520908499294588621335470712797560932879224327624007091693399532284092185344725052102742105198335003178280269070654608402707790519251056827243613561484221687797997485302899779861537947164405341884877924558124770581421025831811085011550070427828538544095740393092885341063503259948284672380641636429072926167464147844443925907807680607121206514938605197476866028774489262027131737915993263940515388913267371298199923636767700982039779664483351989272076626230442495642793690381316788956788577809206784700407813991799719692467637307551135230121587680521339777153617311068430275242383802973945284294244220821295669976878656910974844050270545700354868821878751667100800407124698331383107731016850956132678011698561108755167241685259004718493088571080840813135652011014227443345815673326404075711631319458305480956003834242179463709990328143366984895177358780538946752018002132026495609255691656420846497508488835844869936158545277067531307811855129357335289398997359428998467213068059576242229226418178862755818609456256564891350709946155997)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2505889280203440895351949498997,3070233965875691740596769233527,11017896735337477851909623945134698412074998527,19311131982071885530319834742987522,20528215235384368305688152761932550,18554916987880809282425836801972385876824103691,3733781919733707576651456387852,696982703330828670541331331641142769621774,2436545283677415480966193126161,2436553755751270367225032514323,19960178992909348432845719447640861,226092004878982929274608415,168831915732862107413519435670656064291,268409573888073368427502373,1383071053683586575675502640647921906948909,11330118071775941227933719255681405331889822512,454574852247070194982984500,5149741810344642660501536411232716241840232587502862900050,1030862560113187412951885774245130888642021400441061337127251700218715301005375332067530644338,268409573888082166668008307,19959970980291661322413666645023609,297428516934245598341307260,1875128073799631800720019916269502815390778704647628312253281943091590478168988558,4035695889584266127,258738610071048288142662544,86969651449057786975335617972394510416268302785433,69180015365624006513242632724167737869161248328948048739990060923986848915845819844685462461347666872,6130718568842359805911317087957757409076529591638284704700,4060598090105047969224825183166,10973110114715432773117270915987051749836463091,3369033409338678260,69453655337955065244476307848891945550832201152588023492029185018265553175926037688154017848287009788,128285917749866645233276004552076139519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2035850475216469667205583169633122167918499678816775116924820035359351162790817965692003750325127870840879748737523180664569100407105650088294834931114333730276593095298822233298564106155523955426725550633591464402805908428172057199074699328870265293998021459679706754258678156372844776378246063630726998706127668003253230123923226357916998990361902799052945475364100533523111073593149821613867171922232379978157663264972757977168223975218232346749717223177360496234086227933191174506805421438239974617441937911278589135919185407260200988844281232784453792150205834291755083980148055756588428749770872089544753670011025528578952999208356393384385476511690796121462551597975915450832356847088329714972621478701189286530147339625610521305188756059726093733633243691784105826997559702393172342269119924968800885004301252876547531944335430134817291388701247578852983431747800466360067250517264387715955919874718434805047731918491229180137090743651147740706005363276676222604704826119829480251084373494043502890528865874534681466044717206001405054599582061346435207677443682625884254904308824671987698066656330725144519682575701738743016039805420086005375923393079745478278317267272616609877035027623214593369378199798556002738427564675776228271740671067113682390241203826980041616191487661333467352863547044754475490628935761208399029359933817475477560829960193204446778975154014048070553137969678450227201528106190685712298023449063831382924799642529155872607953262746832554746969412753253188796690582480525512819849017903878805386099257151015668263267793000158950465268939948290847109701628890692513225451498983578137686003316461321390849771513270128161714303573784895957475451215439774796534831997624921923945193402995266577247309343261188977310270587213601285936227819533866865622227790488581367068393236462135979257354134502076484837111719322622180007555232846339965755488356834243845962483345029961671146547698009686365097267444180479136742617741163742711751919360556943807594717740961175883088932335411634504331532808043564604781080905092964765447630826047961874458868268249803440751988104539410919494032066951711192037042454277360070932334916147314081489066384063965010952622222211731897198419682001284498325087450821352053156547912565668785519590855973283083124767681991300770286939608971128519348199064699145271183099291374567296366186907270704298245844454960118876566821112985033221339647541305318647735446262478839464015176032763736306455713690530761394487557460142273190040428911060432122528154934034501447421250106978286550038682984504055705657026057197152014569784553700136682906359901904447997810385401680464334525420778681482265080923780077280158736938536113440994709208523932374970942104253268826719979938825552305303671824457661749672879046365103390865959505189886444729892164195825509901411681531217396070614525)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [253892933046530587658666920029402668223,2505885649293406934004113480933,137757814835016980372136194797914899116792204500225,4090308651047897095822404164866,50825399164866712348493033991295868811380457918930110571748724,939964052963605136430976316860694142766222832213171578,30992789678531565876414271964290428,49016956322978893647731269686079542196537266705876563799186836,3477185746129526166,2179007819572727036320462544280,187505796202016806643256650473981023547800321364374535468691654773998376963491733586189777,927959281324822378919467654477123963538630870933511640,3316453596209533536525170701255745143167184964802645391089057501257189,138851264657776065466749863317177586883660033695208,404840526881046574282857751618131410385567969850493900870081289711,17850432057939779683356841306103283,13478695875601900194845022749977591807610373375764182744327926270242386562993666006525,2846554257364852222,9318150636146700459960224160198402399134074425570910674431]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12297928554858146831044596722348993238685941464300824457945398093377526341113705223963041267164770463318587476203507575692930576530230003214799004774226475495702352632977142414692364118192063475210395976228443968915157468123648248352055359440664816122462835557089956566480714122618492174152127545806053713167673012256229059206316344544343958595489918531577021658289809453032224033181929640694016857441413514373962105577591153903028811197963422573683617148955350715038099772833224357202147838407880035926621284699026663209521607219908632922889555246608155558642004449304921890887095982053862239461760582506344131748310277958854170459062553116197861663290159034381119183399086681102326828984238542598744663138616777267367171310202001998386274513019699042391952513716342494302993687793524374523205584823951190805130196322217965535332294828502388111343027635511472460408037912655241863878863290519043318823989539600506064723157897591134653737935986412931526109338473935146938955719025104860682530491662211510799973359302584704252314786041645799860221638118641966709816905992998344338722296123269225793097207026343001920181055965578448492856980492758878229381288072057281789491720227466647465614370172869790876789962633836536244523530534658423982985070217315851801571744273289232594107061959954322915299670415832072803018073320157174029242925913877319568048513488845936536258125943048496162046261090263780458556026143789312979970448937309221071301818848443000146099888937901715619520936029331008679041030259915974675299004586457695555024899410983699523126845051881423443557189586712423984800366002807629078876943352828903959595156357554736062485767630757690641525124822911193853916494258657320444724917691099123876251611100209276971326635414063038457610767377910464613234584432859808462274749325725269064900707244405901194496658858816501076422094953998033302625358641300154087878485745113232888068782942585768160141019519926609490518358749332283846172793322275583117797358251316140363716140584127958694287776074889996937899332102749953322943450173932519899761216213799096198511458282906506239489316883245513001577658129027000409319821475019198624069402287979301107878837127068405996553147862526090440383590821993968505612065165310356707152544747378954789984771131011895372902762650092879056921869740129611925556756840278075221394901277204086843656932086229953661473671646980885663851604193722586249804974825713762573757074477825481023841577106366031130939137008335887644500339264942948424240162650477528761650966410458043097337230481898790444427192602075915676094920399234164166585880081635485963000564753808895877735415419299147447661130123332309934857183187329331178588673162129885233391428876855984205312987902699174865404327298546007606330362829145372120336457082999862123775985191040)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [760351352782753878340561071966731363163117743478775555,5983515176144884478482821006601506615788240549287155343191,114741705684033830130734413679283952974391093239640,7700185565362701071477117840137249236778696047355537825631,10705653644089346327231939104352659807822749540,401546906197834117296154947203482912729928847520959000685818290070,3289493648739330713388123980964225179539896772831217637214696774705058,3289493648739330713388123981007799267165047708594442540929467689082826,3369037809532739531,19960307788242786989499679935995862,15416493386685177544169752978399195,17039816676437517644201890550110716361097060321,298632719882923621263286242,372732955795704727251343540085889453265825631791022150669927984282151498424307,1670523685733641132842396043802571752795785100621164822592332343115490085482262133505392517119]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 578866892622743377787589102716354720945516019860516439954056549548109601260680461787614211288214900774402712263354077258172604202579701635940576633818354085769595548846482483879991200583968624273902621928892521531531828244847323997673861925318452519221328848932091589013173159653034308411064755008749839604699810084147612904678914504938720450556022821949427501360074632614241431076606961627724612309708419028058306547567879918845492235636463095598825375011937061006948450836072297021913689112215284593014216401129842339731020604236013925385004617674788149479985920407069786128565662474804395371056353580416439336655820756410539640347140384745850913607346882641380489378310513445698658821345387796540459282155119358783970774236709637234161621023269521970727957375910075001842886684159062964874713808893010091777223575625998140532349705335196974296413546752027533920353205659536031404078321333234950905185704190363091769269894638779747883903962514842485028992429585850736998860863466901232706312291161687073884081312801358473555296656007382895126027846854977446840271820288007996604916130337088059512970842414633755282889007991227946212689193939154330589679204630490786461174939032105062473764206966129541032201644150320398961733327924152596011438604295413809840270793404181290070008670141926727113433197339035174218529137163514893582269151317015043679671909523879616938917651165686464630900633457755708815358706347893233803246066911715544426709364632027678092735678581362137251277397295130298072800674986838553285845827609508163875715576656798904121681668477232148470691500544532389426718353619635322578231815222574457800365161179339337014176578925979519328180651396698002062204919478525081243908252259127377722674178756569051690329964590722208712803366586578003903616705088180723367035218202825802166884507151557771429868286825800669555747434323199729823905330958619074243072222249176514148079574885241031228240629943261374946625571166356407866200255700988405327861523132367881297827127392200355963937574222319099478736070079662765516543668900900861426695453713560383683217084378278537253286316413505236550215322876306184449118300060587759015637846060077830318922325094864894456046807603101200664224418473670553106194411981053473376004581793136909094624413299465282580819885373982360426934297536411703989502518270919396520339391454883067332876809964093831624551716888946133279225752858109335805023656702357836212635800301066315897427058561567848626332019906413484474128104140667810700638998453173776368068563620031944151458974373758954353838576442200505424705476667204046343136818645411356312136844233730616958973805912276659900531263866936968185262563865942025909532865449273381153002212817379129898527795813399647690333217248758870808305599661)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2505820363166608585006307188834,302259497341767512012464227,104432246884,305886274800611399536582757,102821306521,85080896363065286210804340662056951967,36601799413621734383811,115708043460,3179184781248341435964895011014,5983515176144750674011629822862657401478604659118119461143,3070233959825105641224507433240,5983515176144661454672691288915307993085987852547198427500,25151356629110853625134670737809812,149814935086079820532958791645351509852582400991646,957902161405840133947684036794636366193253241303474601,49016956322977066636825689687540698587128365473658030475059701,14814406718990817187483966810305711971964985281724394409286086130701249372887901413887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6785088213424045729628657879267400867753266275911691783624956538639848688564473780668031388081106052444784132601530563842606915656624717903684702099253060746218679575895659369928029286853690063953297801138244677632790953665339382436108899631891589610481709177829481754485880401601376606876279568222110306431450705337055861808901820017698518743085979359905626906769202702105919435144719143381079969219542410628470266555921513083357094883272779654318716629778017125312946921651393331114472017935262824979433147867350651320452301742256141634169222172565108768309945731121097884223932918668368470061489358123575129803203634730514772796527070500045828749899467392951394602484968363586103122778166570144309595090276218512547862715203781001206516461142955161345693531308501796000673659702208820941337096866575617333319438078724527153122401033257671076652122945292769484710911632586950617898159073654106224423217019660865278042071765134366839218881743387855128311767394679431790015542391499884986975351756307141700200054844496945646258286829221842112997200354804332434345070008431593210004537048655728536793596794009694533895207011593934689801023568146892295637241582732197377948977287804542265286323546624402647345556472051910448939799518002335153858608586988701957192166220062696940031653021258626015160064059197603020176589914536279964972172547740556575715696117433108915967653198545352006693865521923969838014000482258214425823309571807027663088225961395826065110187542874424285097666655076380510614926732594430418850334383262945901721840112909564891788711318542522415477970073737449518347718525503179543577375318989127408635993785179516494071104299045315828702899888753777974523131503672732241573638610143728590510015358278154371527870467914819440718144017859068545549889352104459390717586650389615742924260298258393663527189583920640926726645704348856708910087458463171576386404705746548546958642185460462800765362877774352136801064033437088269712668394566920730989724871666574801696684916535340223397151140319644680803520541909474072382875861750917813715636371792878341137042318248334348646158161900944606469239877205781510501883663617350653986332709086438270847632686096498701448984191549437174927418824423477223324565156570765795844704527581884090311984477078881035095973628111326276890737580322948517317365127791067811969615225183853158056355481284293707082916797290328440132965067135689863287955339873165539378208890236580216798095416935890787964162918300258156065381101669204671955624542616737647595090324562721474859384811587562185375463933014318983102820419075623506025690965360211713670934997275588366641216478477485348652018203591098938910774408531132867949383239140696119621375095956692010349469111914292733704271671939373084602986300582901892066519181120239304140423431516)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [297422907880871151198380791,305886274800611399536583416,89161324145565349656713960097277850961739061797628,866424290091773,10304672454430535894237585413513983,295005647204031198442169089,295005647204103766481150722,295005647204031198442169091,2232337407897719323949993558984027379049226,718444254030882932948745075926472785101810319791694606,3733767409819642805337719972625,4558137662456603412,25962752079892577412450068075029269,1227240468551460741290388404027428446436516398133158685,2228549599660048146741313807134,313124479180596406437618465,4053725705950602018,33208048929988852327204,15416493338316043623408041416598309,309517775130387494726542118,3441152579250168615,30830530399284500837764638585561896,295010370147111160102134575,137392305621217718678003742506512669858378324648753,101210694450,3179184781248341435960600044340,297422907880734811756536631,111412486968,4594091676042732345,3070311339341756365707754545978,319173093982479522598757180,80427705902265829152585056978344518463,37635375470912281027393,29856974723800044570508589390013256,11419370049242648361624268570009117486297686863,30507269711186178832010646824690515,4594091650541495125,5068980131064272609970254094937120998245421706143388951451975410262893,75532341398379902872257357977452445225613334578558089750651767,57112416776864827712377,2416730996874286876257057121146,3134643893879939963,88860828540,166173459780877335177388216784562463614,19797810808792142836257160755454847,96378266497,86178112386,24502240312974299003035039470789507,27747505077725803496247984981844868,696978715322273232442685178464663237698440,20771693327046291377819240342889357,50825448282548983003059644518457001779280675956583254614483859,25962752021863400147132925538182047,20284846164657877775170650275881925,620406043558377226875426425133753511983968002070451932401492698087,3410838096532711377356710892752581105714780483784572002943344839631870,10705653644089346327231939104352653210212049919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 49884926731486363356657913209207509295936675770627147856528976012616946095160827035739587336147781958883920695228345700183925322761311708661101268903967396708566473382630760048643655316809412490518365395093235729894360013095080686386324754687721897153049491300191820935964750953286745399178517497863496137505975708713588065370516230931560680296981514927329139982001586025345259453228306637314373378616914617866842287831228451237178513483098703786686606506238256078980205484008187184415710388416956241082683342822063761817020836649092944469879937962403698175637208436294032485468130017465332434322990098049989128731248895813297685158504836018374573568839900460408267909746134365829984417273843749622314515201607952388018354057432189358136691046564588424951530369646453172163584504761812521053065123052887683950904514688662626100038023566748348083178981038222701193007959697225714521931603012650524816095692127803439488681610342609213727481966176545506837384103143402498355768278264537431754309331448679504525124409358870627331461390951530520083294410786902465485527794715223499282604985095750911267853159487416504343312023594540660676058784524088156875218562644030601773577927751958150485470185555035191171082418492204480072524352212845860374099066483959452565847454747407560587465005405112162572418692254226590504697444904115187971114704883043906607119175148627746607042880277197036923071644670233282776660384061434723080847681118990466330084714082517034462978463571189908776397537667747473514057774153496666943381812713123745725376962427167501429559280693233592122674845608422342091530451059793803216922652751222159090597662905471200379526164636131634682911180218433360918877800369783572194235633701160832134722094294893471027964789012278766435412239136571139287973787160364693406926731834840366128417356592832850224789671547336111077983274772846542851873422132668321991502832396475066382560735983040684036240412570434410695077283628269116506508590633328226764847603840768676150799489281652485078499237163625847708445541049989229020069728685388501873755837227836183882465507540224833217755816930497933380437226739466933996053802292356680502030165470331965694638510453948147132676485859681072779310816072548481069169614166362938310005555273377562265900553477370047248250893211712722270425177039718644550861305579123752184353002142039483443957346500175309686387742723943594207574341229017718572246175855924336947591178231239530846661872268583371985074172162441248595142983602608215179246343754809643567556343655114860030740957476361284493556087917751215503097248335119132543759649496628893675482551890080071189799181122102264686849870937545339395859079157558153670022010953869712038179191824216896232929450825395199220954050026658614067637835510421370967073755988461016786053423176958921441027385632743340821779210768805542879333405778112719956057931704860499562895215140447913638961323701522153109440108826077529084534744633460186558898204305856123126268)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11285538362108575346131337480333693861814182936,102284239953,297427483448143740028953683,102284436603,1125519594436804799038886264039046180509795159363036385,6032632858415539028758462082338171816056913943095650690345,4594091650541364523,25152713539559085437913798896756017,957903260297670925439906007939657429773455709023642933,3763646032554925964267913389463,4540037459091039641,2846488287203337628,5082354789895952940959265363033265897452551810920456315608485543683583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1331537680937339652588119949211128739980075508936629872134402276282383689240428441852671707572835909054862386608156249619139181835523673016856911249506950383114245617145548563566832444903140526231973883231610123972406167054962706606977840457726883368980215364864444323143535081657103092436201217116486964302422211835648675488906848375507606997977525824263565551253896525581808992953969161699744608339216900126614487291703900980192714111160591397069227194537288291605914037621075813890785011435395723156133184434374551873794387940002934300812603860599537985037091037850205002873337781891819980934157072255170252892230029856659597227302359488368142975250700730491301127412552751985786596989615234595445095345321025530266522040408042686725142021716402582527336253688858388079929460824769295803698624192077702779005953175713442174708617169568544123117781032646937632127069883829936930631293856683890351278281436334745482669361063575101699173986133475262857877429405659982566523479221959891186970267174311473043990241178715311744858367818399720529412494104243308285051271379475116004562558516486012266819290476553331019131485701493927485632838349654132794225770652238477130159186820603113457161142004638443256890254708201223003346693411953082134710994024874334493274842605205602186996088363662626215386339770945301358681572708968436211951092429396920166206033169610272254367435003002794478140345165155016737052445470019723545159805591701137460314703239202152586258127006589459159684940379747214611859505749894890919553011670312888666590583247097502218453950784715483040092661277132758164792311548073238379190587273576486453230465817276904120197911272947261809115801493871805078348658249654084133136075752289025902394923977562633880050559678219956667802112671977176647020460193832802260381542011885775328197278130167365282685955412060454794184680852026088360838887124902458977216824964087456558690212840838078378819970996385499710780793514187491467666036200348504435202492565303745668375724474125195882038815952327525306087112444555978959743534020823852165310454321330884925061529859463889853959452083412199133134243265942034286215550243207624269427365224296215640203679397686031462331500475899968835590587252892525916826729885615999498036902821787484291576053032569998602557793617386266883144930743338809148048858609518523952183034267680071163148484368146687692816240544894556762248710630248207662551066989685716911984819525024004032292566330819435639660900973249491996788487194356326559595608931242167809770041609221270360940670442270761447969578136179727286037762444797701054423981402479964335161273077675033879718465566420097787480750137893630993320376091006022296316813583607870634751195542192359548185071968275499313800669732223262883090495623958536707482843937777899278128)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [170161873994442465294372205366151095811,3110013682957681929533867337248,37634799062920428168740,393664624469626,116243080901,298632423996159799636764386,250569051433826873485590679226470311703,4053664119340803911,10883950701362957721766839946599272797795395401,25477232093217512236695176133125967,4594223591131096913,2466273989134865252411707172690,3783299521305122776650426034004,2535602259293131190792034723669,3783299521305122741461758977879,3477198972749031256,253898207106860092091256152391807772510,4486009690011674463,20771653708129330714904572409161571,36749823792141086238565,27586543309564863304951944952031081,30993433484724132335358417040025455,30993433484731068329155527873439606,3477198975971043191,2119583066776778653395011479422,2505820363165887938671947786114,92816327200402456211434846238802585491787050559373,2535602259293131100622416816019,302259497341767508787406740,295005647204103766481151893,10883950701363363766100938314071821671302309787,3080137484862277652027089299357,84413118002228051727808036518541371297,297430878405763610013018046,51026266420399085999131308061654775281435612994791407843420117,2535596211563971223359645951959,127330170278488828587918921727574797727527738408734011288188194261605794604425501511395327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6862206866824541436642131287853447310065751401104728192616908578364971101243820948705076325119013133441336976143724753994744280499916907174315639140239412482268330085533305682222756746674526893964558159603781163258821082620694183800527207740330508703007013389073993339763532528437885546753201863615552522251080200266706627336235005766746357861808408613570882311620711866871182653649322432867162576270464741650882789576212662070118047657707302753401018899923874635231389587970431362903870051399519919914551185387054037181140153361570595037767825657047822697481314192140875471946997189942174459820342674295134946625435781127491060371591604239814839019160956971041372149104689906054526909240602789720363840016668736116426823372941538066949898128899303876587358359103678322612040777471623906020369042838438745695105992678577180124819282303218124534627351857556160061244245993399870858256466854943783812511456192327767746144373841592021135339491247460601575204615185654109447457799153645315283021747303672466572000715774339189786687838250219110948763443895426875670989363844386193217703787060576111181062521929031832896926801101439673697172722637136422660364900864160431212745528938539027967083475682614775272937379737112423970920421664625281295304223484121816817356239473900651714025944198480542941785433033844113512650194766009421179546406739905334700989917074336597321016012473328800600420266381345018489610234121303011990094788059376410492234086850369443934748458848000609459728433381836946239384402558706458965135084359006809241328570863516567601106853287530299799564306604595284953474862572066674009382945855955221551612969418006901796398283309832842253440716697854472853487545903523521513558789932500856272565042309932294772174561562407251052897528928183841460880663029199757905041972110402589727818345462443263402490613839820742014863309936605158953915831367933293631413532190574341492575749026432078221202508073848025076877746795233483806955071705678026280897455332652725500450234271986911888224498709930985823697738031010842822182489254926297311348872592005693805934082948196474174463279660571908430621554604367976787395892683171698808336380811302077780745787151952564056469297035220555680161638161591176885033471816951674962219729261312285590567901094998890676144653031439369176264945343615579994775085724026371097340275836343866253854179407823608261695100790789226313681168148922259130535391883041589559854915659074842987483467931495344702698692163719683992494175012411715415732025784766113260161861622747450539790465879542126747608201665218355553249014431081288154602723643566946077752011956416754131578462281944399179564450479425855022665921839817621233850000980664317738654920784534341775745938982488322169712516972108314692414189644371788747120513100824133943973766170681459094611006539788557779713555132834236561148557670315057707417056178244382353584375950654572115756844881061)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6228798283457196873472418810658698407982035487089908131967,3070293205454462146271476525219,253898044807969181620760603019122354347,6228798283457196873471089338907566782716325265493296294361,2505892907718823536585947916762,8478213115083657086408160435117632813390163093915824556632658123399584734453792602197868753594879]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11884376505063656458413266874290737764114892216214811944418277260959391793932748946012147614024100156266513048161956594028091681573446256345569498706924488591721004029692511827774586015386620807078461962467823357645184530183094822348433016626721553469762546871328372097197941623333701758309564296355265878939881825033526149390166703378085881848679884769439103620426305275945879858288841433533754563859802639276427243355983225778609718640529374101279027928908934698549911229586228003890741596743222632803440414648111507350307851805980531377798215115744580137406570411034989081145102273579492446210134836170625644559767418035576462914052064855604251851972281579235850259188048359068708855647194385382937214133115821303230081312645175356991464595051652726061035006599368386371414441092934302791994591218489265356082890591058678804542537655740383160746429578617093102710182221758359248292671012993540370779263264944705748667761462805251828647136074972635309647477827057836061833808678212911562739127989775212169699213475647450799536637241733150769576962149290914685772379969831625037293706390116649694328785339356672751887316499689090070104178439801394297560027950335821005905558425478918720320463743804522997666219581592334849185451924856017438511677035262759148414270826166382167213122180003901710159647372167661619998785397767277860554747221391135064739960789278244661505557735813073237495662895581732236759433111166186194867036876410620317612337368450157013367398154080086488695722509870516583948185805371217011752789353024576074484907783299212108147073077033589243250332906920811888845477606110660427226882325174816644677596127155055813755007293325389730516416642889737767472150231785477451230281501454624761873366943403859129239067384324709974492366771201835617775972712863999656357137094124546223628210302642897183702721174018828827041791144400179815254424351646692116459134037646427964037990085343029253646681031856829287059018355396839009365640003187237323218715747754481755285899166398553540099895728819117420805668686936913604976407488709991982839068449214689572135222197682097620807819778802422163315736087077189188291728235602903944014122304362319469842742804785622280132702206576212005477897973130583871156127437054477451618292530350199329079927087364496821395996919229400682563758602617398376200131122948213787214455260865928991657236075550386072291119345360465058478135349655680818444621355566038737819437681973114102047122973051722328357146370627892673931570506674125628109766933200967155217853543508700277117262099142674981775431883393497243970568551862345616318241096963226976513234353941749761391902970016397605517874452597415103637365262519671083912794941455188973888464091274077481717142784318277442718982158685693)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696982703006201152764478089066827624720943,295005647204031198442171012,3179184782133857213492353772165,92816327265757275722490047471240174911538827504262,393664624536199,25151356629110853607109273890433672,3525852721765523720893554043529,3525928884092159442530753194634,295005647204031198442171019,3855202235630463640,170161874024157863711621393336489618074,265991427100934532141820571,3070196483124643542324197960348,89161324145568675972265318134449268589063557753503,108808341820198209905568418,308310620360366529175759523,170161874024153026237221331964535843539,459410703171527897864088400,1388518230740618571661052367214966217616217,459410703171552091414866779,459410703171527889273858909,736405378224553104761106317734343691931598065889061844,4594197249559833557,757358197607829913542157688778462138156528480096758749,1239283607463094534690206636869300285085302696801905663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1978712504768110875380543508255856340506846604483472747236050427660204185351475473058044709872370247933732676693292229891164883534487743908131161281446194656847802816762759880990516381491432764892398525423850511409050122734994703033058385502424882491376810317091720756137266696525622952264840006504483505897096126421731738722447213353616701923028659290711294637928878797070778013953311609597257668845181136446483720992411237377748858072786393090226546590575019162944869655490303551838582082091755845665089657705474519642078954245611898803221280328954237403631087905094034301303487767694262235329493573000409645192593523509033269477127274637990248161152419329524272202839344548800098583065760682395216481638568695406306957254615007245068898023336088937403132285779986319501279419911336870781924129097769464406438713508881250884786282092950345060628564321560856594853993961195891017439974117744665506837165784781287206163706220152842593128296488032637815812847371960632713281869068171897711600420188848509417713097440795086069037450439636778155383113244604809835755864074751274228620852058582498274946698468269421767280097175036957923062899901471211335880739460610015486699558702941200026134847049319384783721157606577319707585065658873121187760387068321779341209004112121724949010713988065370117113086332408922295856899960971479029874368153666440175607701887961577274083771324886727590945702432704958829269471661559942392083971684706578039935460640351521500034850560120025748355179388815795927706558368231948151794719293770637592362911923953833960219811687422101212701438303237930279136476242660474412583309893387984873857245196727994856772684803761333674691630507100191040589981953597261663422201631993245279905413163510672520180978870273676758323157589262986168098558479755192901816590783776673783856848290921702251857329797488608654458657012464687883604180244600214154930991149518891188574845725293619681139800341435056221727976257208760658212238641779119209556302660942063202553601095920195701751415038577410770680818055211440237702021934172453021419931877295556475556946050595681126812010781918400860068878783339399480224083752754196007716202591095563747029668808114783322380497223018917573166681680102918245322137330254600076904550292346065965801722200949969858528347166681285430077712462065514521043944753799575160971303806037440700331421375449606147134023237577571545567934202357780155738629623365367045683115781354507228693508811141469171170369447759695627326276220553086124656479320247533456363812781886199689035363973066331242421504536030695019225846616755890322523963153844003085278813834399068367129087487030535336826306477007279204194530148355532046339550068203281734946270510402227265401981659335205019972352762163102203613311341315019690471648236855177970280772015578457997894477600619843350178298267205022778877)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [113023102109,642528218566996242961017271830360450477217,3387117599499919468162947460262,4594091680337702056,108189101257,1328607263349970425020366060169526168661238,2535602259293131225981238652151,295005647204103766481153281,291385511419774558112591106,170161711646019445847478137870106504454,1393964742615557007960996494420223915994379,766340221607830099074268491983114377874826180414156053,3279003203606326551,93547390327539896314125813884443561730573563866400,307100218765186205999901985,29518267666326742805795,2466271564641623431907956600101,401546906197837110451552655380407870321956070625895247985224068498,3477132980844899731,2525695109101813856376252476821,20771653708129330138457019615194518,20771713137713992640713695520763289,170161873954822339850827792395515407774,3119751561396466806824579050911,70000534768745690086172619624121266129404172065052091035023138384768758893164771128869458575274945981,20771713123201273769947311000169921,4053716906638192073,2525695111463248951900774837708,190100293683600364851111315795809742286,1393966071437904609267349888834054372470229,20771713129250330969517005964520920,20771713129250773691374776335936988,1393966071437904593549247964258858303401443,93547434896361188414329683344666976076901511900655,15543040979536731096121846319150437251915238926605614373422707561973839125067347701247]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3882363552428050919221284788560467815875084108729887387093648424650831855477718652299302115570220091425453600291671779342995299796458199649972798319336578830577282786542086387412071176527804081731444802655539389473336684626276509335862700084765810102835804684415257942202891580509947022459933275497531420046116913899918988292030703045089587163685644704641493775875845712861086044204515660573837519344335636550550805720956430976591802791762505611785071273246394762576632876635345588151878459411188954235055979739824621373912530096027728924054730077367742875257668909167216022999762834668474132737512587520649444994913179631455892047175707077406875333332080579328294916691626563106828296364470666104950706274189401155897405657057401586100157428917136051521924191867637756727814695544677081563949816441360069304517197166855670385567733661522645479051100031514268750697450448077674427448735707339876946297728583861168807040969206676410380419148661107501173065317637945315581703792802087921191011679985369411872202960243800967144661554145681530186973285895372448631687833859793041139342374574798310449794007342357540341254582845802215501503496419315045306331362652947477316451150754172901394732878826993712940559211235384620099400873246462651568290578412428474313855224306656634323526260316148670077576768542487034288919530739013913056548313482129163872932627777719051051898114829316362919317855520328383682789222188475492755970414641484451754502835930311320692459744536997438925610881760624535621752275195869202689052773748493463893412981318160024932907948752356498899414518770466489358701466899643144267539190966076018947293475753038456353127009828384961226289716542923428479175223327493406694754709795732718631037641619421978227048495842379363959438345235576662589216480267000592611668184524304747561214223212282645141852027068025297684259946120763291870909246120792142263292649592018066130955414870589300272443605411980695959501385645756666142711520711594535961208267610323514312236065422983199474240974020112395148413702817840940474332784212491777265791043832251658457001681199112883921358723791948597808897520195461303911367624664402749532116499247049330418512510647592043957258667586457295837931756204639651678114410922879953397020332082634454021650448740983332186332485012072192988141445110283568644558079842198798416622636616598907976606874005843866550270946865075400584133397352434486828650453500928186891267040945064795310167521810951667007575854908091843435366512217843105902724563716371404927236069139492425402977080337922850158298294884874451681963680388136821507822936077665169644606952003413391554764485111874606865873996008362742419023401204783536907008926971781582944542865848907515349797733841771761009890674057307506860815230717052599150149309311569246253774737427293001309669416755273658996830462929704660592797375457843562158792235138853313721134425516424858048492)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [170161874024153027712726600303073144360,1252323525821113308850080198654436314689065,2466271564641623431907956600362,84413118002231678505266880406065491499,33207742636835680071217,305892768721132872779902514,5983515176144661253224863996764360587666817358690830397164,1377623212499354288496790840865135268474605,4522025277860916977,299847991904976554378931954,298640688876356875850493683,27585275527174011430884148840640244,543186126319350,30507022008324760902212503461441271,3440877671008907002,3793203037191682791817545264891,302259202013680962824384253,102820982526,2476109802223038812074905939713,4467971070034226946,2416686262338793955978072698627,206051029296172733480382612589713796882,3070399609965988300788579675933,2079970006076016589180923606240715857342253,2476109802223759500195002756912,1687964715001827585640003143300299516522297,46773628239753619989043458146156486531266333028167,57850286539813209780040,696981374102832854185859927442766586457932,49620195625686156927935405250128018447486796246604902584528732,4449840131882397536,309520579395704286870810467,295010370147111160102137700,4558164037853523813,2446464529325719640744632397671,27747505077726246326192145067978600,305885979634665433395212141,305885979634665430170152814,15253827989351897377057006026469234,628651445099833429554592931852643663740658596873168371871343423353,11330123518952105526889545857001233522773077883,1023772402453191560001810512641362027468519193067401091,3188933404174856068,2505820363166608585003618938757,2446402868057864746144074936200,298632423996296139078610826,298633162604781393517588363,3260986605534588812,49620195547856081224080883531686987862908606663533618779631510,3329954960299424508266875865293071035115591845251890138403144681271217,2565253571358393237405417877428,38872361070713936705207913507909768136058534299449815845155493769277845446,46408074408124424391568101048736890941339315449825,2446464523275061466179434590178,272502124987514570634266953187492835302,1125518863819845043974736891522932006883052102156693483,2416739461273719685723133980653,70713611498411892501747859647208628282344286688504778779602943]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 272641815530870730954412918589230946118796426908034642135564569281202158535266507337476786585968005657851294339267137257461324222503369194042600806468826281371390638224320806835843788034612503697378278078449281853203840169668650965154128282363095242864971331703601878430679248170064031580577948938901457839110276536968454243685735620151203145761661428594485786445925845222309663292417450923964996570515212537892422965144515225813467225560371439902246210603194543831436216564559709925095599228322090511843107986626954294022424493928525317770924713645270680145375312351882360649630217560232026556388805314120194149351947701016221963835511427008046923681895794636246703768979542794156857313012665266304826806170050660886739016602517589461074840021263118791464092720913920990772127158238336653608162252667741452313874405204723872598590391505309216839699613487069964126886048606893706191354915804964515790149065422402275980266150197851953299871675791844798695314477773820044909573150760878667176389751866941297569791135599600890462110335258738380897402075478903233450003610484003792260300759910126325968928754741699417576297540676646776840348585643563313518847447871450279575291819628106330601170234666059583685343599970771179193285761563026800684437056270668046658648475010676449096052179792954413578009100222890005473668850910534681985181178275927397853495638285776927457780520020198033101822096408172182205010139242705144324813426476494330896002123552553258747944027942153434183109450929663256519762198368098625024842789082652953318494104925889845897717916987481292605991234864662298367464484571590076795660183283099361396304158169000222588235401660701173108808681657089615476197335287652262411052938230994307589894509764052189809166496839551428377962961919128290723006468638771465694719264922769026063171902398172222357767917465661426363981161800951744200164648830459599685999607153059535138275549289139340594202246252018241140616413478155182544205755099955943779231342098099778418540787777914598080622850649354452604172988359177554188289869763721095879576598669862028541749008991621280197310698612005861326330636101954705921240895011432725062684726010183619428361759395282294808370996023343440653943469099412926085773959422033404746001072073595538246266202124894050668052952775829953346340823321354502225544549562744577383752789253924800814526846647648403039181531610154626020058889411292646123814779155643400112482937299956782444646715131910405747299043307539503008408245823822869019522921109546873717215693433087921509548488490890861287297830232336759192563603286227406775020972753468248288158099455110507087616414253147803761986676811820508585621406003700477402415501087240521607812373422424615827356509004742656121763207193716867499586907826165609519545051095888623604974323363063847100273597171663280274864801288138150437038308822374467060281485802760822164040508267306729592149942249467272739959969158906713739086316265542141)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [9367720326530410720085438020347851903708923891027580760091,49620195625687621195191851722037094281729309820245299707130189,67813017037421117938378164855208428416531297623088373331856239382350876666650535255303544503373017568,26947329757703735762028428842882860012663628168333266091109780944638947839]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 10634107567664091376085834342028465439045534544012653439518014896829158023768388258107807386188682045715790400015312172460713127609000446182487272000149548810483253958026742946772347357145938703866207540480575193199183795715448952337633664626881408101844110766251453273560662269979495466889229464007365980289209833261739578653718274891639975817714717165099564000287157906318434355052951202525945296177833046445220339574238480613679646651185160877496958628223834907372789334116949235877824947054027034128514719817177458456964000053503246567800722831054812848983025900831477080270213652626798846618089801341634819397538101361654275503025555133062879975652181622457405155223398134410167222291941152854205852730716650311715611179146420155453167235957635141366255480953715691000398796961839498593720648567754845890022124030077845709672957943856979107025297149563110217941585911355385653241456170350540783712613752203162901626648630910147631966903887939781329149565319481089452803046702468918728689949704784361512114214159337949343535965475127540053247689631042496133756718615430539445766486316176926314930281209541508471180899634816763636349308151455339156166891496066556363214663598440931330866655129823648634786269009354213834355743068353106696966480826392688781995976648388019291220428139117371820792997336622612396834405200200450058175059277077695760119917662853676990059133464543003275492366440692646484659146407073593345390786753096929545780802718989490903239772638263940149380466703834716689435472332977913146248325732486764837830969640180706415292552824203177865542832886107683273497430313133312405232545815956610273436930002108263052514275125782105343357873985133569154881592255729096665573760123067914100595541660812883919796381240703731856886353965320245888375138120481285495559617203210055499670975829998121874610737607038574121860818371728599888103454203955906060061855766012292167812885550473216324797689286779407541617527138113670934920772509255031812912169389163201462913616220184578364092418881993098851742570085126316671251204543949776151856009734698866060884136289562022023682015838953315462075771887250686774118333717287820694779164215254455729901835646449152313754055252422892642464712420723309247589299624170715800744457453884049158777766817646620775450784110549885000098664609849431211243988025029797188741068628494319246797796251236621819645648588357248934988622378384797338772875767770629425843832692383385104661935228365791514263843624474212890952220009887447132735981962598466679834445009082659780106859943059206316466461079708690857130491991832703903456800184657576440670010070397792058761951340479847661836656714877850425833147261692521488812808026544206656116011908227836784672956)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6057152787069660968324938418757139794793891993429377692319,51227207313542384426139644191331150611504300350694726285800160,15879519097590296128521360555702418330753315613,93181881064726010073611766569117683844752595727148,419653282312539213218935954326349044339426907559382849205121725290,51227207313542384693868366631793315095188390662990927068279807]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4776472779077796200020897233533385829276583099495703288486334195094962236028062958322775237969946028622384574867886558681592855136122800160465984425838219432897358748401938589043547144976673519427599661754427790039534936264151937709453177450743063293904167988707283102918613205263248567544486184223212765186385390179358732146693703964268826395688789067787633700686101107852434875612144164419496518952277872121597306520909267117082587374121382628024044041598113107777234375099924761751185549689104779687287040451636539262822773741013865774412064648938821400449168968403707472194240041563061658533250214580501732417360775103950039133463600548573591747969786609004332375504347428492476101439076623662424155221637406556951699969144505027116463511327578871068826324845053753022380110973490901014451623441827393966065594334815446820391917686277086260979790257472383375958259561311767894998304913545765714350608487439303313916039289055884528172401490875290530835939888400611890693231093658875591777861667254108639393696498166912073270948472405663006049974955165045329444786447844890886008001371881467542856567378347314468269044678385487809275011225212016729901669569920043635174580693637675112950412728628985104104424440088872185881869460713603534531480514522288823398160761658519832125872092187677130628426638867612070502985860220081125359945567121134053426378606440736825173557567002842573946688763931430183808530952902639211378366050621662373325988200061403288192982912586311159159772545930143019113503565182171131516701984918657607186507941137416496389864790487449517172484789467016643860634751973076326684871380715909473336661537701531186496351974199772109575830322515975515421544940272686735791460389740999885337160933939255768452593164175798040401366622631696501016629127344663839768806576934007498193833112311494506710868146601764368819205048641308699079794012062888911282533772754926500788433444048366873575669702945463337088341703416008764430196327978062491250808362994140405941210385246844221804981334606908499606345076963214631762433905898027980258941893092452730663785878813178768416796569748888874511954174752068268754527359775553755543340984920985941180811679117318350376888826166561658525454995713141741327414235885454893695631484225218929319127221388210555738865489189950648053456256156977873031113775877030394320112105040335270191248050130576047881003489361043061056147872363419742609794831846258771766691476381285091957298938414424114111827903723641942911298495512746241832685976544550883195502231966196121634219660969764653989805554414982203269830328968510710959614582396060857678138488973084769961764488633295440504941616545044802169902448195345618666118949579086884574848698007400388266364256756067284329375974797614300868)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [302259202175821545871094877,2476113429001218344082526876770,20041437374668122488901878851187981,2080011867345974157466462842796447872038165,302259202175759942882899315,302259201455140027139863924,85080896432399607639446655659763578230,4594214796112213452,1344958098062232793546329804701099034031576,1328621885507179092219458446654649358235098,249905248999749881418699834699969443291,30507190368170103677868103079572960,1099346371967148564908167902691,1227283948269800053292459452204080452702866497793865204,114741705656808581752764157055650083207239662286326,18287275372409204407965951959859107789603943930,1227238275897558659603018675672374896358627231634011643,4053725705953752572,170160738060645490739233223495849358847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 12635351504837521447488842193703123021201691969609839959729284238042239146902505947798178821373763680343871243159802453150765924585170127476137725799802772584773746101140939029943347624740310107082204328521170970331781167308055347309229550339366596879422574587442890808208438199914027104132121553809547575337708785303313815688456561989901414173896124065037260383409559672770915593128698459365167388081020389563951003057991219123614935936638635734658751001254484046435100038989305954279078218603008492501312244832949845635651473194425026699301515047787111179119658977652630293038470043564327720148387414164067658769323419000375426149075251201047168446395165342945301602776582755067707385990274294301230313080374378861898590779892938904563724424506227139345336655149408943037822344275250580321918893447268665985636922160612403507748627748490567577364921381108143918377347511747675094289454292872646400289035879629507606057883501411880246075136910057818803088491708416273080700281867252052599396121090994225027600867198551819069981585163822887741617760450246471798498514485117904701680252109698568239409840620210309517080435751732460889376284956532668150664782793824949786878583049416394820780819411963918840498775555764401183220781027201666571552818398673264608505808514276361319374246533563012797911661605201912934371814290063279941374292200767322981069529270173622242631048042341320920300804390889222351990778548357385817045028213558743858361708038003645209324092899961479136093194185953685023249731107983329877355193849948690132925196339006445430492620399572667825231687869258586949500847193297316518561720790394549521933983106867502421203356714881725175703571537627917199120746968902311628394995476484437914813946529552407972588528348369707868648298891494722532072701453514766316067819922764536342963259210901937196565118901381229788331833762628825000314362253202718733535170807385725538808632815341640026173345231413514179449995630289244781991572122105434381963051159225564448442067556574272668542324458156375782791797919036577810882054445040119293815712713350374425108800353646684612649779177272616749755409923750513942392228231490117859941664357015525969681887785938994861961671281859252571094263891378381668948320336820342016625390559333954961958024905898033876529885487909503458978356690732539935645111476202914493474736892188342725839002456508331321980653221055373603240180689476677101384984116778683887290774304950757074414644956340630855065677711639731714651529225750761905764152546529730775802531711816360413533508677623496440850037336441705942499229727824980061622045890621032548031016523162170240031225165504494368126984732968443930634979873972875864080110103727123586455349535110945919004997126068311831539836380534111133292133066982593209842330073480767787110978379728378916606799164162560209576766063182692935370913602919983720357040766973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [27499887400576115167018974475707173777225787164911195499655366629101811259,56965455423790133950030,6106201633343279018491597246585695306679529679369024714548,3783299521305176830842949809973,93547390311206340835721154662520699465551355721568,25962752021863695313052503131993953,92450996457930233825391968989312878553156039882607,11017896735337477802383562106609697164631095238,2828601454054291399,164176696535876692445905582474491049933,2079962943547005683051002443726,23192440563045154896805203274163326488801898124105402240377990443674863503744848246758,618759333748405144319687072947355731613641440747584308966499170284,3070273862641348312204681230317,206051029850854503857680303539845019637,2535592580064181927611676506102,93181747276580398513287262631336354018343133263869,6057152791088879673969038880015054695274770400383421265919]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 65298067657612975921076037109903520290479509221743552755917894393999127720223840211824915025444454454798837726982198601345378067154750653093364211568224747297554469613674321896948303976613601515892033473974327053422837939659265177677919831233370730637602922068553176841333806399030051346436575661429952536925988173657504491602315646169215540285730854259926877671515181106981499683369180720019765793711711728797182857889395843967887841959341538392422287126450602319550413841279380230887670801464058756827833151213239329019621003934531071734261801811162806114087241082452762025155091038799926160259990773867277639632142462832188529019913427606436449007260722023115726414308401920912099580108842648009292579471114222418097579050391373901492477585910896057581534280849326475696596498894120336091240944545453577086027518015121835359173583249105178093962826909077544972930579022538320223719498373819707708872548381993961003440082085791953372432111277936327719915363841972815549857362455969456442761715749865379045306493404181947790147162275935593708278048892834289407234268282198703789633249145191078747237354812356447213146422637960427249268209816358931544917323184652108363681265610475643926777511859557432400212346208371360559502494857758178540568104481927519297435483420158303088102455975478514361246300773279705141407626981197043626663438408682651116251545908983502525826414756388448516212732378574457972351749445221111571473384496905372095632956090438566769129019563366049973309145249910697002198145083518654255492526695434980175332334971187648789325749883455731352690387241142039990123155446301500746440279546780680090228845127889172125255562620390932961964277347541798276963939393110983555322921302777949646149734046940455977607432658599594023948856364900321998881077281514660656488736316512691760723442403104044308195380218129033916421320840860083918510024855802374597770217931180690829651066761198617072446781314015186916851159292480804427398585647779979239284469246597072691668792872763900657278891360529888289900601251793401583958967697232131507055376497032507256506876678293746578023349590418316196248858079375291174150329255392690228261761938705603351401776152631933452554024240534458917697060501248353362580064644140744646474008717113151637289527375372984403132877653907923130336033876444566542056432718390286770499208234213664977437998084571153643549726374534798185810674306646734035221209749449279037723376393646597889175982454230468548152159214711079809115448771821152788311502388187333982543476123366109948323382700865759583836515321238515546288327067810732708470869684309743396233145148337684945023626923157918894714809490844616321408115874426887527403073063398867864961904143220562924422961969180856362263392989023546463782683164387593590503939444475786995703128)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19554600181094710698279706120960349,158196387578636864997517566537238755681,30019224103154753232419264168442211,302259201454988289433876836,113023039845,696982703574187865551030903098822479788391,19554580369218378979874963997866346,3070233963514508496958359452011,33207742581858219571565,25151356648454109460826506562877806,305885978913983914126850415,115708246384,2535607091896960290760428534130,208698693768209177803554119303692466547,35569520432581857261941,4630195248981490038,302267467199971058545211767,103894137208,164179455270431605016345757121585756537,4594091676043065722,2535592586705838553247386483072,2495990594116372502409727785345,2416724951358573955940830984578,295012731618618168333973891,254557546984997085940683361704951363979,751371156016699398546958232914659551640449096270887350,3333066162691520952,3369077396246772153,1852165043830226914493979343292,91720111693215521075389241896245342011187906099668,3733781919438559667073521170901,30992789678531565876379086517942743,302259497341694941020895705,5527212010454069030838465567650218524577029657575836980589630612978170,82361411089041281684267489686368469343365750626303816365849087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 173830886945163422513448979835510053708802835485834216261201867299976239263907870604289696737465975977608783491083770262263992160235508847015208650411600267003332636169926787324010717616722571101397082472103913558959129235795811345711137987704985885924773445216293394760695991621903798486148021762319846486559953692342865586131473830197580067816982708559326456200822233617176988564714401121198087009618011377201439960588972541222965885696406622874603381159459552914785876655058070651768916962675428426200946371322847180871975648688118886525967395024960264350423362751228779206262472003708343685994388020736474480270878031622695628185564734864059742612134634452518113749714210118442082203422171515833099280426784264430682728710429804630359384623571563498975079531056326039936053409184035094978791572312758583805802736715943713086397694342621814727583866037643795741777008570659152253344484963947973335474465618065362447526264297938095717024119516332646445882338647446196677809923916951116036442410635215635914839158230271294612161581487039748521473562874466329996136020542752817191711047063857240014845243199691332473906697363826542871483307596283932783515669977044189555213518704916677198222212554497621987362148632629315644547050473039788902829623437473341528842994271926458754731181875311495011168170975694609501352563698405484181224880927904703569545305938354135979640869320933894068666156133359837026743597421983914611212398782403746097815579629292268816058537455417639806040217424001901746694999975979608041064302949907216162065446094553538695825434949205458649371877956956528871577355882926287270420214189756697272818413662297953393474755527189597534750107080496459905983555296305621088355110172766948059128808303770215458185903031949474152592611521470230816146394233329240169573868789263260542123524547325437286681623063608931581755294854323201599737131984214252575612003930684426443527899737783907535397489132447325079993960492246550077716178020313727166232566658639941301020464346417537689147790670981048327893115897544804946463802483371186625855258143777205734104693554843672773681198459809404937826013339160500975497702269910518769841327090011547557863857285498828055838773576993428621635474807652084188903288405858472584014308400646512921634474876874446260887793006233431262635565654670672420142025760313659702312103413409203290831544151797531967798985646121817238529160991028406453007180604839660112205366761339018244819556957453555538984103574212803909300195440342074698517759844480710761762418965573782040900979128364439540038709919499778552407534469807538535255293436569920653301528512670423052868891753381392099705567392383101745544050977632605883210378662182665444264189650609056013973343941790980837875062270470156024502145737607017163725747949132631422332768167814263712907586301650053139387223586845232028793950648393385631159805)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [674708497369881473491023628863552065928984606857882541754686519830,99601332772,295010370038993982719670823,463037332984372599205935657,2535573237251068093545686415914,2387020432536822460557791509035,2387020432536786422964679522914,2416686261896054156378572962403,1328601944653085722633956248615506171279981,2079965362431716623632615193200,89161324178250406489609883944443986791916949617279,93547211888893918852326495398955920958494042110592,766338759793895207818163932021754143583933142695557761,766340952314025483427975786281496206310915179788778114,766340952314025494061799752560823189541371662031534723,766340952046383873938383898490575103076821391968713348,766340952314025494062124350366822646924784995090184837,89161502595101695495829985930625418650190512798342,93547211888903223610615714358123636584889721961095,93547211888903223610556266639279610999494014810760,730416875890124948434272526354622081959457567747750537,730416875890124953751833665443846198424758511226206858,730414683593040239093480299467224501021036819380058763,730416875890124953751833665455938703247861775854353036,89161502595101030476065047061018155416625580227213,730416875845496235447857604994473575445566303278873230,11151701211846222779365668369887901518444509839,89161502595101695495829973835759412305491062045328,89161324145565352577390870722833610355933560322705,89161324145565352577390870713684025295373622721170,766338759793857096192825397998602425582813417640442515,766338759793818979249195478912332173994935285487385236,6253327191578136832137530462358006591660467065156579244713,49016956322977066726083132277181030115696708624321528325880702,308304569161698425573063553,1911606726310250776808783690631,30506655646990759575740054005922696,49016956322977066726083132277181030115696709489012656781015988,51227133675931459694365628013232612280360515435194715489582020,14814636496636965406130241096293473860720039664327842882919564049580420799090261900249,102809262257543797358950097233998064256776446625346209266233169063631769723051029107264109734693583844,75733233158877711506268739539181513940705201946513028246649845,11630828270123040432472559545977962809126617703627145663487417169289872452391596963242546306132231481540553062549852591099094253693713407]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 19156300936651088161600263764749984325214011067277328088447158963316310629438386308814849451220611916361448908893970041325127398679806060557083210719561347836295252325044602631696460859800652754504065095708417821163090578515476588869733536435641953015608266682321392630455956078702833562125316122256474682566504149088149383718980330840592757669973099369440524903433722533195057901614678935207922060822603794831593247749463899557361896421631971597802413212921245795730537617565132611800029137991473351805406868742553243289513568149636677429194655407735869267595302489482555681182886762065882822878249991619702612808452666297824253997874656547633475844313424395648049967628266255658472931051798809429135659352913483238335184957743283955760880551826393060938625628559337165162177975047473423799044224279734378932306805843074859385629953309790659597824930662819702598064037629098123393462599965789825165387537285048470803420767737531767533325765120182701483918563624253400210592189003768221703249660971523580223301138293687726020396216009242701527147199616949279140508913691004647361279751807461628842927637763680409023495317961873019329273291611792935982628878240649373362301135190022812309623933728093248403477532123475559535996943876707077723716358078238244155440943519986269715645402086888943570866109066928035370039297374288008049822826840600550236471766780611356586699078111867639703028621844303367601267656326940765066822290783018186235756781433948025110651262098045140831185544910593196044026386455252426929079471786549816057517292321715759986142045965607292166394185141450210538126210240882209356749366547628626776169228333321559067028117724427001756047991439353925409278168928067603072338643568692696251972083035766213152229860188703709528140884745000341970307120637785939340859968783835691157484823138682067561769425241310702578724906043672289062925730165082534124805188801509312367071026808517366315353051042928370121808384776905792128248601721947848852561347167530020341731442236913791047985756504139035657958365321983731801140780559394390655490420295577478540014306804393092176286277329139219791308030195462648950863643069477903128322721184047335734356916786744451345732300075811483265959104070763109687851222800339081776042417981633360864781662845360087377590268210039341103913907155847385692339744323201173801685257212444082014481696616826841308223674061208745533459988522249194485612837186154049937341352772599226818916044830218738877868504529624784429156173958752296068926524279230567611642451005846410691981606753883149532254896560575803379683533033121003497535114462302260667346602838266124068548119486376891748898887409303577197622368902986143644500210636852312347231006443120258875414042262072241014426127151042182743796453670611180806426276598713281952053218885292222489996721340814269296664511333116574156830857387761098134412844146693188220729233829008750400469421285492198685817578459176)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2831105752960087872718852084888850837326496034973606315260805538100963001481706533,401551526586129948441763440761809671336498138087094219282104433867,4107768897994931404,730416875622445222001699855593352141762549910200007981,1355845140690974540594698501302446861040944,45278812949853064898054551599448098489164820890647557008384247710931107132,1911606726310196729210108230973,1862194608564346372147537093860866489564485,730409567400471370310830060777095203586254533435473224,6155232501684810126537429489042280517307904970957435845963,2476113429001218337484919389516,309517775202462680950521165,628634168823997543571500706536858259749206870255917943981444414811,85080896392779479539679114294409543004,930964861716604038857955690853200933696801213044997490,3793310636164907470035940556150,5983575047291903621135021387504197261773662364669964074361,309520579305700488205843836,4341982467162586493,2720497454436793729,930964861716930720564104907504117656496488217524845961,160191365525838453668683377124073618832,11419293828651806142326854143336187789579140501,315252728834482083282345318334225611885454808459271337123290372576254576521155757900846497386681329675091486150901247]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3307469395686319125125327679650238990872092873701097765755769185927821075950598468925749001125669012114881644501940405456474980360805205015408620383401724976275281842740409536083556174322342112506219534760002850566534832584005585190612442914458016193348588110077094548665946210900846225195371780546322465600765070897834502257786928250582425238783733923956135939619392557101692064046412077154229799204933854707455160463961296251931437904008067596705326627679926446254509253653198753660180247793688877672144412757461403972351356818331363337732138113423292270913935932863972941450075135376046679954750170061499404789744851034793261734946723164869697422813199372011132871168697510961555570479009827183460289838562669496358074534396983243339316805421622950130382902775428944171598310965273781710613959680841939120521591043281004224208316798493149702409005407909762599050953015472495998106850701069621987650616507608102673619240514103247126679276049062775356755373476533352735787422241141051934730397441532012455563223258922121194250943992144021048570459424784847418282950859232060805849854861256307861449471086315770578557923330027270648046648173492220725420719509623467885610208698931527843733711332997984509242600955913699075229075592550634113482335530429322843051156535393566386413981298975942545250275908592247663961855234326679623051317674348409951280056664626438158876302254030988855406269993990562886522263702796386898838214982826136193141665704772064642336306788162361657036452189882077007645772577816275814174487824829178155362656150550554795580434389285464183950626443533442673407495483495949432763934147524213875775178578332270036129995460220117741953022143141433114323107560327799262804762998894278745661992075654934127250124649089552227705530056089150819933249762299511938586229356546609136603912049609684655308609002518974971946847084406235341683374293461307772644127067380018514271364727042378139981972624536993570415225605011871216493822242208775426181229605928060396072712541561487373748522658408002152992224692641126590464908403050496423621082113669742593477036872130488155720702127361939487059675641877006424479135707931144120841830363641718954260427179384485547526872374192911170653533207656580723234132065135640596991196936124468308727457623153109265454731357659470485802569744935395233846310487845780985859758872961209607902657680964895682446079753992357951716369124979937882373152406253419254853063051861375279211819490835097146780270938127232846624541268333030983205570779587317377078252569965423397675957544628570878335478724401479538094566392970531685800083340819321168314085293132442156877753057279919525897873585506436033443161566615323902809516137229120742357260926413772735396949199868992964674948413449692390717332843388148807189239715884269847335793217507517374643004879976091095432)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2386996253282308170458212515430,169496124072522344049376725302693576302,309520579431865049446628976,3723874771756449871246980300407,282921849910817417042247288,11419370053896082270756466032342572712672018043,1125515572809330082807269139698755361525497676468862820,730409567400487704529056263715799382019314788449796060,2525669716936785051346493423581,26947666804765144958243247421120462022095053584092606064907587234789474303]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 81783676198737174580081577962952493255290223950035471682607746017349422410567538623637853127226755048665339563889573514826283019700380082002276851534438276336960510620854113431820166242311130468898615386169310067679020304967187698609272869098202670399550131142955030600975339516592595870433195590722073209221570307671837184679129292385856458493235476848486089093624408815818255904177062244230139778532810571603891713605983735117692955390979086761178788119925082510523582793305713490774214003354354044989960222452280855537508986344095050401546024793982054758244024742782280647197859504061952404514912803346010250619257645925635158586916183751913380149726034637890165043856608654974467499908133209621482874220303127726829494064561805004885067040573098655522698938249286522554809084529751660950287825227679820860733278134624055177838863812622220315759380097211802292999738557464874850029942072609526818931578541143992874340840224444568296896384836881782472940775211613267625694315110482705747668718363099801030275330658492508695672638625808063292099672256408663805914808763065797324889548184271762534056575376530024815564310253550209932026282236302815091992546455389224983222934631246203764389406587366279351983314918135223920528642090906298126494694527030100834413869943184092310567849424042925578663800110362717936340881047161671501979221392008607404433661566799138999328412064719534006423959238518392561677935344854105008015515580713898815241783587035732396691719475011575882620658475208589916187326217549797809367055437926913318197891497108386009224079180128704008870070681757607126929385053499647300394786086018798186822144570328518817859359883973349151115400895910328697190258698974209627852408259917136510750214473205025589559028193918731305692560001446732963894284209203964688140680159985538560231534137013091090009495519726324391451172819187446741807010069266593334076641091581733969362834696875390382441608267506148479573174144807668451011652764596872251949884049313892243080051721718406098113569232772651133044197767166181280539816344043569462706381070616933884060781421661901150985008879110533662431034300019514486511194635115929241889400511945603280205839238880443857108373076847750370554544308988939146587788446815123999178549745699470135869135397992753925116970529247865374672682818447555521248325556556004350548047457592723348235622579050215116492688186375328457383465151329653156907036207433826282998038899016619279036298928915534825358202300485469260573252955546016350200522577698453959979490257982427943874580982237798348214839701949269303635808794365020079081363530868144864539226367395073593775373206123367687116562838874231735624533509434838027646277003586064849928417871304481391963122416014015911345820291647713894041070701612270331245761289447860)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [730416875845496235447857634705034518294692900857856078,89161324145565352658768098357175783670230727672165,89161770204040087988572443957046569860147593494894,1043083779988929108166327634878926377074422094053211827084683190614828744137560165839631434114,769330087110343683708313180621694980842573739139678671,1143478891797708547135288940110960484052492467539001812,19798018802064361204399836962636247,113277127121055538793767369857340445254305074102750,233350430457748097272332768,2476109802223759500190170071521,56520026343598686292492226644774238747929801401647001555766262600636396223628347403583243210303390522042806583807]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14871893225820620770564477616773541794037498500420946582429701373105197399393067552041074681354418853529155841933029645865968133289073975396115227620881247795623352559246476965058413037318493129129755632475197865534121259619237809211926891620247926218758543205371369369153755999929393467153193590716275837900340125591401116353288160317147303542376545888505583874378834874388819707451595786206705428677320182523455600267242030068955802474950099787674691265315926527396945405353909064414538587456299233913418775404597102178693382760932083188060764383602815465045038222502821136702415833145696419610748751112454784062434605084981914214268234474121665613187550369046937799851875118501063455673978829868898482084828292042274943807824093178616007683454054451765080474306756875932548318497748610388467653660588366045754449358439376126317359943447700192036162362796920309634793880112999096579256247082745384848839170972089077081860260766121373850530887411517326728698022304314640862120764497498266179204354764891429009679182727724545511819973666526407432401140946840456417132160356403320447280473807580214567355619527916880276612799694258901022244226892327179882601652389305371306905623811685957793400869194133715262807576825463426447472945901171204590547097121556822654745934885904155531561635796225574464779007675878512540676059262263337243975754690330557533385392550741140570446170649651235292875101646146639295823710288628386066357607788906748377267991730570464636379733765723448460416752775810231803455588958714253389223743345725622963282184354852026740838402316520412934422483573339359995588864770162033543816955563968702081322807762517305807538396188515719808006398469384932233318756613333830533695112610846015723525820847077453460286695625998969372730169389796965824155460226356837671667636900308531902973753834288826824634594237461001935374973833935997956568479190410239695760316501600046142690489721913837809818063263367579419987576048438427816302044878233405823043084849771790009527124137592388030084587691405360449808919455953669830611560563098366189234272711543576613348194178164578468317599782617982389488362676166553448508574758875889973896001592055317455354421133725878169931915160619661523063958493742007323859755171285622968398609508634174418487703929175472767966658466679493557797678568620550252603272045366634156986730885901821936653408934284423447673840723940152160334599198740118991124244613846790362844903387764579085159060618860466725521953004143237243328257205425674379342359365628497477994729221325791904218098028584729916022345968534148639965175579842685387233279976556442795662485961685767552205276972654507120577801181575497766605169624289926708555538737477411361823030470084077778440574388944534706814466379467403039952)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [745384845310268248762477466614345322322588834496135799,295005647204103766481158778,696982703330828645150346840363058431246974,730416875890097725844918752215742844779659223785947775,5983557086166951736496218405132282049387315693183243797121,8608964318364792390842221306572133396935066244,295005647204103766481158790,1328607263349970425020366276362101370798729,3783299521305122776637540647564,139582015476439524382179868482713238517459620774543,6228792289838982212123275616586371151392026930687190647442,150546087851787397230952756506437988884651192107672,730409567400482260011104448581988932368594309189878426,730409567400482260011104448601331745482428375985177244,730409567400471368316420090308594947086861247699632798,766336932381554430855406704719932845249153700914414242,3909388382436475556,3909566512446980774,3909388385120830121,3981454775251780267,3909566506004529836,3332927624226423471,91354736283886784814687610779013826682951014695603,3333000207026242229,3333035391398331063,3332927621542068922,93546988816107718610279138759757427306210765193919,3332804476239758016,3333035376365945538,3333035373681590980,3333000191993856710,3333000189309502152,295005647095979992025809609,295005056800169633320157898,89161324178247082445965679536862405093179337360075,93546988739883139191993181549566178047569662198476,766336932381554434844875940305348770594797486812840653,2535567196016494986795332616912,2972595670350185169,4269788524017238738,3044796200899723988,3044796213784888022,4197788104585790167,4522139652303307480,4522139643713372889,3441027209422127835,4017487967631131358,766339125169250095364699156887908944286126449525408479,4629977527157015266,4305718348078334693,4305896475406320359,4305718350764524266,4017487970317320941,4017487970315485936,4629977519638987507,4629977526082487030,4629977527156228857,309513052259448694551626490,309513052259448690256659195,766339125169337207650630917134555568185628982187541244,748378000529663021569067494437813564844284528466739966,393664624673535,3441027207812301570,3441027207811515141,3441027209423045382,551988661928712,3440890868369670923,3440890868370195213,3440877673156920080,3441027207812039443,229723652836803212342018836,285334240503047353600983829,295010370147111172987044630,766336932649185156627954373662231250589816627554829079,766339125169337210309736143882110453107653398649258776,89161502595101695090062939518659441266437439505177,268414002115584923433714458,309517775202462693835424539,93546988816107719097274895051492589480978997461788,93546988816107718610279182281234993919346021909277,4629964325499454240,4629973128035975971,4629964329795470118,3909460959331107624,3909566512447374122,2900529283440001837,3909388385120895792,3441027206738297650,3441027204590289717,3440890865148445496,3080589700819731258,3188689286016156477,3188794839132422976,3441027209422652227,3729294964137345861,3188794843964326728,4305718350762689353,35272498801250775024458,287750321146750349220463435,287752387290181798282609484,287752387290172995747136333,4305931677227500366,4630226043360199503,4305958048055640912,4305958048057475922,4305958048057803604,4305687561752757079,4305958044297544537,4305896475404485467,4305896471648224093,4305896468962034527,4305958044299379553,4305861303111992162,288968249842247635700237156,4305896475406648166,4305896471646389096,4305953672291435369,309517775202445088764478314,309520136601859309996360555,309520136673969689182356332,309517479982482315373724525,24795432762887904936816,24795432762900789838707,30845982844473566053237,24795396734103233938296,730416875890054164384067333291780761034330248271774585,730416875890097725844918851277542355641603057559421818,194659490793035636012991357,4630107279459369854,2900654627765568384,2900637035579523970,2900637044169458564,2900458905568953223,3333052994590622600,2900529283439936395,2900529274313130894,2900637044170572688,3981536154948092817,3441156977833558930,4017696894975230867,4017688098882208660,3441156982128526229,3188794843964261271,3188920188289827737,3188867411731694491,3188867424616596381,3188920201175384991,3188867424617251745,3441139387257537442,4305962459794523043,3188867424616661924,29517979400753062626214,4269924866682536871,2792555040958530473,2792359320372528044,2792555033442272174,230923574609438721526711219,4197796888599282613,4197796888599610295,3909566512447046585,3765464540254847930,3621327334833537979,4197796886451733437,4089701713528898494,3981659311526527935,3693384928871465921,89161502595097706432420842653436573717887967970242,34536394497730003780549,19311171596151813776082063695725512,34535385497884392080331,214004665090040764055339982,285334240503034159461450703,285334240503047360043434960,309521022117658833593451473,309521907705524752689808338,309520136673969680592421843,309520136673916904034288596,309519841453954130643534805,287759176700890805498823638,3675253993134015447,286549955228785299640730586,3675377153470546907,730409567400482260010617551909257520881913184843088861,89161502595101695089963858376335465488536870732766,3332927624226489312,223676071791196135663322083,4197832090420265956,4630177654647833573,3675377153470022630,262366420385347147490116585,262366420385347147490051052,262366420385294368247563247,3909460959330780145,4017688111767110642,3909335605878342645,3909460952888329207,230914424916282972291711996,4269685155697148926,4486097663291835391]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 28314999053904065675466387303067253878734952551108998406504310698676667139127624265177110672283660600595574776254276434512468636939417201638645888453131482015985698248982020389079558738029029347514122920685038638181092772792846849555575580839416645609233176857490868621578153796678189312153315765864505792342726935281363792805793932324649825204977158357540102387226473088950030721357714936717751316884671538079896048356840611726297787750919749751583584372817437474750596879539792692715558275349802465416951591213034674645529602852512977353820787833210001381871788586403786204741331813209781543589585690349962654260876865989805101675887853388465016228536947557499487651922710467783752569833790839381777406201766293988144376557887725676586984026100390140496767083070290434413292032881741984911440412271520998995076897902998531866947202034984677188564893117703411191473874773707898232118435353277650167512848429234909166648751843647166405930044095044111543913634587785863842378916923357389909042656861216729992855458629104138356577420371712843418659895487884344452538370411053361783677555861443696325478221207936242578822705158565899681332762807090385295075541131580612446492248659261270526732590337193191798299976468201652604593347453736659523780148494293202698393880194403804528901738667922085365495929380239219899573738273864778168236832179421388412277675353264003105080718783622417045366570829393702408065873263044553317243153812292346683656293915098232111372100123325500889220279113155306895787228770168113974590076722404169171817321474837406795155318195955205609842280145069613485973924607130054091230978992064228736960707181283216680890021166128501766560489799061628160107269727079744784024165270856913951029100172176791102665046788729321259568125296430470941846524104865630877628172013414662869776890080910510812734253378490225108017573810091886537854885222964226921320111992660028944071601582882773002424275333610215753223547791748789147264400115022232789850711668619965210940807757802022381999900347869045335679047104606770400365477392938681780037620778442693950927630349972080175999951070173429453949860527984214510136658226458345688459319613838900973635935692091753353897196156194152473325846998626892313110450682733668567552017216538308022681641204688964170261663778615298305861780923585208716351759244015155772965789251643420976417513436654351507975102690003216703502904165755345865162748753875172453990248782272895145481903144841913030254356058176728271303901932716716900055789769846833451537486535555878506242765750967535211372072530120550694636648389583965358086542165760805110669565430184810226719518019285765794381333003663758503892838828957929154268810861450765717921047058337830637818326038725634926630774694329632489267611305441404273865911717549207076864487992334740694325696607937772248544908400119027507758454242955511029336312730212649810636813049172557109216093633843989894379554669108965179019437640227661932563460262781418697215460728463168521280709606152599271970266573274052001092929743801492207813418206342882058812592810123760163073400013407471771854368805660953376708254362232817794402650959560167862969953574883836506745968246302952454006100630907185434140266319447763355822680940693553583938621293647884785112069918531661023953681332812231619915696945110997782702687282198830037293065987661054343225513919460348896465423191978930988911671755256685653106527798250613727385605091101562955416199108046684908570773556012409902162994691292149287087782028770028496106743611074569874826083727126874366048223179746973261)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [4197618765568099329,4197618765568033796,4629973125887443975,4629977527156753418,4629946733313410061,4629977523935003664,4629977523933955091,4629977526083011606,4197618762883679257,10884054152521198918386542985354801521647043613,265991427100947728428844062,295010370147080373776565279,3440890867295929377,230923574609438721527235622,3441027209422914599,3440868874915890218,3440890868370457644,3440877673156396079,4630120480041354288,3441156975148876849,3441027206737773619,551988664091701,552017923556406,551988125058104,4630252431102329913,552017923621946,27302334280351075648571,2900654636355437629,2900637044169393215,3981454775249945665,3981632903649838147,3693261768534934597,265987294922175630145373254,265991426992848141084935239,2792555040958465096,3981393199377564746,3981454772028720205,3981632892912419919,3441126193118004304,4233759698275681362,3080825021809443923,34535385691398438569046,34535385691401659860057,170824216025696089387781407720653669476,2720497445846860902,2720497454437581928,3333000207026308202,3333035391398397036,3008628865952597103,22286315170952791147632,499205662721138,3729418124473877620,4197601170697634935,4197796886451799160,4522135253719860345,4630221644776752250,3981632903652066428,4017696907860132989,3981632896133645439,3981632896135480449,3981632903651673219,4630190855229031556,4017421996933465223,4017666091199186057,4017666099254084747,4017666099252249741,4017666099254412431,4017666091201021073,4017666088514831507,310712679712929322119513240,4629977527155180699,4629973121592476829,4629973128034927776,4629973125888492707,4629973128036500646,3711280565896332456,2756535063924130985,3765464516363568299,3765460118317057197,3765464525222462638,3765460127175951535,3765328176921724081,30846685441210545358002,252695900209068110097990835,4197726519855105205,4197726519855432887,4197726517707621561,4197726517707556027,4305962474826908860,281709233787411594732553407,309512757039468324679861440,309513052259431098070615233,3711405951026447554,3711405951025923267,2720363305428272326,4305878894226130119,4269658764196857034,4269929247278515404,4269929250499740878,4269929250501969104,4269929247280350418,2612397857966015700,2612402256549463254,3729299388222096599,3729299388222620888,4269863279802074330,4269863276580848860,4269775323435255005,4269863279804302559,4269863276582683873,30506952683683298844723240940553443,1881896159463470511780524868839,32911261507815740490985,2900529283439936746,20771663609231055453000540010464491,32026574447594496017645,3109936302112919674937719309550,25476598186909184560250471853769968,19310735835213356224248912769664243,11419255707056040893447286419326240565765129461,25152079633250167951996918132884727,89161324145566682130083473874668048692328639907066,766336931757089994531750904445876392996587493311530237,309521907705489559727785214,766336931757089994528830227534043385679882109062104323,3332804476239758598,6277832144954081349542969623838770632747027809822011442442,229723652278255677707601165,30993413601521029469472809687663887,282921554708838234358564113,4521897732362552594,6277832152261946353574483334188388048154935550353265804565,51428000988336709175152253714526646886856525862403957085586714,766339490232427210590618439223979040448831256431445279,32026574447600938796321,6277832144954081235204105031823323871957289637589199766820,32026574447600938468646,282921259560937452515378472,5983515176144661253224863753850860257375579835653080106284,421298184121016157315542351196976295479251277267881891643893105968,30993413601521029469508000234358065,190097696554569052744184814922351068467,3008767404686165301,93546988739879149885413014988336374337796146349368,1393963410953444261827167907325766538380604,51428000979358339598539997896176530611153763362114472550221121,766336931757089994531750904445876393284857451881841989,2476175084216883655499779556681,29517817290944800507211,2416686256582743210640910468430,2416686256582743210640910468433,730409567400471345717110084616679041278367666365416790,20771247579154222137088989876897112,93547256490393620671584657754330982757882473432411,170160170093738539136098843215262860638,411425156286624487603728713723209821549876311041844398545219339619,2416686261895963906239368676710,295005647204097169408279911,730409567400471368313986012960252422886359388983805294,1881896163742899047671037576562,1862084287411054504755952764278,2535569612686029385852347368826,2079962939857548768699732608380,730409567668200092747965652567651895827569830026691971,15253827918021436880831776490931592,674708497369881473490800605053421455806766807468869195205442422154,29517817290953390507404,34387469458657462338958,2535588959633159713592530453903,227299749746682273778615696,6277850113386318331695259366555959107838714003105684276632,206045836355585378224356339145839986073,5983569055865004544886553544833360539625901757523169265053,227300783124642770018190752,30506576394641758844584002388903331,45278745507201671053507277826593598298307161400992749044974378727087424932,1862048015355956666083925444008,1862171343747461118648444225442476274468267,2476107378319372179825831069103,309515561250812290309244337,930964861493596565605001497168629137781083881967732146,158859540529910643021247144022458844595,11419277493765071600002292843221486669621249462,2030448968458081464560428926393,158852969029199059879975741917513631163,11419282936956148545323266902971534709932049855,1881896163743151249250170324419,730416875622445222001943244508595961807637277215442372,309520136673901510871500229,19797929663123696977594531801908680,113276769737390194680819037449463203127264531695050,29517817290953391621580,295005647204031198442177997,7181536936630191480219651630633155260740158927,295005647204031198442178000,139581792447172245314398615415157402949422311949781,5983515178337895159792663935167610047965857248591603451353,150546087824524928441186374416051691823435850728922,9318303298032004730163137725844905093903838504754277664220,4179193281118212261679487042238804248183204005083173011367726410515934,25962752079892577376419072032884191,2416720115655295442445059114464,3723985993964872083059496469988,2052664329748755115206653801986368585319917,9318303298032004730163137725844905093903892495173247976944,231611126060545795449878312726600008399770387039270758857576141115854362134006,421298183728655391754944673552908304233045023447139683823407482367]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1149387595083291995131652321420588898730314281321264174625895938343610819839443898013927140212504296344727121608979330623197965016395794389354768165321348845593574588800196904530997556098926992281455271899404126239705720204041422192511722449186169111793829348766873574025265000752390392955773597740565723458234109941772954379572955483575616047200093072546739600348593870221836139538823570745189849065787840119659572501470592542597872092799579510415041850130622610749977893672397328683969105592098267596180402860242805928903810705682476037182658468795823419914488383057463058776343394398772335509644816686570753963245934456573866973983011664874458388062544553661986677709601187658572574586480441313558454902717166718557535261125402012988596780996200375328988973586320051830900294886874020211612412770396947739747888416707791234073963483780356168164568275917821751087581617865387582246419100116961423144731939150178580902433525804159904742935285147398533696221243486525644184528846560165086615211635051691895586898776924888344890248783163525641522834096678191906816049616101599029721533665411929348576568024403142361402273117152032539522600378484317497132572797837903311221349578697341388317006397641772356311068968844888909869958302476008799312497750458105971581253686910928000043768058649767327214813751814781758665492570142004246259547683112834377097912266922186547533290478118023233828210556341353809223431391805638774697409151697718555559259165717669655889008514433477612691702359885330845040664949590269671211610795678604445774428829299402126689150057965937339857796794834837026891482292843388984370480056901839708408564405271715774899808673646575188969385490540246752456295849865417674725978686692369894916997346795991712114478812474439943071640004346223809628533825470924358230209455410888642239987261625748149893803674305865862343909875708353354817724544777635735871998788449362774366242355919688282057056671890435523209798334479049636716949101607054087039084058459392778627121690812060220007580452115422356736449818830127620067888802710555122595012017293190760803952769112221433609612831933451636798498552679487959851631974995929225119707535124434869012530681834791990356734763877097283860661632303730048146138521516241315748959241910785610193338673867593311005252878172108049209775345779961752890452244845008965905006101629618143770059492513650911083398066311418021506956367561419442299241453891032225439712415076188667962491385205709726402536460812914527839410222616150364539472669393181468281691692070037811793033704285676866885132826559921424623582372336575468302808661903649876609893044841028649886253106723647388677392496108667412341022378019839637289952568018114537311021799935022630112417125937941348048247172553920232589496145017412596052140780497429244118861935382118175040429804043666201328349054008921537784919357197516135782974888014337223595185991877824214402225792533464918373165917584311086208557909241475516515620659544912314099786547551881706271500452133332098263453566782282512485854292536728079995020378300884275693952185960886561187901079012667674930620081308399962951026586806192203273782557558633770875514304510968339728985516778669864715718737553425949537711823543911410532243944519739997502973419064059600943791156050009050549462237503100698942077285963811725100439646472055962978825739594854761053428878249120516159210036588776897934073308579406902152335203699934952586977895777577141164667922086970850805401058752128112216025747483949207313541884248553091472469187671297471958000831480596729450027134574770681155581)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419348271171733279496980118618595822767457797,170160169955019124936543673270366160491,162180745102257761447366577657163990766,10883950701362957721766841127407218031804172045,34978954355660457264911,6277832144954081235180177223939061867603636845900477646620,93547256490384315426577022173344695872197441242914,10884054163820286137591448853490577927257868101,2535596210826101321869578094408,206049730578229280672846980363557881705,2367208559893173670125339953003,1328607263349970425020366348551636804061070,28272842508709722347260423708596849822081744043155005193537191436576769950,49016956322977064986418083872520010932238042990086047073716133,162183747295065859549600162340527818666,345594737020416487194463924028542589692831684784645091304789188496283036174264,5983557086166951736508847856122548449061310717973211531193,267190907484909716280068026,27720702805904597927833306317917791605820391527100309518946863491415164893,2786652446532648729802920727019832815293703893884372049176678831276941171361728485,14814488263762951406722194291462643130975547888326415789204595738152941377152399329268,20771168367925819923103115392272377,2357306246882693846941050030075,170157411250226767892508818902394816510,49017446787410523870284018436639657771654761334755792190851071]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 62248896764474214711909164987891211801129445839499120928315866577211565546146086789466067907982281554942268782558844016648874637604666341133246700232021220824857225394731214666378008846915075726066465100483714617827109324115527628670675215898904793724868051434715811675158050203607182020259313521791929791966965654818958887988295072017925622901105355034460555420656156928028210267755351383235169857422034623933720481113448482764568012833292384474461891610678752730822651822005119711686996121079870781399599844369878578177446931367566590727350192915919009022466026841508557753612074553306441548181348518879113572963741849493141345357556762671194766423085989295780246760423276455082269806386607490927740418077951475095821985390486505644614679453136302378121410489163339358752562969999167220711994120476181390313217108969338644651481250160852945236880278097269544548165391998025195145343550100766260646438186769191738918821090329596884481016808031704546357382091816440079040919268329150779550186850531912471081586252647881065571172100138352038199735575904640209115174780438474938601389245172863758121745819089647165342075520139953297394406246370443010860218936280721909597526135184437394592142240604437200481831736085031507014883158158222435789012578248337855484887204574627763766312451828119280986956752291521514499965211797323491167165448332060007659593152005652184978483863452956755513790235413753041490961072359903352971754853399279299611164964174530516392026731972851367919793985782649354654799540333883107316477896606861143462536431496780330390263835824025853039903050058381046541466060906839245263280510126996561527674909888291769729836966521067568579237279136598839403823088592531463870557462782115579941367270140199292411392102739605163597580539535019811614414771776238092907551774471964917782023306168024297406802566239104983910558389782942635683864545685985422401914948616495318949353497237850204941285654913256525603685656189553829384197089795392347690702511090696905744109471370092140658083415489753074676128574449597367353818696177669665439500936914950789962569951113138147000936747852794501679453208692153555968934525136511442592677124270797667313337007452141334204571014275369840959523034233484288441329257800616111168129777290643906491561616608394717920036494155622039263718168769207221275972414067862088533469690978020951943914649251413637072096138971659391557646302854657206233423693214308541436887050327365615141467630157074841617546091727719549346500675785098594674373838582336533039571047269954490603943365657299784822819349194598721313639259026614045338464499037606102247793114107974762066461256462728326728248438744579308301595615209149560644906455833453708751774526421067214083437343373397441196896701630905132300279591730747377198797140665265421763811014072077680262841869566913621676969239127874453810170955025912690432590855661851689918690304609458397647468)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [162181069620811419874093360813184567380,5983575045099071258643906743001772866746876070902832711765,166172485670543041817414083389109979224,5983515176144661253224863591680729624298921398562102069450,252696047710892739140274379,20771544757311154286307555879176397,3723878398533872699535383087311,6277850113386318331696591839747226449994969075571187665104,730416875890097725844918752193982031641885421385697489,89161324178247081634292959200852682601149433268434,344689337977176516192034130888423480463127381267105083689036196785687601498331,10883950701362958008970141822667173008457484509,421298184022894537794429093948117618948460910719735697216528861412,5068891271607950833121988029772248929728972868022038143651671471704302,89161324145565349818983164621484534649972614645999,154865366161579200798224777933210765554,766336932470757397026398769698147460309235656213547258,262367748839148635733117179,34387469458659610216703,766336931757090007159741382956236496960536156847360256,2179001770810855698305116948737,421298183630551724589193412558363085100560724098721320530929928459,29046718226213709979128291342666000,730409567400471368313986012952997687160798949573282068,10883950701362957721766841127407092687478606102,6277832144954081235204103409220648429189994858382070008100,170160575603248677474355376916205029769,3451274724319021057775218558465856659383777849928098181420326142757305,421298183728655393948178520255600921495840942895805478264279812540,302259497341679523966372285,19797929631686312068552430937885119,89161324145565349656713962515719767991357532948929,15543204031986928105061599091254668095871149666466549336152291854523808462764598249934,5983527151690058993237418194783948067938038789174039824855,237951202477067261623241014717791848921,116932887617129755614160934957868401978424217520608,70000167613368384364933351130994391260861936225295885795449334180261052390317177243885275754085108223]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 24496245436869576618305330107128463744015874945273722730774328505226782281828850278217924649870229783044263716622415662800167918298989870835511649099639588418784345035435555489922362499595633082409548800943070718329001918994467215535634820593406731427641455310314822798252087076019919037066302380513185789307095405788611758313196893560119859061647700344087648573974275445064006077700074599305352107890367707154980777623774824781402802088701649725623010464111956533290906505482743176461008019826270840787595452673272107071744312199775847381611922638569668168480350233061277160382817984009831486818378647673857177255197178269819659306758466020996482560484841596095920154234663614315809133652102752079335813899926180569817026888701629885538512184328263262284724551094222219825395908104474593302489019694074659187300209017777408417452293197036525716605800993574307089602082657092540158608127344089018933981723485029873096282430140256909941608429213153778922822599997489294757006528399423363639966707329704197231891699337855271373658678979135402929608205559957057355737735194279639404703181601980121855393486494870829606443251029825035047468552506008519762829551944672967259143423963007276542317348792541434572578616942158725770995358687052593903330765274587463004234228420689188906717384827472652843837616839382414008994226583254796911361129465782535643766213985536398315100930404396312368908568364281243963860280402109562008400200996060791751719316080252055990831451486713445749737398461914595458094717696189938236412332896052417494102570286672930941412613395854564393808887717609442272618554303659777595677508526107698188495722676677981386128133711781266783800615784459578050898840831895616599388946232900003036654591505632039559544421386261020471292962213006215915939011626112319451629141508760355320123206470044402702136054462966978975106621007007664469921687120627057707217899732836154845978223323886743612751668772819690503586307025351928314377795112240224793277480343914443059151579227003373350244394431217720600756485639063070410700432218532627609834487955755311417608627193966649327050704773412149692534395554379996900997386567465064861259076578474356920897039602620983107076297782050655258309766616154503148405527935349010714902789573966999690131465100267800179809246334468715452193800214353442665962718634869992294157444378244403896441988678170278453954981911126952359064073810431171012714892064711239539272005429271741025446765672446484884735836721700150850597991422654916404046442465963546548100411786902830531349664075076637182027547022401581389420344655496625054976520787810152574165787732114219135072776852136139314104534198434905736875452403628163672219418194004902656409955999120006315242427791294672397555804058430569014459409292243634424068980935315643334865670736814788274065745709600114863602041124739987247981688635845078318033168207389584047792867167345712542070506880165686019808387868610548126723468935646938633116192361385)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [170160494612290982733039075445945354902,28272842508709722175620923131617297683287690744973242517700639802019170994,34536232504485276044089,6277850113386318331696591839747226449994680735237967596346,158861893953037905714242434320496479139,37044989691937402342308,262363025607921848188029862,1328607263349970425020366348560432897084345,295005647204031198442179514,2535586537648440792181858519995,45278745507201671053501291149664247821843202319459665138261399685984832446,32616077573839368637375,345594737020439525865278033952167368693693978157996799910122577171836729969638,154185017864233184442875361780532673189286629762809702687174689038336737107932984374086649,2535596213187284563300105210874,15543211442682074856538239240648172580373675638687129349080990747374135925867516152831]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 317335332755983005951343273100861857841596718797840674418626419298108888596765993658100576756570840968724549369028212311557173550194023934443402934723849264170653918673981667278427172953351217772443658242504174710542253686244992075081361357500331998803774255811809821099241148419159166040276512733505839590261702028245989843248213200417632483560054260295697689376648031055491676158110399820395573548286519301043336925918033579139555791234204237047457354390690902662176538082784566506052999166802087799728091518089427014964952165643221978420812725522293011504583699144679940851248682512864946592968798320274163520638154641019919357966947923386548472953634948275009388379034974380988052970813953992582674494015476202109972743405790286687358530036625405860194549892955702030766854399657217067410759664660254153637976444907353960083857957353652040730982245963176265180372421460160510757075327808514181229369399226025229389862779494649823940849249197585148915699334222555464812123425605273045011629443328111239955095625662647902484046998781202995863531391053296415843632049404377620689075117643331959101278964963412223587845490096578356917102144096652516871020688442458105349516840457607979554911255029487834472160876894001552591299359918602765565632569067272889891121599236659488172413125073673635431820047732555645163198026427796359680262465887033251034165059453256224203924233193841057572604114808359619266048030110480132325826720588708092267616323587232518719745628592805516112526882138299880763740160941665238577873068924390168864668169350718895202310006538872165057825490186850956871435817808922198503832114407132244997463198731170062928746809823226964075287674056835254899976175017818479894179931577609080859900982904542207604930030082793176335166802572140586671944215036041116260499205663905367131342631505255068906474147717108726361578119922006232798700595374327937935398835558015679134834635085613034198657026687008971786632018677593781605970084502266267396956291485629175029351425576614257266361686605377969995323208764890880068101217433337060571636771943890382567494421314048424750344849409428973640139565255415415224661327027651910341314845041187566449558048893925424688289105095608347738026197645807393343766878884310522159359666266757644151534423334241930369048600150890586117331200912717687650827422411893076307769983232664836743679048968030821445401243448096356495404048807302997700257151105510755346268702848807395945332805328717501161897535673097360942995700845439922833914362795431621818755122721984015374843496871615134659674493184458357804715196859369444392040244223054884037534776567821872928920873229420322520310814532450730138023433732229833501817466950680093215395349080574460215014450872185316528969315520644942119257879937822559539042416528283837971455747476303718463752095240335581065519179432362690631451832)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [5983575045099294309654030398788018006305224863780107603006,2535588959632709263450243615906,6155232501684810142871650717051768260616680167599114177699,5068871521937652379072965432229301859148613459123983325272816946662569,4159633293247806316026236193965,766336931757089994528830227534043386544656800400952522,20771366469761225126838818269318347,10883950701362957721766840389303142558473276652,30846685441210545884397,20771168365507377988292199976946926,49016956322977064986418080548151778884589568786875292702362864,38874086709723007309773276357957594166547504345955529582574613822264200436,6277850113387210405073969852370132262890261450493822651637,3289472255572607929292692814701416334680091050124464724779050594094327,15543204031988584524184832644022307699363030818965952982674322830100919716170422963456,295005647204028973917064450,20771544757311301427809017472175365,4313993013650300204257172271716427751911188346133910062673342145383690,28272842531748393161361353250604630983035035585990306567138112535614344462,144231542195280531001880487384172186897,2357267555795653296298357345555,295005647204031198442179860,2476175091301586310111392451861,26947599375277386181081434993282433012171519636128238377258970743223242042,5983515176144661253224863591591532653277792623050514910535,231611899177436649940512482117651578545298780556856939924688778741618639261020,14006555869632711227569907245027196160460475741,2831165459360730794881402960838292668846051119361080380885346894773738486545403236,93546632004177224145041513880043073560875596598630,3289506816391596101911525589127148593747268715596203588759876155624820,1747775317402302949560148850773945526766975,223675924217243545986911616,6130712573030955915693396292075797648290758018180647374210,25962752021863400093087530717990275,19797711760281665990636342759837062,5983515176144661253224863753850860263426328075608922148236,30507051718885703715301507660008847,730409567400482260008183474554870218964444922300485010,35450658709371908220194198801737151197453378187922309315682923604096208310,730409567400471344387800691781375705052074974223683000,730409567400482260010617551906839519993387871483350457,309517479838261557001702842,2079918208715662214657943162301,5983575042175711052254938757501468838885914856801061195199,5983560076399212512542793629304669006780150961031586139588,253892933046530587659297551529978940869,730411029259040405777479540069036267527580119666150855,139580948199872560914983938863892680136,262365977663489378460880329,162183666086133994531382759220786646475,2060145019929569766572106337740,3070322220855733392577748815309,89162171617453663000152193623838579147262506454479,2416747922868869172798951411154,25962752021863695313032711385402835,730409567400471344387800741305023676452790192179138005,295005647204031198442180054,89161324145565349656713958888794519044088451190232,401546906197828116368736948528201800331523548387847777072421162487,2476107382894056614918649957881,295005647095944783226097146,1862039549924803152602140659197,483583610546481434209275391]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 33979216828958905302714285262436295586544243055671628652345089303033153079879513939914552580103272038115960623280463642209571338874096922474009607223577259068758724478012930669853312163589485607015026101806631243042462152786123390965874244861312694858697553794579591855301563259290846687142528038913011997981131761928716876280116217181021954366282418904229107554353382193186000512071021664883884483440768521276642820022986392396719592044287580755533444937356650801699585611885295779680477545441086564173344400138265485935920095423840274756541079680397300968787077661284929535264541330120238094655677565570900765147070053839789332026630695659795915863571226825199483881278168429522265620631159453304700453734279017517400426216946141919387663377420201965105363815773611725503252682770029437051559797310131197351101043100819190910327240731772231783717015787514842180236269912492300524778571786023796992221149916858071619371518339220896564832992054375751509864076579852222339184934798239628878082608914978438779728996190357962931704614578305171006788882048604465582695481538668802678056914742876510795244335253968991504300086995196837821948300847865665759853005866241526443551190668146178147352932903353543683773779039175749385979669402436896484498165646892821483939854989088755843402501435843856880850973581048771558551968111171972350044524194254031386428283861916117978436878391775039803906440846977186467231998330407129049822898560552038158185955722353028865974628006024071481278595426993132932106869514769424389242050005005282178528966313559591800222576332460358162229535235538671417970904826166029041495856246241620306015880026356764477914698846547278077807082285793899987544239884031799355594754444406392137964619525845312072507066757301046241421862713027234579327167260588542999242065642548490493466425855928239074081446603135630469673019306902745062962195759118102094901030901839278109199794605804063313193691724057986592832278120041734484725506867053770141644769464390479708010260309748059350917261550514044742324871366978531830845910322812757371090770010013502186485851037528196183038375640091507156707219382091373948904565809444904237412618604747799009998970091765488775468269084291137723585973324223229288568476935980854904446875118441805754078378716078677101301036274019933012808025620264833928593277227655674695225453219471035005269615103806010198571295508882097327407903770300201508143512602072912990031186048002200629272887430905090644245446802343773064465586635593735847079640480138041374639812125534555107836145662830446049642384224380319468653196023032808211125528619356949581995781993813192405894795445157567856216775335672769657030895090621654964443632309062284206494747304504321824346028029058765035111830953036605976872067625655471585514905696591585009825825651421022879108633008465169624935935769531921370840606368502574764245382602381315554126538960568781406804109287819173031959187827181707479656495540276823506273244271717973261761816942734338105217052911461598432069)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3289472255572607929292693082343029148315840908391773250279965344026143,116928516867096083834414090063978588400411088932387,2347403937116246814985303051812,6277850113386318331695259366555976040031222206217046609446,6277850113386318331695259366555976040031186164221593144872,115098963622114290957009255160314224250896265268787,696982703330798934585419080196375429762615,696982703006072368314323423970137694260792,159655573353565954513932282099217267259540131615454234692633915207378255796558983198559832,262366272811394557813640793,295005647204031198442180186,15543159560587103150759473303889602828587011505522599720959311159576587236737918324332,3289472255572607929292692814701416333382016835490757817646430806756985,20771247559810670703081429056573052,1897358344798230365082943518541211282786500427920239223749915912818078588483817090,6277850113386318331695259366555976040031294263811084537477,2179001770810855702699405364870,5709682303023148643280441136107166716980022919,2079920626715974270417000877723,2535596213187284563300105211549,91720111693215521075002990093335846426795968450225,4327472986983875515161155453944227124777314493521507133549073740484298,3289472255572607929292693082332140112574370846129169136813358508297950,214004665396285538716536581,751371154990821548646424494844610352981316957121695576,751371154990821548646424494844606811206454804887785459,51428000931463833478704905500940942633100509869498849058246645,751371154990821548646424494844600170270501878392311804,23192418320108292110214190726931412571613728261028442740626440428418868002695934791679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1474572604962927424000355986358253017625243125963605326721312073605445211428822270305461916451668963890101525411975046454310030280018215054008339916556728565789457002294823946087200802714931092506967713806940711003279290115966379929808431454110985152422424025040250142991017854163736510909771987858459417209254766037617166030314465664990510882220558612032038678632578370493998005849986283502587492254868950762209930945280702648417991489207863395281803703031089571530986119401990820328255443584232028686271873485269050193949861929873854961176421399697348705680527015633617796029556984453391510971022327446168615183405571982559274422683429895632870848845288111317159084300266770785553205807434319133635679504878195240380291258712525960751614007389731463993630402864266100273175883938122627123336675127643788076636778605832440821724042911500689317107568215618079216628203079419197777485361450370785761111813044243993800812942571640340160981956962678419109389483880825317133076746835276581777671474928677583251510001692499869154216730550306257197319639205645300547509361602106255950637629043596374713797964875381948794950030422132889924758367295338283487734144522157792209586562826700920728124935136719836541963345502421992568537628717017946233524772463628137090598717341584979773162840414780430525839165026974543835411790294308318092179979933170562643294971704366707067887064197457543569748122993275899981162662086446257357673464601304176481746315414944351441794764981804930704687192650789089245565828341145946386542476870052189410959683432857809737385082359013220686178947034295987712515718340486535601545594330904331396816106967723969495433466434639263482753875483466762340401072217355600610038121692887934328146731729427762894911740529374806495025292958158544264735832209042344409780311651835757223308027319034958326947159431145216465357767851283718284229989432724600690726180936804834703833093312476029534185035542448892651060340481056404877084266345924386842670730048378927848406394049912723995371564763639290696802051514311155073740911838871355450501740838793929835709847476374276689653533126685314310847289508886563582599165474118963795084522077181054441453572826324604189084151692989284069710318566197616286715568937671267152572121564265008274588471584784348374560912715455380178551246146308121025223876090203652507335367500428690346917999918652594080777923613498231203524835505940354807422226393427930539052993158330264347680504606570393731644391415706872784655121140493422601666988470108508172931008119757306158585203053357209413240719900518764080650499799711765484221064652609174161306114485313781646185906038135181962948026340027594430355960052412917205405410768587037949017972959632331367459202846898766498337990987349934519016927373682546357312285792671469662124501051240864863722273302186826025555118358390035216578396836554918249346766780)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [84415876716961412427884176114132701224,11196302696925722787475950939127805385775141037,10883950701362957721766840388222236860556923282,3289472255572607929292692814701416334112470819583238820243690335654312,10883950701362957721766840832241146719458185696,8544966783032095429369317204543564004769011295193692516151317108977386962552407955413378062504429,70000367886606882929176000411686987118793812361926506968212209811417826139859069917343830947000111615]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 50689049574121178898104365301365019158353594389597349195585832707155518117744808596515922613570541241009723076803515721676792485626786950411267153082854430902603875639515679419002998962544452420000711228286180096464727081332766450852115609007483999247374279509544089405395178942219133318066264155323703367928745226852020955495866438806879252731319234054079182158368138865640530240787603636275049749786018461997393715092370406253646573484124302557652830851221084225347987330730302193099327423139964773489694339832934107058554617954734672148377396163400241459041089343234182014905912294274802363426380045955842670296184908040220083638158588156161982667789437627296822561057410994759573258426073611299951138377599456999298409087828636154203789372749923467757668828006110930353490707526649397968013842933994455427885136781122726661448264984003363031176857494378624098093565718494482569941999258021858594751742294972505260830051613306808468384907998730507936824684103802912210365689958686410117298381613134712769061488121491436604464977791707305344077090285455568387776526515226448489500562898930387788941333562714941842167036463970126049729114420789357821296181924148757560437505959233154822653487085016118682962159930488626276711236238088210939236180313996084753992997212723638331073179930250694874648112932220489171183147035706773253537786686860020782460088487220802152423267677337013631617775668964379033296032426357750532782494433066255161980216699544134634250155425898920907755581656882527003178265916491038540220220921741852807746830124927448834752674574423528559228190917459072048888117939462519664841839595229017436382226788422824671585508332779494901872942369880185749801039039624393850864076023336249537115195907620957967173567894659928137144241751919540426750124305550494247251890000747172918711816659971551243281638600848689622047936232848554514630304710962114778759389063716405879954228910978677208150502987006594847714826984680881023502787427520546292660934527250624027089881973173987690749728138516811090631899049999206623189914576574056263530608856607597392845126175299355027951195000128351986005473449352013522965017257149027635464357287620229450013874650719890624562006244679345044912379919812037685229869829614459453061085105237606655729927087777737591483409660902520033209245770183602332490250473588082009450113345004579078239478786445341419317092683489060669413200640001823095420021926753517508856411935299151662107238362932544493436444966888682749828415740954826191864696519402463464688471758898211898200711943243070572379303043873909282010750610798081708213553445760888007603448000537216460738487575301554310235162458978970750799254460527881180929443662933487581077559413538826930476092206725844017062725582313755553690185204841394769341079090329552905322560)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1328607263349970425020366258327909772972636,229718043531108428878303839,103972638541730896039989856,2079954477524385418884112405089,730409567400471345717110084609425338786727301640770147,49016956322977797521301823680950107469670563941480426413904486,295012731618618142563160682,4327472986983875515160424658415176930671154185993195000286380555129458,280460913532275873386438126903272610534622471015851560372329504661897699283578,1143471720075208494345571800939151307461271,730409567400471344387800731406332128787817276883489438,295005646843743228252541726,19797493813925832399701285155525408,302259497341679523966440260,302259201455001486794642245,618759936350171741441040515518015644915610422995755833880168256328,89161324145565349656713960097720717033654092452744,19797493850189622113001322201895817,2416686256582743210640910472075,766336931757089995861303537627907373763487527708021644,730409567400471344387800761115683998333464047227130766,89161324145565349656713960097720284615522097451919,4179193281118212261679487042238804248183204005083615751246491555877778,25962752079897299832980531294294932,253897151210256208181744533,2416686256582743166657223873438,4826232000326309536797720484728736758541170832400626228422602279244703,1146424908415172569414543294023179694298453340359054243,2079920626715974270417000879012,49016956322977064986418084537133979114135036502793186110755821,2079918208715662210259896652782,401546906197828129887671804221802355064599284708063525845498483711]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 69971353476520675108464082090153157410673081142571300532050630330588293777730462963905406662230518106958700818295753246813901837804270870088032671180702802521560513982279207702038506404181235532037493548853862307377424146433176058980646146953814889787945099903151126357888057253303461140690853148592828777188571939269849784630385824377855318087462202918136482119375806794009538567165224995196498170481425170395278984963970959075195703912488393120007419838932546067893345800849699921134331338355504885407807352923675618968910731074984858607759394538403504118720185838944268797644487484714300055822967724206850000172574725953246899205856684330026223573501410308966813966848077482181552175979358350590458772484622213816700812539982317105990892381438775913180688967567078757948873187707689214274053560154316682901677708697876602802218137062403756632375598156515760928817309234625554471238019051238807331653421001476179992240511974536238504235767470436915743146371889648776384769754202590744553214197351655471885713100624579071409141243170854774953727906795332854467878619350825049132674323781998795807096138034191704358305609696103773245851228277572851741571325991919299350084923643802402909816154463618195072872712048896452598215021127144459198984490132709561812962915683790760811679263674261565040228933648223412901815875086717409943863423537687100084888749884172176119495882092511492945259519010051286924440823285342578063908934822142072636114476544883123546158905801281152627518607302597885862762720762302829226675889809718335594488450223285730816014953935795819427787233643829637659859103055453784874975158816860760521672167863880472216342098603271879943241514177541771430777785708467882947221411041037729139639993025499295842880957842065246903414425085159704689902580190188136432376184922133507530502027794164376806542703969809377479078220891864905717620485480720877969876941285824012422327933794475622329116045435623611666535351305646470864114853622435794910613703269513082030974063639220091855995321523341268578778906846418411189547121177165632972186040974177398859966757950227248839063561477883765617344965878674013653284576115265253073853109126178564305464507171828307365606655146735346211813766834182541088274963337075370497554245070688420108834355795646698205837373206860692642503266244092834323876440059509349212097457248458556979681784788482183585854968754712757757430161294016141994375897377746630622883497057397605399495094176946462347690685894789389274088983203180007300303300703984493960378267740340874324924329148103890176244752136266785694621238889593767581537058510301115084963231727941830377698546370301908420134207780370462926530534275576191995812441188474345806630815404513771274980763914208526798024169822035650346451818774789332906006168464071878429262450759753461628191752599448954387473161981933052712517693165057437072810940485318737190610340493673)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2416686256582743210638226117690,2991065046630411327740558431295,2832579700150223467455416325184,91354736283882795345452068885157136091795449336901,766336931757089994529803793123917567701826432102454427,766336931757089994528830227526785698691508626787292334,295005646843743228252542281,281704511132748926202107298,89161324145565349656713929864243806880994130023846,85080896363065286210822361660052198824,766336932381554430855406704719932845249158098960930271,309516889542451198296053218,1328607263349970425020366312529436854867446,1328607263349970425020366258459853047354875,162183666086173889083430041983551952382,2476107382896074385884607632895]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1385094685436557888358222206996724199281604512815325286352754252952757463253797852684992187463419106876065053080755295918077958347368308881770267436498557530722518868386008589044111719012159190330984569409153279252880852553284589671103000217970273165000278492952345888015803285339714379773197933190607934839530362567781980173700870667193212228014392859336233319051252292624082244872268335512233265481118109094919518508443181495867883839428889606379449574740133089488841777738024155040315231930248600715176564404742159159982604497946634994209995251670149118275439578075415973392193513776370262644166237260353390287052939463957410384135894453581560948020003877577487612498241311575681314986145476819988182356125422328113016489479521343337771059744575165350183973127386666969353980684920343660946762987639288869865569877458245236602363617536359913487459242709118233222534489007174494258969238236296701872766674155907641030883255021075651329380586392908434708311301263796854231364429867765894135850271437254120627315428331094949680752801611210072137625552844997648210585709165372043738301048230455399509442149694534883856099922763373505066995403596956803397482566378713558972334958919294369671048723764929502276124897840513042250493808450847389427124029051959967480669112429393700489316025883789591830277939822696525899690125728654769977187652791689419780444326723305579272864929332846079532883685791030856876339925504372738372706813986569727844579982129975183779015667651749440774272732556860632436771114591081288444964579282551303889937053154983537759384313525711667908175372197411218372894407018806368779435038475389034250659355240846411056226720263901030635502097823918714831355038229266568951721675263354799111171404823171324092130137320625163465950629736364225147344310537767422516804467255445494661417926188626977733932392723515171935291396671331914259195016924886697533415832142787096117217693712449535306585542422078610504543783177425343861637465177130049919787732849146280260614502819161398400890182561595987054729315046439177484317853447736058397031456571722635018808831226938472896547039348378233189840851074442019912087867070685439569196309649889538714990390176131852624520342002292722559545330389565811350434285952426973678338061560911945650085080332813353087645245038141817659244579976253750289602698083385802856804009859154712806984294583957973069582355010148523582147162301554210709435650888275468864769188980887323372740403179514555180597722982700399160554733078715233110751706116077583698734916353522986055738043337211809321928098905470152345149733074497578171130919173255279291680077433182546770872881351152047207698198428158992214079794411945890648423064306753010961986421797801909107738110516797487826664503783482441242493008280372360052646246182153879064710615418856742410330052226558363649129899141365191539145252566207914)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [6277850113387210405073968310510860360766574566340037596699,35274102256442298291755,2416724951358573955940830992031,89162171644681569590328964022826889753197347231578,253896265712290735001065308,10883950701362957721766840389465390892314417036,89162171644681569590328964022826889827970043500436,730409567400482260008183474558497292345821922788792253,769330087110343683705311374069028039537521184297867255,1897363773435836896664777837228179871767505462431051199359065742737687190726137855]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 5779613722242529761012178722074452839357634430528828569892644779649305358827656544988320594394705010606508848714397835668315316946089435519894916597742699917753049336016347162453819861642501550818945644912774063493412195141114394820987571818231328746731923596530409295784516623415171338920654105959157690271403891528225631293352335266335337917380324457028837480907641212671375064193685607319016589583574670475674116643678252868091607609278416044381765432589734500609988961898259178474895483791036615377155821144169350476804849123388337003032471616746828676808707663034213181810840119267748683273202002196794636705158796303848582987909833334879911786381168689787817132817154965344558177915623334167591400138943618609973518985467718377701970944588573180097346651744490454131711002590819284008698226198538983207836708990101646919595828965910104067965287040277480329522391906410553919885526541257974279736555400604048059728739888315860353875744629745000700808668560063480790479997328176032800070045241229463020320820492317532582924028867932316219818191314720825192118173085626943959364527209484822198955129465893865918607362287049294924696475904126197730027697657069134659881706124797829756697365115036531412774805030020877498372128176258032947270661324811805474292546697492658733991431350345757404140359889582465230547490703711811104804265355995603711815391232970045117681802549622445466509947459553745143538292220476403910192987472615459441478229796326464126857759478566708602741558364916160129297815712966866358039842989649433586205820566714614323927588411893470447127840814703984005064810356402396985443834717661159147534731886317263625698055838276336113861843552920348195167567849934929535418123684697747496211605995748756579883923753788032428433588447203292089490172302917103699800453403408591630632321661092223894701035504339182059182030447341658904117259092033520466317684412796503809019181553019958237505245023454779391382517880577218834891369876300711219516564207520734690684634362238685045037699189591626429147163791285317392195798262081490539191835522411508118381888088953545145353737258162098147295541411127512567107361889528575548621402675899541139154657772647608396705906317135504878518966628437053472904982493984963614734386354604592967715483817418885171480842631734688022688352504514734885687531332981931971701570089895020547482699488180899912205703592853454296095621681030591106776118970887743228349968547882933431271925370372837701424029295316927852541562790779684767445348658777389786650934461044454875110660725810758168832484512004180168393167946319074149130478641297232576324906261840518704211097720252766387737792996648806796083377898796939385611943874840635119477638829932472960194549953700350776245698505467833647799222701856834618361348351929315930987404193836961393347816)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [162183503826900686647993928018543138986,162183503826900686647993789480078039211,162183503826900686647993939013659416748,49017299649879668625377020510229656656122953760707798652311725,83566761816643638989451587885424320664884361366034218134427826,9342823226685858951896871278269401675525990894973599242432,1328607263349970425020366204427652635187393,1328607263349970425020366312527237831612610,10883950701362957721766836404464195245018339523,138853539497137140187071825948141114259043773208776,1328607263349970425020366132334874225170633,10883950701362957721766838175495668939564669130,10883950701362957721766838765935702240364746955,1328607263349970425020366240328906305329356,10883950701362957721766836404464208439157872846,10883950701362957721766835814132356089293723855,957898874365326101823623605854078408906543172156283089,957898874365326101823623605854078408834476782025332947,957898874365326101823623605854077523390761243966855381,957898874365326101823623605854078408906543176451250391,1328607263349970425020366132299689853081816,10883950701362957721766838175603755330621561049,10883950701362957721766838175603863084640131290,16949894958146623557992166253182940240975648990,138853539497137140187071825948141114223859401119969,16949894958146623557992166253381133808952039653,16949894958146623557992166253182852279776991464,3289472255572607929292692814701397722324064448944272809501603065125099,1143474506267054830765454691248022827540626408557402349,49016956322977064986418081213820343188248684156796383991322864,138853539497137140187071825948141060200455081974003,3289472255572607929292693082332138118732505970131361418576202243660024,7847107578800751426139124579631982928068240495101506115834,138853539513476012496508199004408306128709464512768,9220223583416900173466960742235101097033907175305688013057,138853539497137140187071825948141114190874052286723,9318303304974494439214080874686517794908720068233236732168,7847107578800751426139124579156603072059910058929273329932,89161324145576651339873596162196135343496813762829,7847107578800751426139124579156610325172015812541208746255,63078301758330747667507855238887173594796256599476500249336082,49016956322977064986418084536647151709220703611269484236396820,51428000931463833568016773993940806295154383292370443542878505,10883950701362957721766839356285544799482566955,89161324145566682130261739658325455512071218026796,89161324145566682130261759001138569346138013325613,89161324145565349656713960097129376304618953136430,295005647204031198442182959,295005646843743228252543280,295005056547932869546891569,1125515574147532695706567812016351586769377317968828723,1125515574147532695706567812016351586481076573072939316,1125515574147532695706567812016349520445740317603158326,1143474506267054830765454691248022827252396032405690679,302259497341730125392992568,302259201869530588497402169,229723652692652838015031610,1125515574147532695706567812016351586769306949224651067,939939942245803966764736726626033502908229831170545981,939939942245803966764736726626033502908247423356590399,939939942245803966764736726626033502908247427114752320,1143474506267054830765454691248019728073290859634645313,1143474506267054830765454691248022088680049550579095875,730409567400585707180200631104216644672365357976934724,1125515574147532695706567812016348487410057791358785861,1125515574147532695706567812016349373105974908550011207,939939942245803968761823915846279739274104915708762441,766336931757089994528830227534041614684351446138116426,8729825010339503408553532467221090570567046602521964337483,7699988006877626112096861518612729669205503588580738357581,374782205314667648484759886,5983515176144661253224863835069626732755896713996737075537,93546988739879149885413014988336266119463694129492,5983572049020357809466759609443606146030061354586355947861,2792555040958470487,9220223585243821821620986451235999884461171537616640563545,9220223588897575914948243746745199875666310009494052952411,49016956322977064986418084536890283157114425949680083894425949,49016956322977064986418084535998025516165958247916674118211936,3070215826380479234160023034209,3545741970973353268924210731362,2535552683002224381966991677795,64283505285535755816953961129731353400814359397328464640891237,49016956322977064986418080548963075222790699074326275661125990,49016956322977064986418080548962916766465670545651092868192616,5983515176144661362118546023739352390014068449478328605033,2535552680640950998165506447722,18904463642770898426850956665149803,19391231570947150864254851308312940,19311151821751001351771730061252973,1143474506267054830765454691248019727496808111461521775,6277832146415939804250871661373648717289803506913907726706,1248234943630933951942294819978537108206548457702119796,892812569172341,58145434444992562616694,58735730255351268268407,59916321876068679571832,58736342854866250914169,59326638665224956565882,107115239803,3951620676003615913322891598205,108191537534,103893358975,864225266850177,57998473091917868849539,475121130313705348586363269,106041497990,58293620997097221675399,109265082760,4169529558678970041954773588362,11151701211846222779365663942651113716572903819,11151701211846222779365663942651104920479881612,19797493812712921704947817786005901,11151701211846222779365664975686991955887020430,303471374027863018579810703,274457154357111918386862480,5983515176144661253224863835039916168566312535233489951123,7871627507454605647872858132205029905408445351902558706071,5983515176144661253224863348133344750920435721151762553240,76738893521659047866337491698345940899117020563438439817435547,75732938850881061396168188464681576457029945143972424013732254,75532365912317497031707398517258601198331072143464510279014816,5983563069554565766231969948182000671724502890496618551714,684578912801944690601453598028394700355947429235667766770997811621,4179193283327752054568626508516473407858405357833144531560882135521704,618758730901454229360542472050713161657571114079574496834248137132,2416686261895423577638714366382,231611126074002730112664003728175205418273977693039248601994513612766849161648,138853539497137140187071825946812678434574671174065,1296125429282992978765993164580611490447397704981961138,49016956322977066636678687038794203020123047381008409116432825,626986253295702479126029676638887351324128665325841961290459666878,49016956322977066636678687038794203060018484944064303978142147,626986253295702479858564560378031978887530935849882042272228202962,3289472255572607929292693082321235124230652796495078126507808252647913,23071001501677657031384257170370935909093087524060735177374112063849478194255622986228,49016956322977797521503271508890889403890540757363281066088956,628658272968296056790809953180111762615350373279175103125004376575]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 521167859504498548359853235685366732548634562779266358508002955848189308531440378206382923914524982510405143689463668681990725221485019460928161412189208536154044637721886955352792245032772990315564559618006087807663109900153990632779320220221346518162569714067060055638254491917251375502668639723183915115593762813719727623470677951009811321759666411671095014338251148893040156069829675593131435932010183548093385396730661901017157350483519822699906153005361957864290763570422034823935313625755334729423614562429208383446198338042697214470280789244706985269413850791395553284554882101180019455181867373434580350428907042099146056959635766730552023442585855129671328971051613794724062319876158375175908690094112674934853997458780868396741266305985453051734935253141218068672474002718375970256030852095305150627105409327219941583553501725300151340887364483925488362818308666451319500414539142899115910892491277134610678684169044680504669804584583672723998514715315781370583454308665697481554686395563344562770030325225559339141599840049966848243236830284735184766794537937312417958919726046076747689359072361002557075527607026286602008153419851663757266503073470231823665844094759590853157206968895242387065008479076906183335834691711460220664266373082059157415944607098015027140768460168468052598107391394000490936789205822024787396853525745967714765418943867387713061901027097959136837626627124625408328467098235363610701939670643727415800941562581072365099959956030725997713700289323126533553461534273838920736157449954142429750925491433937501371772244555577249656653188576380401988569411555264402828241514554524773190693667212090257435223410851927835233391851005061257554461677812634601593309102851082817502084930197232834493562520744567557664839823520055536824209992635392068976767468382140700954142085127775858406346999136711765923383175306373369196347496550273472196323462321126893108107119647867827068832925915414644413298375364919351516068258243566328844384111527126842971032323796941900358458206372317511597916485731164863077182815851761091930849311891538568620411153179020549193968397386248011424620845800074663699260862038461604274597921544610296390353996086106920767126115783074349994392121935479727029823678830836167319514975428589813104663158099127058954896652515438029245131396838139549558315732471912963359297090149924142634236347803125548202465605583418742708453615379307500380617984949506068162066668192079178882559723560261055089963970761386736304064357243522316725827344662804849703815063819185621712859792592214527612254725312269280992563549979653104620992982198779229816398488384475280637275389016572711146701736488006136613166710548259847782207954558721206257860049814653994248121945939940891226404487785818198061114423945734040066738606310860720405904585727275637736768818698190773593027253352490697169174675590026528075003830414417021018716496652344706963583409432619819375605710470565519639972991819180701246962418625854260059106572611438355868623570899225648802358496786460913133714762804174040943223663848650867607708408895432826197079417741890202348448873565514871157697912229264491078596688170432305577530256807583298957796130108443413852213730609562132616577364660562952918988117703302907401410286566681764348943674793398170232581250157662186944801358041053033637364020737553083061337391858001370546952)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1260207565043948708648219406199484229572567316233607680,138853539497137140187071825948140771934894558173731,1137488195560547452413466023184226134526443674292607598,1128508729500786384883048958561008089131119283165616767,49016956322977064986418084536890590177129223593112382391343744,1328607263349970425020366312470063226968756,138853539497137140187071825948140843919918949620406,1137488195560547452413465963761891632398735616441735876,2416740668871193627051061566203,1328607263349970425020365771965540175076123,2079925462419252803706933631795,10883950701362957721766839946311057816685534199,159162500387183352050415383872243015919544229140005141055544752686152095521374041403186175]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1843042649514447663327207018465915534558799787145065104364526784892378213136309104997944694970079375022824685834550590117985385431759918266476240993391271568879590641719964654801358364195758047171477692620685989008645144093506890198230684802582743813616886627839130169913796152960443858414978620022836458422462670008243948626904927268848994336667135279018039826554585393804714284450584479506116152590241854348966224438624991381081794662844837231021346922324119705828197742947269800922960145530525072946099502813331985540519926648711296648272104884824533326473612733899731734168338169938717739086073374622690731215194413506479624956478409024009992264143077549332158182543528023880030400813158232076301370729700269955060566957022020175518391823597149204156498950637515970653088229921905217524238905255048505403169420055574907084517325046152206227967802314743659082707384125380880579802537389501569650619915134481704840099129377940495173215327052648772111397612041765442555106589978405807759891711838184432796397106954777656171224680054158713646094452599935452649361121650537847088550825614740194466984671110500949999950455422531953889015862350617355999143712288770454443847986439485858052344089404807979702691083656554762855108106668142595149214505066813654694799490413532299095813137101907389573711542462157909964835508348137264192261247559559858110666859354440217594095733152098785946504019203512682131436870269774547459275144404990976812392495627506175114078767632111256472354230477303996066393878922677959023607224556977817537977041051474135362015996778117862556702993474985248231693919214361539497355552465169128733541235429136564254153532559289694612187298072118934270488910416417499699574336976432403809566961513468036478974947363433251956772488500456453693497300157045964078131116566396481528306373785716282818291040142129705782534748347120683834580202838863788796527978652303274762658844707294595687425846464571179331331102123720192677539944845309814263389251348325210101241474121694405794528675486481636516953835935723076865172957796965289651602289495458930014165404050584077784435290747463270529878301718758615323865742485556395115501439365895631366861226007157061154518787781468698821081372864192711360718188140719703915373136038122658600238361864380629796246895892205721060488782755092886586463116021759492309458873593925526313477934208576838684087695160638774222894901401041927554748966872162409711683899446204254764559161629661786397432520872755699559757259345957372658743195804190785029883533059902127804747035732436476531922932472107326141861289088439946815818409734245960780922825548914744976915000820266012974460180281369327039912028424595882060378875123462153387282066005379654793732087634663669368652526615764466467456906231433683313465314542584925072128836165267625414484960025397792947146183349041479543240614615136560338)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [49016956322977064986418043326035487824632775389597063866899471,113275744044682485914056410200167521337186320276601,2357250630834178825629524253818,5983515176144661253224863347964941385428763554222808390854,162183503826900686647993868644915240253,49017078955556007171112959727332722437936367534592952240069958,730409567400482260009157040150796851900292804920630601,2416686256582743166657223875914,5983515176144661253224863835079559271127475836169579552076,3289472255572607929292693037708857682917140935382086331179384376810871,127329562986929822995227519649635977306202752062107852376914820369805252132863402060963197,1808406497124583880941514209681359526679166018798445627162484821027048781347970457,401546906197834117294504539594341576302713973436834385605048557000,138853539497137140187071825948141060092700794969546,730409567400471344387800751168641026180501927958928845,401546906197834117294504539594341576302713973879574264371536092647,2823705915088549459254024841977208455375579316272096855862071412879494653013810671,152372429642447992180455910650766732190861149232624,730409567400482260008183474562115657476876450411732474,5983515176144750673987039023603005977274845475744236068349,20284271643192296987231591752687103]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1659035246702490348215713785164537236772901498858896350897552823615006885665012666009271326821876425658280079444039392617924789395074997615129289964924953796207546156130485200939470527144367686108187174302293489291145507347568506926751718751961214772149854405409517830415701250744025901108887088239227937155405913992691028510524065956487418219251188403659455669561878984993780798406845981180662966577040282867575257764004954209836734148669890439218143726006457457846159182572912132549966770434208929433522531373859794604134750892408846542896251309114025297115379798780310343735539917149990660524462398915235270165224162164703834991414790294856496183803634271203055801907057196950008478683749560770776650325172975830361211285936440083303662894424051826203525221138845465407042305889210526661293852094908079677839845662505802914324555652015478551398846054358062474230922156010526261030860265080243473014817556448911861418726063723724329756802626086710620747794235991211859679124472660853237278671635803067476415028297033510256774801794795069282375734458031535523145653860010137059199588507869671765961864780198254344759534279368957497067817946752791767717365920992474307823570125019695889648679292458684000217349551810583353299047961506605912691447729285191888924875799238655164429353610299448049679343970619193354074523536056911041290729569950036459867648004357297041100612285493240839430521640132059618930475622004295090089425530924369493093621629066942032333442135394630207981031033231290256651329974151872327050292983076060224086190169463698702619523164054052273583407626093569034129164731840717668165789077855310737590705387224684293689558575776985873940717597250674613358928763586207788181440812906088328862889473262674657129291796058894601730209312439308439480696837043608572792438747427704536668929775932248379059531850885771610606094617938677145883677197562905191938900860268838422287219387340806410867273661732030851780403710462627276406420511675062960157702927932048543199729730650113851300167195761376826473586128194451545258770458876304102743259220454994092653657156381696907913563354546342458345700425019881147348245655393616963825013892166250100156979393449616014865995189387047800834667936061497301152082054608969542554239488637339101482338228260323496030064633706041791179556629048353739191111724655810404749986583373897542567929013777417738156575815115800064359125484618275276442783418050349169316097541244127861166853176701210495710874921137665099802667392843608288186471736649439325971929154656909157481995874682283696717210435907032661069752167773199977976174189738516255285417814285802517895045601821863586609690459747071797833945315789033314631795073260660740719189352157548127909108514991048577187250401516962041459122894358026568237065313449306027321057386683384130293752995246341321197240630027814847924687036121624184268280725991103252)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [10323620372840027821246213375586168759306988884175793053423,766336931757089994528830227534041614774430037365907226,89161324145566682130261737240324747130746979639086,730409567400471344387800761116900155961296116836622127,1328607263349970425020366204311104402644787,626986253295702479126029676638887189045044795483912485314331828028,528255979856430116596731525685446402134992260440855928017320304449,864231978819395,1328608593227221243057187615498582696550238,5983515176144661253224863835069611013030784813882768514917,49016956322977066636787580720982872765127397482452769779376054,5983515176144750674011629822862657401477631881598607450089,3120275704899512549820342441961968513299263135007116115184627901254991673560031231]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 5361233410390746980495713241837918403240012023518382221365622495496561450973781052805584248077931370495809666804959399521621556397542426981692689382655939527759066500023275057288715453671309456636185010961159632880079832977780143378031866091822438974804770547739060577856559821076057652543208959161290399559459168016593844396616431291331877147224828316250806029962160101851727276804350213830410542353645250942768447346998459855717784937507237133383632572307545282353160742533017087026086463782332957579143280009509106402943529306508091328823835376540781699701823207085452037854023699007824193688711934991535465010748414819257785017812063751346238702265214323359731071070527306107648348468309828055811619902145472694576246861500053929339875119779345209074960014920852455116003852408442531086393103133448746985006610370717096463645171846217266515281112224905240630901647198846676393029146117084845260226323426957927067475645232182490070861213216698333591658920874121440589317710032627855264362641241595577783693188314637377064959737928152687465653214792896644221295989189918433165169357308681071689707860620029869029840402728720938016880179559820233058741260011009266765230763267091202218399181568803171991257707035039291475962827614260359194441710440520750634338707242758148920061219012011633476523720576814901251491302215798843067990843783650291968982879069298935725918954283496065773145366956172504067228807197373379747281039075883088082031725517446602921761736431917139372199714831817817925377062522627152685454200059278139062606244106370937237165974417508308526471775264289954175089136473121667621687209128305097659333349646250963774716524870006143250025042640910766689235580064457428383224423800378183095330568857895166561440487842646157990639677315285902222178784259458199384051256339865669278838689456638542560744847777373460768717283772471883541184334129451021972633954004738242006234879400013736428614026883895842695190289687799856754264651366469434505632361699691494170081612215425002387802004430208076561360042722043958330083517552314755691073825511665454130083632066220291494869197592267847740463353769551660766036089963918840070786634004956440285435385132556935840646152831657806985007957540521539480221471906000652501269727426277529929681753850723312351641902806447399192233753500324490680733376567393074794761908924427174989885278763662289599474032482326718951598760346119745446271039110540149204013489116538039331125270862625632037175156229937423632121016312369389759708668909164247411443090215398815711785527437899794744689762951190590085699990449209234454243881233170958594814022334359884459914869069418271104344931780738452998730669260278361923174489228059307398869978811947007430017058175046360588411935309775986355470659231327908794205607662737229372648751104034294072942790063747129146636161977426012692706884611536555837904313372831765040160)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [89161502595101695089963855958335153358011022336142,227303144307734666426671503,1328607263349970425020366312522839785103832,766336931757090005166062044697716498495734755678380508,2535586537648440805375996289501,618759936350171741441129772943988474758325882386773553850925081070,620404235066417654957409799907993173245106094996810757258336952824,137392037859806237268868141115276680709497628287487]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 41168638454525775447701186323203283234695700091692762924837625288852404523941107761448816641742352242704076395781254013471899876258310726975973235435490479165687511705807965934794962033583941287331246020956754038158850765814910208467671019762701868307626887058566699101224208067121829579130785942033408701616572639308197192749684927423846519046912518342726954115076342536548710009849091826485849445212112464527336770188047838292964499761789327769638881379457970922073418005508707356385088622813643289687035577376283374373299950836891887054569864649958133352516222525129223983395170883762821462194568939964967370518369796781596359586674567867068185770619153061345785251660407612677984434453582937313766133519517631836990894792675094437235884060321752123546040445995671230409210048964076047257090159810911417620486084036775292524277076160769967886277110633949299572519357949373096504848417437595916115157043864315913802694804518570819486048432968673697775950984849153714315138162219349541236240608669766156290378631971148565123788116961879195577828164040014469662400740209452722171009347411984152826700748441022279404369609789140822449071174855707980648027072600085969272012948806470151452922949329277123106492598667383669863155866840586363764884502466552866917712192812874135528035436957010417311079342945849391223637366684035263141755489929402994801528822111482165089396974063448672629097452574184223584138856456040463817103225232983699698080910465163079017504951607214020661126471102866292848504398692788482172303815985112438841116645736629900051572145374858267259740208136506995469904566279877939919692004106087821690345844976116371613795507513724024609515407397823642394110657799650824447177314171988858987256264530491981877178526452205355662881780716202126484372750827658582917501160957907626161097182944513566057158623596495031215918443389896002165590552273384250120987485926985512891309433225197612546008549524794685907198537773965744972384234607588834328220450904465637233671112368610398349811816574961996158529322756877154603892502158826541350381885864057946452293351438650436846491384692946698266906796044865908209998940071624315936188913476454453145507410142885697178049676006809670651422784064835411346943047150238723640103157120668713485102012973382495312872117659927074412434362520225303152162096923169380424519340518518964619087424987021109138433392716801972065745349305522939085046811522735724033011980693529830369865233936059253717869278070245194128243068105974114536443018092807485739361704692737096482979913310284331391496108944791839822406741975310144827182519816769912797238702707584517921361956290977988990862895445293659936146304399130017579619569330291545279914745562066885721345485244185668968315185901633202114788813757123960728394911153904585523584064815033384310141)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [91354736283882796887311340787575538610337055924982,162183503826900686647993921421473375077,766336931757090005166062044697716498495602812672435049,2297541233840001668048639161418204550379165559536213492593208737508941122298078067,2327238286226584606043678132479648553618408446968827315564020470971718492748342169,268409573888082134455542697,10883950701362957721766836846519454298499081187,730409567400471344387800137116531617682708951013942257,5983557083243591530105256820997471490706292398106669376502,730411029259073086176984106096813048885192027064394748,11106996269625819610234581479875573908805510143]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 4662876121693769911866199677610941096074402475419492079038361126221472701316077288389307432166230061831210216959202476357214353916904405730565533001110974150563213935845592073146855732466301510593953570055903671962094733820776728000428963499437700978284041119097044058128069825974813152927547465025626205974320986004826754137576242801162536712083570032306846524315771428865463892890135852503918769915153523174211369869924612648028353013305745216164387524347083659349368489289910791763374058061851340247003826539717192825800321281864778586060568163138518787798207134888073153299212160435660048646217799621708529450407984609056915209136953319698724185718022922052980188744388435658273342373708464234329231553843399111161734971503310484360951486442530365535455422042192068972745533717665062947496699054696987784290729989224103012025313361446980651029630838952768991511924406102651439484569732059078645975277860390614885864922151587652019928904482154110549486648141995810409035960154657296261120122989935616416249935774893610424584673013790224293488921797669916817802141255517442343662641948127347375060350675572022949620808304470272785231984778744608487406961114205222231807864363233331808883404619562470693707102555314336981164240694165660814406430061286729612397343874530801097420339623592740815165161912460720136015689743607599108111717423558880312064191061418301704882495783190071428583791721807940455218655059659514951067122909305549162204229395947943442853576152353517902871730263284210958161178736840674086280003223515606087389568776877196170788074440607868202870515932883913965750671062354082931910077967228588478993716357401610696441400569704467593506988974186452352017396901131889320160430836349241011263044213688687178661509322679991295939871448892455606318426653482953097325151489043763746485349885092870693295509925862451047409052232460084636586374347631024134378672182366539075084312717258452212879340178215430431371351608931470293843844581206417973040953606218376998914909702091139576288023316648325635178287772095430408001705546823786130928737863517875110983590291157874537793690575689404677527197417998738757346513886487259714406916231974490057698767664823417282181051604234180202541204048069345943681639406353742550795105061320643449925695346205714034410480036459590356047309644956336276236521182835689550774741970821709663961306223142328247600342260949852488516982114178165181423879179036540809260941295369662456765880714746192843352121577931168142784101708104148177231953760522080610608895381712420441628175632265570017437461436412148896695848337171035048791615853447294719960675068097769727573842695532853306246921332167008033498403748587908201733934083089930353639773369687328582878520226678978713788906353226797876740756990441475924690674589448550700221468370795146304733432869712711463064956770359865823480821771392476565426122917284585239523163736032)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [10883950701362957721766830353247519355278615661,10883950701362957721766831533857161070148215926,10883950701362957721766840831016174219762230587,89161324145565349656713881507506224257400457553300,89161324145565349656713958880086989288761482700187,89161324145565349656713949207794862555400460199365,730409567400471362998047595410475214573281445403321805,139218914906469865916622747155728808223140249232863,7601908292262209208801789055337440179337913042530437326312,730409567400482260008183474560913815891539866134930929,41966069063206929307334143470433246550473179024917884428277815621345764863]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1037646660815610365342784344796537690255894562993084674802424385040947177411399204925733453750519643822625195723887087274193824389039718863190899683527560286377390314986233110087992763458065731257884875296795903527267118816651541426167284423495589652490708667931140209443123539031782827613841585655922850732116392630487796820613709670629842198988873399251748456554989520573115170565841552214892611514346465261450737066471959279011167403605289096899934263134110502094582295181877744726465403414948582140261570612053605604015020240388506097404025090173214842854134449777694054354043019828413288889952675154193246910157508530465288033811655687330421399971685326751724308824299778642135555586755746839297970404740802320142226417693725061189676278121913617061225276667244199875578437107183038017530822454697269703000987693779180968116531077688071850559791412041314469278719299366987101488692436388065474905047979439038420813342822640644737501755652366279941159190300811745436345952905648339306322236139110716617604968845007718814470163071793532619413121775069637350433109077387214300166382298906562382566979263259341903288566044168372740840136361370942355514815983615593194631166309366589335768716378362006101306329471949166700502544575582856401931642382994037011950210846217869030812558314197523616185615156638127883541052530494440587136050597025457909995419952835427405656951650755139392290083691916576405771786962194550720735460056844713763533762158882011986379482784563363681221922721265193778494967017424287927475783219473381540666277406807671093677180037597776177978651500063687493920571320177359671297721615475074266343534483218400595616223591872406983271903325273562391207386726997419643910471958031221842414733794233319790209681747838156212433801681792824435808153690763746148421175990783502593259631471958703417400978456885562156015107714122080974394334397524768707263856530707339611037433066217703939062028966634202957901583628989093002332558455707112311175801935831560923650628100072978233887382841212905657609603987984362334712432958685986194220237794585185400393564326458595555202761867181715618594672705644223577953908834543241945193467066253373754453020327316457879299983952652999011991856348453530569985165940806570979617328304068534901894536372686043606701266978351181960771774266690351443952595275607757193039553055941850495676161514430740459428072426530494152308420066184929076274593237706055636278410449801846687414266843239717286386033522755318853049032088924140911624156088001750461806428159092637808851654380702888695474484644920795370367076228939984268327158853992394451005521454961011861437826505165290649959640751850530736828892073124891841757061712464573015745684735082423318322339322184637738944155557731048936721487976271083079574676591200571389)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [19797790994494712725585176963212870]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 71 s43 26112 (Replay.Compact.unpack 71 26112 1770453036136025688879593560161456035048412493608534810152667357753949564953110100574184072582238944825235885220807035500836963310865805842133031116094215141478371431446357732045258269762925617440625645946963010104626028706476641917782150740315504913675204421371818177578214703151140490154929081219378573039419285209791296785393225733957773576781860835802388320666726777381712366552)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553459348820897201571307916541794980396036449029042721003656315928576 := by
  have h := step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))) 26182
  rw [show get s44 26182 = 28269553459348820897201571307916541794980396036449029042721003656315928576 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have bit4 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (28269553459348820897201571307916541794980396036449029042721003656315928576 : Nat).testBit i → i=28 ∨ i=52 ∨ i=147 ∨ i=148 ∨ i=188 ∨ i=210 ∨ i=218 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553459348820897201571307916541794980396036449029042721003656315928576 : Nat) < 2^k := lt_of_lt_of_le (show (28269553459348820897201571307916541794980396036449029042721003656315928576 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553459348820897201571307916541794980396036449029042721003656315928576 : Nat).testBit i.val → i.val=28 ∨ i.val=52 ∨ i.val=147 ∨ i.val=148 ∨ i.val=188 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
