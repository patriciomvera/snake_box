import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
def a0 : List Nat := [43759800321,11006676995,41075380229,45370347526,53960282119,45370609672,53960544265,53961068554,72572331331596,178125447532557,107760998453262,178129742630927,354081671974928,459634788241426,389270339096595,459639083274260,459643378241557,50583172648982,59379265671191,182524567982104,59379802542105,332092513292314,464033908625435,340889143185436,464034445496349,464035519238174,72574479011871,195719781322784,125353184759841,195721928937506,354083819720739,406860377853988,477229122031653,406860377788454,406862525403175,477231269580840,477237712031785,85771840229418,94567933251627,217713235562540,94568470122541,217714846175278,376077810765871,499223113076784,90170423676977,230908448968754,107763146592307,125355332636724,230910596517941,230912744001590,406864673345591,512417789612088,406866820894777,512419937161274,512422084644923,178140481818684,230917039951933,178140481753150,195734815412287,230919187501120,230921334984769,442057099481154,459649822396483,477242008440900,512426380529733,477244156055622,512428528144455,512430675628104,24430153801,28725579850,63089053771,63089119308,63089512525,204530908565582,239715280654415,169343313154128,239718501879889,239714204815442,459650894303315,521223547293780,521227842523221,178142092431446,208928955142231,244113327231064,178142090596441,208928418009178,244112790098011,244117085327452,525622667874397,525622130741342,525626425970783,208932176760928,204533591281761,208931639627874,208931637792867,200133397287012,490441517404261,486042931925094,490440980271207,244120844341352,239722258862185,244120305373290,525630184984683,525629646016620,31947657325,33021399150,31410196591,31409672304,31408623729,33021464690,31947067507,31946543220,31945494645,33020809334,33020285047,33019236472,26577834105,26576785530,22281818235,3664450022650534889795930886268,66310475901,67384742014,67384217727,67383169152,60941766785,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312835670153,257312834621578,257308539654283,279308438048908,266113761120397,266113760596110,266113759547535,279307900653712,279307900129425,279307899080850,261711419117715,261711418069140,261707123101845,560817241297047,560817239724184,543220759761049,543220758712474,279309511921819,274910928015516,274910927491229,274910926442654,279308974526623,279308974002336,279308972953761,270508584964258,270504289996963,560818852565156,556420267085989,560818315169958,560818314645671,560818313597096,48592687279,49129558198,3801304193355780283,3224843430313758909,27008753821368175268033,4089534573802983622,50203300045,3723878398533872721526152499407,279293596153926505996030168,472847183614169,2535602259293131206188419682522,3050512761932211677828496658654,25475914766627096899847910121705695,113022570720,35568925878272918294756,34388334222364423721192,245927382807899233248558364260268839151,3070233960267881539989504987379,103893209332,71143887093,124232813446966944188149453422171183266167672803583,36749391391605304529154,567357127332102,43491332362,38960820608334628917516,3603249178610241806,39551188485081317937424,3675315566593610002,39846372388271364215060,3711348761659150614,26566122046600770031895,336089347386791491111817496,336094069753274360757031193,336094070185619924984598810,26861305980577678692635,31583672463447323906332,31584104809011551473949,340930363831959589640278302,353021097515452191936155935,355432160788891122726408480,355439244338615427194229025,33945143970446965805346,33945288085635041661219,360275537912893099765469476,34535439789602838221093,34535655962384952004902,120960507810087,129756600832296,116561923903785,116561923379498,129757137703211,120959970414892,120959969890605,129756063437102,129756062912815,47815474015675051315505,47815762246051203027251,3819501138447864117,4107731514599575863,48110657954049469681977,48110946184425621393723,3855534333513404733,4143764709665116479,48701314078768254816578,191337842970947,200133935993156,186939257491781,408630210234900743977505094,472847183614279,481643276636488,468448598135113,481643813507402,472846644646219,481642737668428,226526510551373,235322603573582,222127925072207,235323140444496,226525971583313,427975384820241810414702930,508035851194707,516831944216916,503637265715541,516832481087830,508035312226647,4305826106662457689,35273327472379380404571,3070233959382329738058779529565,113023684958,3644649027093734715112788857185,114095001954,4209129124560900398920001327459,88860627300,128159419940173982030434662,3477198968454582631,106041807209,128152926073697919178445164,104429883757,398962198239209832510427503,102821106033,691532202960220174630412454347890863542646,91546620280,3060328026086924428792954491257,110876397954,113021522307,5263591170488516853157416240474555842886439304,3369048805726851465,36749967911727208599947,102822351244,110339461517,102823268750,3793203041324257920268678074767,2535573241088459279214689882512,35569376273417611514258,87048562582899218348249492,5841858906835460724707835458883991,3070233959825051595829419381144,4341894499788001689,115170054555,3793190947490656690368984846749,27747505066844585657975383476113822,58441194949686898069919,25151356648453666738968737533628832,309518217906306064357265826,83493556644,110874169766,84567298471,99599684008,1687878973386016120617348422753553040871850,111947911595,84566577580,29045579300823467150449069700649389,374188999774176999474284675531371280894844624387871162,29045668442177702254745893687464379,30830530399284500837764649860338108,149815024779071211435846041416216009612302814351813,1393964737909522940030720493297546774811082,27585225980556892053241351174525387,27585315141253940271372244104417740,110338150861,4139814160852034674340381528526,642530209001119204771914347996292357755343,253892851867369733564258814605216944592,4630248025539219921,102823137747,3793203040733890052310565654996,696978715322273219143025261026268733772248,84415795587345972134682132478004564443,85080409585238431989793608843868180961,111950074339,102286004708,295012731618618159744029157,30506011840789780536677430304969190,2535573241236033231813224665575,111413072360,102286266857,3773396000105323967912179667434,188766035016331081294621411345426944494,696982703330828670541331043375582245818866,81092076481532481588218929402447565299,1010230405321830141081739137528,3070233965875637697401241178617,139590177222473227047883006925876923121614013043195,85080734143412216745472401551610253823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4711851676642376631487868119262073783013472391370177437808873083610341242267135831025808719703454522568865722914086312029711789746521061780093855402086603675428876432526216911565663969373254206936092854861226537663912509064329802243321178458885681596579334295419102587415513283844568656603939689834370012178299996721365191010250871342010120504297340299692657005441120691893553481638804372127321478291048385025183147727785204096895173277945775425721203218107476239108616387727290746952089481940416883141593028953186621107910906014961938604828751913286775704453084148137915368282560049556801647367250421952608721158714136194072475055058130462960046091842731386650684260820878624734172755940341753941201597872274822656780560374304869084809939003458003070469081800133098593783997076378001889500347215296821781218968142552289860799081348507204730398586891754485775175828492131388832251063980427062225056674151113670815598118415147576122650903912828933701653443930765568644733876131099598122499081644233410416556823530325045473518731565294169436746771395422097528248669286885032047531874166286904532284035657955496377548076107306647634559517399154058319813776609582861396786128269998256651601389387065608204976977476144992575263118361973790140390407729078813640587117704381103584565657097942512104958095979528592319890407956484819180777261444909364344356029930260555374332547045242774853883472824852483996432606583543446952015751847597027904695109324562038481383472177489615244301075240888169902615832967101636860928441173106221630947964734387167922875163959145555549708108861612706859777981570216362695412957571996503056338681511574532025976624350452020233327915664089866028473276300006369385062704590590978763254271528354049715857680863287734898354074104619724692389582856487628685268115892227108106058109549243207056467985085522379660041571106175544410736361049012016446956305535803490980945756892940210018474460208050661613509931549405638358720494105583564217843554567638117418087726826707770442078802054513473463393158959455389210352422721535196921587608129968664352892505861930588876384841448543842233939255159743826211395826175344339175940868856646211837280075447763113890037484001599089398258576581009786825628255689297017945544932127200472393924663367957506505416118044920448054879067013014988200995074904113325109595662505186671349495870454254148192158393475639608316561525357135063115510995039756591219461091089843631306780269621009004251065109503133940141774496461818108428118638678996095444672017864644653912305048919558336992705456287987706097024038454491010489057260238861254793677791065507883834777377376772664566086024095758964874359142540922949446217210624039280014786251329401209050246519890300037450959296012731131211400141243204702055116859160921321609496668528775790309927593908863898173034889344831562039300232836155568086623595730591812706392325394633117027881233835692486532955820509588506970078220771042151553650395779997377195680635987371784930711392096747497904945368976299675794748102875083524138297231094700398664494145881539535694948389731630267504087391079792662577004338056158743610882566443042915829543622522220117219980167539572649574202332589008763062066596399212765867810033157510991114878108512489367127211988780203129792864444087481840260654814941836592545735179576686819886007006054335213657232384492602697031589342719614131584962252707436991852293393111820706158702918126623067764166946475521122992302621722956831508839240092209424657135129073088087385077416576668145616384994529319075539470612652257547432400813582508991940503912445674845135704942287557490844288018808715655468518107734382167101313612337472807560932210907590756148510277785287908574745790099001479203182266709958943149398813612252748688519732452148059857743976143971086672260800567495774746589156349309305872691527397295867207674489900784616692107575510586697961856371711446822480511873829772188962755639677937948845147955920527810124074502806657720321156103588887220605140190741400238934522509771828955867375541896159536600927412712603495948091394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [206039913584936920983415799535447380480,24989077542822864908519858592715265,110873252354,114096837123,96378524164,3080137487223749159026731192837,691532202473600847616202951691865775641097,110874038794,113021456907,82955899404,3119763660248158960301490770445,25475914766626949073676149126500879,33426678830970209103188902917607956,696978715322273234860389243648972665885205,3525793483219698923553518916118,30830530399284500837703066202313239,3369077396250104344,2535592586410600569467410289178,3477185776999666203,112486945308,3733781919438451563085982208542,8600692518713758092571375420576290,93181390088923672619565805196524728480099152073279,3837508939079094849,3109856503267827205040684044869,5575817922198589693134867595385537426811916873,84567364171,30830530399284500837764638853993036,30830530399284500837729454481379917,25475914766627096899847914417197646,3477198975970775631,23204007592449161826801109162463824,23204037341696174111842369117295185,3070237594866759871129879515730,3545602941995052142389607207507,25475914766626949163754738743677525,60064508428173338612311,3545608987804849924843509060184,4100212171067032228439365915225,3387146614605051960193750602330,3070233965875691740596769231452,158196793197132886264380086222286426718,1709746774412153686617185782105441393611363,3119751561396466806824578519652,4558128864218321509,18554916987880809282425836801972385876824101482,3733781919733707576651456385643,696982703330828670541331331641142769619565,18555559510109817453162122857941545811464327802,10972658171874111911096998339177421021108933291,2436553755751270367225032512173,3296991211688792763,11419206705730752361392077793995639194311725774,605617592745769534236428224851094515653044781630800232179783340905,696982703330828670541331277584759812526971,168831915732862107413519435670656062335,268409573888073368427500416,57850538824968112935809,6204272356434132484782256954757103619757124818532339454851,454574852247070194982982535,268409573888082166668006280,464033369756553,4035695889584264074,253892933046530587658666920029402665867,3644748160043960782833118090124,939964052963605136430976316860694142766222832213169042,30992789678531565876414271964287892,5983494217845851321697803080925548285696943140088895673275,401545499710206603929517487861194953534068331680005694234918032356,30587745602407367548994456399549418,92085576447106447556619833558996676230374686331890,10973224405721326509803093583754330665767048185,152871605347069941133052146125284742139,46162276925458490187821734203238759199235582277607329105357497431512486911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 622741964179146544890830593502512683505601531533490235606598936323480652960481545959519796800618061501522843610130761233076427025033316135661181267202550076290930496750386385291631531949184202681445614795006652353658912290533065624895917656889031330998318644827059046895250599562604144158709790793747888573056017028214601994487843223235655555436188124790326978599363502479968006481704995569644213580331386135597296983610135435001294627252969601384629011927274395163370069640307326360683782361865626341150415139916534750833453680369569691419967206298926277973874896155724368415196532225256461476066719578647543227628633280235084787954967335226673938957506056663171300079242225249481733144256914826999292604487881512448308081937610015737492044396611715128938479681352323749546510807934893395213539305165420154953856434008429591810677838378994940342241966861504582487621541840319743166469974927155060830904407698771678351358337832239455937381728350570883078215487898638859070252351906755885789587859120779724881740798063100277250407148292459924087030261610626387761741805061534230568865630847772949221909181406155074292952442734735736412291912006691117625276154834342532393891782910487619389564668459471368950768825162558265743362657755098286344995440529177209013710143197972277984081226879394635971809301775612744269116668100939735560279920035612646630754373110133658388521476438825604007980117782519200251792370502146327121082295932070770200329218955103256102741933630897677046696143395087067948047944450767169934148049897714190785657246135374595253696612662361539272301659363617601311001795898819592271278469080469665755012004646366420210184018223185758611459122377641012350685030916462842209675976802778485685612491149607248810403680687418204851318296312167799639546475284017698949928832924642043159714745403350421583198757992672335088512127242829620720515048701200867173204409091030562676909327108376049301387358289052424108433008624131544123793021526847359574340519191896387346001854173723044314464477415102308839226855992772107612974588516835514641458452387228028099569899270075562336818279859154375783855958618163859551680370518121873663120225379748485596707904683191029259039967126545437770717111485079432620110883029505192868652841651204219192638825869042646966900297657115746133816489950129171873844259981600235788189318446547260543621529840757353058678130370630086325845482181707000866082821680319896033854716519389866457527720023498669512239046120146654906135292308907050987162655343859666051384545105174128902927306885249288898309752898241831882793567351359315956056639468327054784456828377299316069731690747931877751334425087191633792247013966941787590060465475788810103069777948396280983836710446124119945415019038369058200604103673985300375878661105737391694555831035333174190676478314113268252970160365082605966325464238135743417974084457730902890422538479100496965795088039349413663481177600751269856827255226121098419364619196990231240242110168003908042)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [304684728561435145441514528,730407009014386147668188852652044468468851933117846609,7700185565362701071477117840137249236778696047355537822809,17039816676437517644201890550110716361097057425,130809660115948758400227298867712895334764616619230,104432243935,1049889223475800544010201208033,110337496370,102821303603,85080896363065286210804340662056949049,2991065041759606170366187476294,36601799413621734380872,115708040521,3179184781248341435964895008075,4161728521779615052,149812348205085296941015251773966008603287118943570,730407008880581676477005113802830158832961764081964440,730407008835958398703296683057277344259622080793712060,25151356629110853625134670737806814,468448596137439,272509021838675513879512068524073784802,730407008835958401362320948533517701793754106502747637,5983494216384171262071758305531687340025701404311313880572,45278745495679322699028421944657051800859430926879418572738141475285407231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1429623810651967839875338499596845449339070314079393818247405400356177019450408076872034608154882461243628863319257817355281373143664131005633607016810343385247402211046227396184236737599746572165538683426438541587375353479109170800512355526489825768522831319852058527827669738806064065866341838849364920117759032356517289751998125562632168042960886413379668230530602305363680157841010915309138768950799318924751732054012306464638122789785218803315793739900835945181923129493436911924853620420476527785760713296805150813199901752753381710123109339637912610306208169669667847001728316120238028088867715952200679230749663637572348623440950421332897860598166410970621495749562128982773186601947413560652023286698488635696739852825758768064425817463516553672463216392089391250356075607283617607548334469748372333550254261685604186397139181486431958731795653673850332725038597930439584950720388375847354109346412151233497125306649693208820235135463242680870888872601678111116359480873426207544162624133367175951787343241509738124879187426705234139441446153200942334147078908994007684766222800474789148817616445449620687877119634365159418564079926676522271856771454883616543458267208149899508453384859755777594677295730944273818836752637937137021720127105607560865244752073232651890986917337813739903978852921487772403295090420615782948708823582069415222043739783290860045657480275319760371020170062304377442297437269436649433054793553392976020539639306820076083631356516891210085951487787848011360979589741269051017669198494424988474006752988563217998559523804527626521844572004764452363364452318369792825276042246065704691455565023348157419332547280165453870153708898316085928366276699820575680189328505663999364571935549072615388738295940436686562955577960230568495303651952320563567900181287774727577414937067836363675129977854559566376946477186037413685593601169118946267379261749134890648706527581532606844064524771136696464963577947013867960862494013635376461689103580673720909764901411684390328689638902380247872799156443638559198158991709218312426343604638007589715228161587850030479946997579704998397549629226074960070445773334516942249041888022834111465634651816397908071445401848315991496517983580768876685485851936834366453730497103184359802117297573861175261980830742208492861031720444938389555100709374051756889004878970933717854848889978234664749861841913111699798636778049233430989553073036164065605938908819356985915245597829263033621322799019614992049036821906639840423495915664726256570983221083312678736651890436616783217761724595081971963077105822650676197846882211046425461723600965772047503391571834848139299832117619091253470813406519013843489958599826453810770064517421974322351504087644695744612317573210510274768900473341779917277259515740980340054606265061356)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19797969284462789789188842072577542,89161011820795702966711020881015300799745860998781,2436495720376259463445486737025,297423793991242609478047362,297423793991224984807085700,2436545287220325404174139758221,855429173810831,2505888063160026948810554971805,866424290088682,730407008835882170797806551542114874954645552638105323,36306507265679009093357,10304672454430535894237585413510895,297429844631387378439132912,63079919992796474721823203810170675734704615344048158765651718,2232337407897719323949993558984027379046213,10102941012396775236469021409526380253584830844166296475594,111949289419,3733767409819642805337719969741,3179184781248305400570537842639,6032632855856974450451978488196520069927625574717009598450,3109852876785516261938224764916,384511310604070993927829929885555403500641966611179120881451391354342504470527]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 62566936179800436276029784603506886038802778036972890398524913384391040441851783326347479213662225864289229419105086462316968897538739104288225591245240681209373675827899648121969699555091905819342212589410367003006374513210850453075140804397697389361857931972179831568268866083173620476038341936913638446488019266676903553811960244789037275574468607932248971915650974735026425058287410564546873661099086358244155603727538246762031994289864058922388895599643228993181653612268687693511803757941817677165418946228496386553762388914402241603120800677982196669257954012916590434219280578657611129533017525392577216961201181241367265623388288048554923991837473780324573715388237603581676342487726217026192752179340784457568781227893388005627620613617032583883795525469601874737744155391748850068546928732965174475623629078911930924713838906785774890519366538198112570537327614373767716266091875826728619052004595227411857268146279623041128810054173953863443424339466936209327430708260962764224132685895883712604344940295493151340272637697354345405317174938025265050981860433847722994944175900749141107506108844524187205543630750191407232079944756571343993827328469742418653583140451376785034487614447871832360835703750255788396622113373683186062409008891886371571937995283735337274104187324051752470962812339730849302000071199024293575664192360043370217252480318421827351475503587999029058270475774732643369475040265565871488249036065576517020572433097442397919536840352335195368457724395275435949800241582748483196660756086883259424581222317343323465967882729863675762845183211651527238522144820693199502539395514054217639409517648406362842277216646705747725500562295271113604991855865696186375787213088551185725191634833603600686679034596423604500612926069886617677438479051333355535032035156581871117808037309310780431821529403280863635879833497657621783016543770125714264677175249243979720786182845702295483480947194333120972039147413363209030168527470835864220577108881214909764084566745540335500456476572594255740083835610926102888674807708147166510011706054867792797749695859852188158151666970529002551280656204543919487966437878976272766524756234059134256524709862976432755815182734032999472369366727119730013025956854475747166908811645221684260043872124850370654372215088796056251436493397312242678536850799081403636142451751129017856201857407586947098749278595679686281511876983317018373687080124090866398031083286705460313741140181950896530591695030275982945065111725700594454418737899542410684110942819936282733342798032587538896264027866356295027818060856788998126239634523721844709178676562781076209282612958788532654497251527477036556711577343068599958933589432998340531710469983244047977682694675357742206611850511033826070159220066998001296853730521179835107214585550193243394050356919948897)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [464033369757802,25962752079892577412450068075026669,376077810211066,27009114153335474854139,305894538959964214262733057,2505862680588332021390114822486,107114895725,7601558056544010830042012874763937397582885580304596670831,33208048929988852324742,309517775130387494726539663,3109852876785516261938761734544,305886127208499248432322962,3441152579250166180,228505281257155812193376686,49417857075648732327682991474953561723479575801340772855224760,10883912575779589575496413581700822696341707193,51428221694642492204601460555188399881127573385900071538563517,308313424643772492255566272,2525695102902987069333284624838,9244396270969232392614372335576703750775151748446495873505,19960178992908758046963369266321892,1889955794264685249947140916806025551172700756528341135283817059673031311092521471]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16242199843293392686462517435588566880645335004643793525306387435411054361725265171647513594116380537368065901380335798718273930209557969200810432599960166703284134346127896083992099652550594275535597436296262431398429346327251535096225832998973966417772084774632324994142714354310021161747129441971074706976250198112718900266259047093988957916805401964109935118489084696230068934105406093359061120042749331761628314331041987003656385041327553439421281510847972764163628851568408142892485565483316851117255938776363866460827414648590753882245284871622977876603482388453677186542644144642671701736348747973864657060130993114407454029846294892677817411816187217535555661572002340856185547562246726344914357638318939649372472378135671444547311554508186323196192184322331689567382412382132160692259884861446506745487377426412189319787375753298268496186942956818846143384198742759455147956171663858308166355231724618398802873247150089847402449074211561630657159335772030553772193797321565386931090679190778860912453922356209417556658925740658841878530140231079471627295265463068406670937310422027989973729427745341440565924562056470707446284315644657206179492674483487311214052152134119144188977237365589900445681360206674789657402002419973670580173298926189173016466405275643687912187177574671808605954913004817382873503251987888843231275461839505305828218904610132025542916230938461384859985910392228612894870214471638446072920318352626963949762431360572211324986990939300626360837310446506091676733872220120666561868698971829712616939446089617539230219922903349591261853736064739419258626630258176376556415036988345533360459802327287933062752233201425815266512689113395597458170040513433113396596246366001410851536048936517836920349102784901720008529736657489925326153909792113201026500855070803787162231805016320724832953877361354792522201619648678716289047346914769927965123954749920458963739032773813247379317982287670455857598896240539275681324800933129578751079761152263893197651871036291254478542102828792485284188094201760349386429198800272772832488512157147632038052814185228335097883213736109541458332304291535127141094331878473434439631181320660727199706123233531688913043107770182692628998355959761978534322613967707445933485445523731956446923365615235093776006944764874043195023233710854739443481580003287546181515470551776147605255976200615705733579198039887009760634637883194100036119572998036632170763744659788245681555073137022192602462998617671455459823419119423347812787135509081081365066359331196874636329096625723651887542423840945564850231654047943821339375930338423950684521334770337038211713502452469823832405928943374333842672166317480991801565153705152582219364679707859718134136003690869888654275090903206221975566079327083524646749567415683175782799027761910832628721125477441933014336762261289566177934406451453)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506833841438789524410717720812043,204718230903052363757465833209963911697,51428221694642492204601459889113999120579524946407247557073430,101210692129,3179184781248341435960600042019,19960248367123705682864207402867240,297422908385137970022029874,3410838096533103675255411757842841951434273204209289281917538253314666,4594162060892248853,111412484886,25475914766627096899854511486966612,25476548727336052450512877645110129,208709485287821148207919912448893033331,763347066031253096112480890887812674291458777444948876,2436521108703933111590645635984,34093384488766841527186,3545602941995052142376185437075,4594091676042730394,4594091682484394915,11374420039244418934653305334884681424823032749,416362072330644262281614810499037876800494310050876127397379218417,187012601203712816216685244648089366789414363348520031818957050152753843822147538699328510,30506962687544751303689255140465663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 466456746181942942567561357461805528806847678912147570110266765387403137689091932211237763211603690680327584992813687516550962428073735692269839512044867632879089317759298607870233184283662942700422568071044883754221929955897682599123847390133437533924127052478760652679505982779517808373089498195881648365869007400772014486144499202954470991670226326284159709561622068431260727039933782854176429069829405595727722904067311960746234736907832507177634078454605027750507383375248308620694013574118730622598338666872963186033976314966551331520204999927470848228354725416701972167740591410354518022103613123269821853971011772727265683387122860962644003731528433899809160648804292228021442549027985909685624374306633848424437771170242494758319261574133895504748000983314814843570831143308842047765121163897043444387717041849896531089251427371226964610963034099559170457822375110479613983686429564196075203829271532976779288366758742091006670170329196684033903200347652948248462786811361263901673675166106399546654910781748027739175821176140622082689465841444513752333746660091732306975272876633045914438090789571768093187193728724477953288088864953382874519930913369473197074553894086851316656700659639472746077864250714001724738652045260967916321011536608945125592417494160888939136009444082972729650180927716355981104371666671621367731566402911013509820580923988264682877925785755924713687874503726263309442766312013882701798989670115600535372705768964209787082194253457149517664811855372721679995969915998971611478018200684610667400384864105526683331142786146385359229042793828135763748465868950506827953795452435169980821817370563192824044310334706451020225634725425978838920530550906468653276676063498304693051161386035780100021286971633139892884296430147596474417179195797995369668769674254846536311785438676227707847754919187111789606141103201723251064335483711950197078305038835010536259727380141291564879465686756156484526185489791541646609611978489006918057732512281561360295869555709371777597138569819275438152013563129742230827191102497852963754124115808697178964510257397685826272277002395843322029150572823396241086715289972053129473095770574828683730734194574705228649541243769789566625153722408207462659345548904425830651974559533880802824656420930640445836797927744435889060507689689597608419904328011188101585575427989630433572292360966172221247117204560531626074452922170172988473707038973570619973630015906461049745487680369598950559609387862026848608183329055653613231053929007827382995660089914805171566075935639348977296245857779522874386610518592174244863163972232887519346202323686453013685206314261591867261131916340221940604847266931238356801982123965461857715919681808291803731009821098471996207098962131082754603093611477387793938718212578313134504470206955226922117503556475935915330435670165427304)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [319173093982479522598755392,128623920267084559830782240332973500826088066686022,9024124031179002899496432360012724344904762326630468951115,80427705902265829152585056978344516686,37635375470912281025617,19960178992908905710994522789223513,29856974723800044570508589390011483,163513786597119098843997202903796653156,23528615266908756793070460555336806,1125519594793703848458850729883499245504003105424678003,30507269711186178832010646824688758,374784861645812063100148991,4594091650541493506,19960179018297233366617299287219606,57259990729454504123799,2535573237251068084749592993176,36306507129339567250842,163513786309909755584269165821314440607,89161368752500931068843188378732234530487054278048,101210299809,11374594284419803207325071620837535629154622888,27168563114616599289841028422531030151021814393624749352079884184972074468,49419328379133616586062274277280630219960974472855031898873322,8211194351804049035602231119158298925486996998761648500165517664031018555600810791084594385821183]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 261142371239490808717477220909591970563971724891473441519222418039185060705381159291966454556258864854680365649395190121730572527097912849184363052627926408641824147187224289012405910172745356878934776264351341757394586968310464388707694752257360872820591072574040506030448754008856271205684837204176875086751273768318199900196155317082113562710847746069955008421742867802341501812362844034728633373237595444565493992927028955199979401725893070359993344674249937136616102659516785930304786578815526915253083976191315554054375712711114481463386220346993101983237937408788161056775144051172640156359650161462325446752157819760730967818019060962406376248877973117721420366642560030799905612461119660426121297088574995712852780194209917241264037227834388197247594447174091011168876191177471007331556592411564313547754753206845590753209335086412717618852062174694937187015734763895690672805938242030156644062502050904543265740838010497382513760466396126872016065957590553228818255110874362895610160086759205171671118548758967796005414351121637426492845871913182622503256455276386562402844618579090344265243759196022626313014343218509155663692096238848116045863975232258912381420862335982445031727264226735848573740978479294976383124388789832617632976508746731265671128228322531827439723668228666987722604263349551970918534742339138931619187590646488019948327958490218647056070112560242638832607135744249608264639089347495948707515778234803702825693543631534770383790509891177989001598827031549508793121155648210492521635054841768178182568228232464341801337173992298098382708425156291197155346695184728277650133508225383618454767555347545503592988273418516867988410043553776085766833524425122357634200331678386667797065499926350653165234711162205201567995967796862898518315935968657522801061376783837176334379881579156870030062592588254306571598341754676241301429160288286771770310230099542663785830106695268733277914342357513203297637428452182899916083361100726588550924144819079651241557836145932531023766624209465936908352198217144632993966956345731220332358701413776506561802262029986993528639432439767494261273156501168529343705535922657083367292305526547015471582463539810047232400873991260847641012324069516326191340027852786399255364999023149612712614921251518801007043796033494964596192890411541153277203966117670249314410029262452119393306378448198712394311582289979516395529697791278970426763999447431785938169736924219549966682394747661700787096071688677278723015443301384221852048375074089962913839728557138107839922791577888235932525638992637327472992929012929147629802116315079354269515307949637435235543951879966444124577610235470020140214351626839620080024698112991341399434274780532491125730373063466902714152175248425006953171086305212325169225142405052119558385947768807184996142536494442240)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [49419328379133616586067730758771660629573790744025892737949393,88860827346,419654286796020260477156204806896596991624243923714534919101751057,49419328379133616452257809068191205732822639047285044149133226,763347066031253141311506253361726897183519066226073517,3437804625620021888653501753936304582614172407091922742844742232350654,1039012693675765886043947435978921487094228803612873383454251185952226603298130851304460689364,571203815997872440695072084533021626531364513790383751042122734941449903664424681178580271323152787611640,3437807917432997994774008880236058466547727211127323348173546788397055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 49903323821456592894095941366085772439559578948402864208690811888284103374355803109079549222613508389435695441046110799779147260041290479633770248641663074852081996893650963955796576240270545588578115265467059512086035133136158997526639225017239144838605990919465850519938429146145119428266615156029771229764518527129681654510341018269221042737624094637615652986791450116066707231734299551507262949866248636565157066049287182191153032699733746368353368064314891011739773937552235552955497672025688419124189336564406079894517700719143904673101828245102841173185612761053683244488327457508650802629902692432714118232444973913839531881097729600917935258071298875460093950852249558625595023752787508272301945924377632148729654573711355346159133565886452894073504375066169548301563066936143902084188490161317167256682217599908081191790405733630881344759082556142079380607840045774321916688755922701782726783909341375208689489802566027082261247187346820412839163605202212079786347479197570102859343807902617858488732670926108697322427068215988112248466659543432463900193227999002017079003650737230641220362322497775099193641739832844432338704094676064723875332719554838091073644003764361583775411530569058222620301090169903498673941111638066264374446127734027127461479966668233068485174528053162349705006411305211732471698051809838180856673547995418310887356091530760264603281316618192738470585366573472504628608999284349338501107999381259656348064639512205708731148917310557290015132845236125882364286512128066572537925087044502993690430935888860051345465729972881925760024309614120849139001745739297410314367422534222515905255851689633283205802434716465969912962998534089386402185610173430917678050874506619945395644234911692117050023883766697542710852897925023157536445647536469025528759841772141606168444534722244359901551663926774071865338205370694242101301961024825014776966861105341482793134811619112330859016036672244991164967047634951622430073854399731407867740552018628731500522542592845309736171713272432881646605256986598032003858862897604642520647380016725948719766608529253738852748963228375981562125450928552982559187151250421034463082914349903519677100747017000393314983181012470218402310560661964132347077041825648658385170177021834441811531812919937599466122194782637450009206658965466812946257916344632818284003175040757660915775818741212950011564617575587815539206799622272789778526596612942015176814665198240481909408464369978838640141072241669123571552865983437152114966560376186296891781667635851148513077269626684776184766896187649494658747701834548815615931095526358185788682631923917074647690872631873139117592154819634542910990158084582411964165325139784533212138126404981192810427393178799213563857209380005878529028532335316863076301441793230995094267620)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [113558528189,50825448243628828133476777080166119557431167409788817591148748,96378265949,86178111838,24502240312974299003035039470788959,27747505077725803496247984981844320,10883956146545523812114646871170012501664244065,205376111140952781382079254139010949481,85080409565421719069190764119618363756,275159607235239617200023450577058013552,25962752021863400147132925538181489,102284239218,85080734083981416368874858088590909815,4110115682525797128192438837625,508035311673722,19960248367122820257127883481489791,102284435840,29938104376723827339110959797412227,4594091650541363589,25151356629111296455078831629246854,116243079559,208707051418449154710689428108804530569,25477232093217512236695176133124495,114097168784,18287661981031208285202238852541077901396058523,1393964742534506615845595420511252507140512,12283359683063672492459891936143217347251513918270846826545160392693903034893685736451502542594517,9024100084839916832070466011728763602378472986116326203872,1916635796991441788809743079233374026310118,12283359686047611859038326178962840556312080678135933609629905747233329589336682355709873694351868,766340221563234056518715867743129232255883380255367678,3783414369257986177419018445311]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 46459255559106398176736160785584561614677902231652021381127467200427006120084860670561333113885431958142130125407478083298003582665222716473065716770202099562854743628553114808570530749099846514683552035380715633979100628358776018096161990622063973148765435947833113862874906830210692631750689768704793742210149686451530199719634932237565882013787199504178013754961175383647061448515621224065633481550989759829939643699117602918351317932164972865511446089137807606463059822907457819159100856981414623208138633122125770490838985082283712636308676444529318555993989043715098988735458141588626767542811575142440829972575520385685212412854204819589839993847904775875726559668928198732493619294321058639482490373088984462291347775942397398822389684065424489538579330141341594150162907483161898224975928248295900224117714850846473725013600817308786209486083580169808390868861543084923502031028694449441958321243351207297323028173125355149181802946801735453380350322668659616879277916980120024342210851831852235981046174669856264265532360787424408540097854087213254579517934783596104491195262148085338730148588446257523673338616508797937139862891994178515288033864870716563655277715473908162270984579943216615009984309375960962904525461128501824051190641230257449686311891377513002456575282880512410419885247416956859929387051276581478290970910139498866880723631817627475318219071903035699447171115877580424814586516375027945922198788552059231511457526129816854411773806098649917357703535259288205633101855856194745685811027936467724665200067930328056498474681908618737633769884591391508800095135133294216759766727979015773488878586181155943567211107309290403387749459273302099914965436388024376907338936155654302545130980395810905809545722484164258147254919983968039241620478237121338454994836075451408275098720718321375994563768231987577734854200813162664699476533422299622429751085446871276135221813539441416166135878523725875350853446044299919737728342034922712948250775272652641332603161346043325853950743162882400455997869706291087535355320599341066075014141551392805939540002710321929580614757860838368666284105041770232062365713659648321687167397995776199220202166781385049934288605079686347776273354885486525776468408264421499732178582375447700682082748588069443466289213660498187013628386058136366100349642135482955518207943086356838224516799794712374126852672063050417957141220432878340029828642904346373748975898573117228517066388861487032694466477425426079747778934938956929205108250151507422316083160809625742152826094615584919349007232946880622062109721608697291895422879971677532489697892244940080536924819031832261559857282571899980269795677373868446582807574125218110954319181653438596316436240269503644807893764312605652268833580395966104019908125782487378641348441508299731088580883296455766193078636)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4060650073914174375814613344772,61873392563066171621756541875197713689414245227154308537950731,628656666324583742618748796885449058740321002902723198866297332245,11240931428524088572614427581886604399483167255,231612120114242375581265342829556265833409823619226934277345147559336865604229,3783299521305122776650426032775,3783422831886387513202363540104,2535602259293131190792034722450,1017785367151666189640624509470529683971893133428302489,2436495720376259351278656135837,139584379491561461191604896970981530613430059311778,7700023937529246246783937859763624442364367325530822714022,466224338870951,3783299521305122741461758976681,3050387024349290319090063155882,4486062474087047851,18287661981695822283105577121369513093571715764,128285998612079783929757094664918704836,139584825702491341021781845503197473859386382164680,25476618072538994457226647624917717,3477198938120856278,2535602259293131100600671019736,4486009690011673305,272512267400636558270222692245711790818,33588789527185871495945218524881638,33589928442902789144187557320762087,222564868873166333727331134052612227797396062287920800897368864647897490039531,42188219043496532716003475033504537404226901556419330208394812355620086518,297427483448145943616004863,1119215073272697198016157262594,309513495017335260598805251,295012731510465797989475076,3451289535467612537979659724409430494674975755086544253014755605652438,20771653708129330714904572409160666,20203716491181913783767930076898271,36749823792141086237665,2436495720375250514175260828642,27586543309564863304951944952030182,1851306237437082236717974362591412412654572,30993433484724132335358417040024562,4486097662754628595,301056916103073189237761013,30993433484731068329155527873438716,3477198975971042301,28485213879230757938175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1254144328538439870575540109594038439286924960787944467354825397371798206303662532783953260147260263357529435672211932571597399286964509017575093805605875659633969215744535642444319594721204149925439198189887099706186671382709399295961664183832800241227672457887375892593047829268150595537049689823182704271859674498007588277875409620595176255477053821294137585882361299067189899903493575233327610242548077927424314205782977720127351800536193853133071955827146137357933321892025821354908818118137004291783440534497033840567440096324283680530625921648284235268333400125417138417346357637838676346560584140111079391683175337728175976876105894848034700290602801454560098552823230974187055019302696541305100314997864154514935025736850416763535107194319282493733297473722229868303809587340526238631998219829661112436821786244604218183714541882395240343014700713685727109482350984916177939218024170986457594769578239131498412069342639134161862025430093857496566775755090572290219903189280965868357494115645011811194599140546751749712388724932120641092185108102418181148932650154229305199585634658370855685682192573355648982470066880872091725207977275287932220114363204159787956482347587322400326807875018779604801475539979020700753419993603412280545266020931366142544340513637647169393028460815397943127905955881384556925258038859385893866554598322926976655680592449792406147926542483044745467618532638003628564876348852878991486911652987787390366516907097727774062768782082963515582252533092643039094053022847093300664239903320372323320588015624215761687439939348189393161876187094208855552068708961597025066622516364121074261874169052472040179371932606839006472932273704082118776694266919497777805538019708770961647771135994797667560446935394373037332274732024803765643340635389342342333543704589084485575144227346197388344556090736619002685036021617830743686887837484931708643699565408060339299468526871374097397463941798241555309037153482273477091694678220325952400076408346365530693377949330282265977777787152457884705650601348435409643920746564076172448209191601824189085085719584477329548863186813642990749232749921271858178612232316842505780229013242107936672341953851027321133732712063166531671801906667362392716660049168617350594269132821438606067348294745284827185830433602786357816246030497800097726680533691544991403525370531623708357857622078279093456716184217875145253530862214080174382125741265536831538636852869159521352485687693686354426852774824885842813080985536982738615847575340012144800974493448380794970048909458992916381424415189345757552037254668207373334787708932477509780054189875369364402700823844061396078440233359745127899496223274489754759600148364492339234236925546302948144789290090242380053416392765732950513047185305608907143204899891504273692561277739657708831862987224085490695383017998269962501854993058486519247306025728765179086486636970)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [51428050049146469776398702759882691646145198190529264369968296,229723062540843301801239723,28042366032824497841326,229723062631082424412087472,112546733114314600111742008652635251442745980396726,232515972734893792561111192939080971752732189842494539911247886471452674663797,19797929669163011701876833786176889,559533422906281074343697044854603511355219476821824226552963835264,28272923434630681185169680461839424091571941176470376984627344673348691364,231612009672820853599184342470185857121234704203243292330467386589365798872523,1043088755346383789842986343201934094673329071625045308461487300675868636693881565827275073023]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 130811382329859358803303714589579729156215250541968953513927541082655353135665030718329032107676089493316882952152695821000802885508195945979408103776622664077119584125817334062458566900145684494179929850348159790438501233120757640128011922264503492603624075567083837635281480937756219191791025218325258870760194681665225778917461471662724940364261500681426730468393288217695550807269886420681242439786334179325412726276323705791756681853109873563868965069223777263332841612232624335664859991765925610585751463585832160018790680541476173137163691973754657960093903900936083409033294323839070919211690750627327550586349900876472385445730209108517360470655034302698997706293046834891756539253926357119331066128109540071525718693877926955024581889406863193114446438271084373783120674117465459765030724118707727883665929593561257431928770293793990902747495907687366060912892107437800145196010600906294424204176451421587728712486712589454377031187714791553673547658957016948027904980675030036739482469194717555793485759297243595629151305266360155689700148479890069898478958165137796806249421617133223966061916030374511413595273190758721842537509858442274815934323771430782510668647767764695558258228190025613003744391314799502487713372103921149662999102337047093533856013306158756898889398180381598166213022073105487094709483360380353524054297198399570933055467229411664672889351802178342273325790637652543781844950295417602454657945007815468648007423195207634343484066991605477774523471228193206700422422458529371249473608048817697892065439803471471463434484971563192759147750231647337905655150952380018035572457524125060890601111253969382315895406774093015777553789587351914883516105176470125452067919532526241015037981187965090170429013425942868388099644348642346417600154754889275175846460223892854033644628387987214953234634342026409336799055396168109813088599385172390015049770586639876211964830891812837129520635064065615545394293232992965467789911493053029523430723984180103124081118410840068510755514492241263519161960773665391616535776157219388884710995418722506333598456062909948122538667466283469418395489727252199986406902157875312689060502230605757608427210965659235810331194010576042271320146126898207345422604634581413414449215997198745479744517271444668658472725982711302986719487501368297034491789713736918685042046123740437992603538935173462631475905602666883419043448166462910117496850403124248466842214219771778856503377636042634658763522382321021074910125412311949615465856211491420350794494844795528932104276585435987161604196965430947025032433997597501541561130449944078250746564736709011913401823175635920948151453425838802704592292561310030405311341021357221970609818743496021677029726298834093)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [760351352961089047901529256057700529375386704714573505,33914447000181500003836463190288068,17363624509633657401694420630218443,95841593037,29856974723800339285940660092446415,167502525477800362327216208234809534161,2535602259293131100622416815831,241813648722548677512275678,2079969337080711201105927114361483708901088,84413118002228051727808036518541371110,1119225955967157794395803690728,114094941929,275170398715242334524047754395171333867,208708998450567128062696800465993967379,84415876667405124492317482042158130972,28272977354524015633592793538578326037039948026161968648385872662971197278,696973397761134134749593911200478653753186,23192492439712151469340215207342899719200108317795519566075703641584238788593539000169,1556465586009633193514053074531161302967443638254131752602626192055028487491547423950731388806,163510459965022986103925293490742962059,297430878405763610013017996,297430878405763593099421581,19959772940112653781089461259184016,5581130258686185081299461035719542466809135125072985995099937426024352,1867720094186593195877295491785447660381980884991253165858326289355410621005735874,76740315620651385342243788478946318288611262728510966678955975,1339505602064768700640506813068651263403982,28272977364397445177927700818366673105559354787634378722144722778002991089,1897360154933142605161167846031202351454449634603638058667308608646185031790667768,10102947006380097752645712197423889578851275889260213446655]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1701972090633198931234663796786406456475445008599173442460128626170368673922074989191401351344695806756412610805237346929232066111706201206240311741887624907927452896000230542859427755820107683469299688443516371123507936102317175273586222124603458736221656643801577316123081192847031580837069003228939074096779843655196648571247464687965236672975998865880326766622445789749678459307280956757485987596474526189090126375382451316753733408926075828341559759848843957856644612264562818333776089888297722492847992664482277776901891329214878853810785376061070342847731212749814533243739749126891900628968774980147567068864166251408557742139318124296612719303631696326470998461815296977334043851620877133261434286093875304913166025939842076582122982075998373275276071077276441937473340443705588474614158897049747937631224412894839550196700295888217961410869987737156881715363407331453651479462158487532657918537997488625120469391090528037530907244732090167308322204520952240264833852384631422755087690538665245336355457373980587459729117922273427517733782976194767553336915112948682879575002692513655537867163930268826877474077947637295103133071884963768113747039607374003344965564793376907609510852098340322651618934039648307808872101314634250920950421935486635026479655326311053167125324885633651332430161278488192718973167347564734838274605047666720535002619046152935403942717382120096017674891742104109508811235753921201767595783275952862732469691264322639931707756207756727067082008301956881349007091167677259319032592383661453328103131099320786455736458608446570683784255449104136153910790716348699487908756181374245794159784913617696251565650786350502057251387442355009735101796424480987458534975572260378777405556419201493066671506380678929153984588497316615586455252812584109389291941921747522557083020012980855814757200649375296375366100616834782517933270627124494628236640001054627720242208836556826552534454344471880657859019657759663591324681320829918939473594380229799410825861466926339093117953855580307413626604799744635670943255301167383361067936010622673222760879137793449537810844953343233342586332192902825190967079259129191810533152735990076018909454876783809814377626933394199525258322656301130225493773242790478973810755594589829900319540620930252588813483624469969712573099659243521813267750563300733767666019850921057930046878394289576809498873857318628784958061864337633509933113781177400380434729603732642461042533477630274923916503369845815517829154299984190049252975259308318252010139328123602368888218114884081426246317382998678113347548506218941385704551692603369532136836227789857296243550639985103814054487892231250952872824213097953154750056048913580204321878982248470818570298026012708727710047522809093820744697206021749011914184336785552475892249546416514054725679321256)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [45720619079157228185987224410993332422138629861688651312606054199927417064,30830530399284500783604893213960473,45720619079157228185987224410993332422138629861688650869866182032388696346,51026315538081722207496878684321080256446683486084184792803731,24989077542822864908519854834624916,3179184782133857195900167727509,19960178992909348432845723743005082,7552895385046432921155464789542549550200757466441135860123,418007576887965468323814430181958289460800348276994034521537948142,884806087956952477253917684308240378304697867592612805289833100470573270941456771866519232878607839537663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 714671290621522446002853262233914016304749897168642528182972523176046476993159669167987048644693799000296243151899788137719194520316016905863635917862728370906973480573120014273823313262278416203452972303873618090979587655638570327476692723041112768572736528011642685503813743562583502882235217914192190917483839812093641755821867526267000288490994124667129902554169142817525579199343729814603959742666257587549570767097256131299040145671922189135386356867546100964216611069404640455387168655752269571292140940375720422187437044740055473121686931990383306902147724938016155925205145900550838725401523453204794926688077324759320224393364403966749326229856630993143657964101910056385126455099032552890130519979217277894724936991692781187912058848682344764525254064665651254804545737465518298877372134476219803981518096175935367109226336158296710830343973662380756055025732510091449546477923834341692911477391747568290105129714234153111549824898341323872029739232206730724341777566908873748315964106388861117262835908843909644242050546686254339285912368183651985387492365063603422409713364591198008264046701009594928427259358411810122013837009726879463236894229704134623512890444179330409872981269739298575165691516787074423186264966369773256517766628050396345908718090683009695065039994672787701415511184371741138421567368410809502185504141572298638992136074371927584490425256015023174958773824933780033678269735934424694210288328360070146106373296807867789237752028963819079071465074606424684547841231427040965983634620454711010209228048654935505855936429479611110879770597209721563169425141585221814483526373300390094793112260124796174068716567804161396309474692297047388643571284708831074573406083882205828305605021009337798034774948387314826579933361391564102882156063110303723983670842595155447393915868894921219660210298943842035593728170098100046073222364035201686380719128348487111662597017064869972264971028557668614772718685992983915715909258190284036135748564592835863283814283156178712513409761021368105784576737628530339495352824351415909701797696497465575765844154521280266430672664907055740654134194726229296179350253609440323789394878965977424294420723113985498714198137113290426490840579845143393283357782666397214405364332361634254451511874399824614269122200336144948066352235294896180805008757491021736069580258924046838658506701738812514057336106701856429049919366378352447474994164800255707497511060298789193437105354616134170751611120802949210463880442207944948422719044959087814070935030461345821808262497785256511693568721778051172525479570382472533773437847335290606992235337634076739521290584770554461946764372890277820010663955625986428724080615341998915488223280002387082613234074170920303977828667367892753829)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5665059031234130665423914714329628195502860898,3070293205454462146271476525765,253892933046530586921427729203942369998,39109007160439287982852,8600633083084024581014113005087493,3179184782133785138306129799970,760351352961089047901204697889960845516434751922023203,36306507265679546100525,229719520423795522978687791,84415146025286791021509352507558505395,3179184782133857213492353772468,696982703330798934585419080196373282270135,418008983007868884055785226502988670816227982668675486417175882712,48051727321,3423140371175812059,6106198640188817914418337605342447484006893818891448855526,63581030906201957013452676970327085801409141451762,120970052199682384325728553726638992372,380892918175946545605039549331682126452467909383945351423952267655407039359999]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 43327003254330370942019211155206391952898449913437807614884583540046966479591871885978413354622675896605725249813936912498868915859303883775812008455202314927200891674894599599670459492135794620766132355528124970613021335612901581344252197327856967255772544633254005099440236619608200417835944140632203056468926705571204107984838649507276804353348203034492740462696366756648879152789514939318775538905362829696436604892488924213286793987941571429792650621226278093869999268471127212591545724988674310606838558646284454548281779687946867179209713264048368875477354994256430407029592236081013405299386398466452967974221957585238532554737597302576166925149540854924177546766900586085226693533326032299167489258659423760602881483423950839852358822381231635990226212204851920122943626848331404690779315484399515294467303925952538347349871560065524697760854542685279485493798409424664516472579482040985463652281415867203065719633810297366520110108992975653280422193181935178453460252867996011241053013631250989440845260336559254994048882917121536505625051539224818545661732747099068377109782035918275677410904332406021704090403399531674536333455330609140044626006184139595614433993564155058510719442734560541928035443249197644883490641930915697213344035271869831657451200730103308451456178830803540677824266728585392896673165338547760720515691536435781650545147923089215475787017140269495343174621146221599979445641857294224486659493130435803222698097038488933768814232276531509475551970774485660767139056410427090223527508239126379883531060008327069330491300645722835451729682902158418223394158606761899802662073255313194087476316395691214018505414160807404116168499893349457181781662779759048911576300090867723041371958711495497888733541921766615336911128502550497060604292970678758519629714152840984185719297062494100978780097048245834608329119398665869189235750865098491602410634318563163401358001995934059512894895866049512511728630726659510522857068953054129618372420018524984639806524427886382348062717421479883776184316946108805313494772506345096527151814771929502497891459304538309074391761944280537739834299059887166399236646775663598722006696675265759037741879953842672475988500717171393062755338652098370042175886629461173991040746259975353572219289248024197684761720029462147476790982888054432616370286814630782660314789830230199384566135147684946012561783116776050122647094727811670455991653234007587217372905838270859827682384856486786124621586161195402282773714857899264376074696591180351469345342852776723568182415571228703503127197185004370390915709332192027729731845064435345407230239043819073531556947636782119943980225382760182338742728481535066839443497355502315781873264673365116576440991945823610200219476449876115141392427805877651096868333)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [760351352961089047901204707793481159799476951115017426,2505891698350282079590839758208,19959772941321136590409218274274699,51026315538081722207491424860718490433397252096528560688115126,28052013628344017850439170555694075099323543723693197798413455159494356479]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 407259249689321700321449916231991114107979568530703625730596041949773720625091413613119192224407103241335951506609501546439529552748255825983646612369728355526330047571670241981327970414772180792129557142725434435247156175619195490060266394863357968712476196077661459637573485043783212861801706742871270769591191042841515432634188738279230244441661504344799162914971827952751361443838768102463587900821414433217969725725104955293831342702429877335908954845535856208289752984783361778242086399254925954599924159386631353721771035180978618189918423740477697744672210121735256210872082992342401559581848489460011875880667771811295903574843215659574265323401160033614801528434705091115880503336949982171648338034930712098628767472763205945170960691267760648151902160640187574532720350702465705992418848777191318430975805572729171662602347601625189271900424299773792063422804978284938146620428339185750491609512405766368331195550966070806761342523456089137673825515374606989850247165280125443598309126674885806192627023403697165577089960473133290162463931426252488293023273654333181091450459458992199047411436571162460135623994626981663058309827104430812316530431750222888143413655815661640236320147368268096541629738313289240718467982309474033956701631187588487663488791367063719149796004194398631882287301644943918142698596611121591611658140647355417974411138329364204144045966177572566398137744995464969828567199680640347369025765105650137986960494367266043453182365112579214542856906849939891543261422414901639370950735269167536768930039720176658391707353152443692282932326446584239409885987438442914932557891817231147195033107176269919428453489704289911441889868505384754221816668203578415232548945458376781907164454038678451419523355176294238881086705439684045314371123892714955218691427713241491408174831655514716162768712511553840899355163840021316558216535358322270948839319094402399788399267055544477029179429159408685839892793371037061519739900142566832531609319310361816199671069264663283826750799004348136715009379732560769083595802950100186179751597550508466365505522822105118831957360893866720863983980750702144742294426682712121341202768089075677292841366525682210810818937206814933226002456629179828001392051708551893169083582829868440823547341392573494866492419509210932417074095310112363616575785284231245882912994876909940125095410153626135366022493720775229053229865497688161318416791412857871820924676183714730936883678324121562112034926381134373864641894749209509093959595392861566574605256650793946265611942240010182354114592110712110030859511546870470223606642469001315181509632111501213232770651347526444597535177056744197104091593113509641982276723139905402412618581654244238894100317178404386360595776548529906057744412)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [696982703330719706422904815858779738320409,2436495720818999346607067999825,233964330687434276836663131419840524029,301058836564314606005333758,62276402098446836204821953048224699103814340373698085098270468,92816327265757940417627509671900199885751706365727,9898935108905744071087423971831608,112484331346,631635856185367139739608831080037912555349,642528218485460509437607453847659352502102,6204278354803387258675594113328935544113320415840240054165,3070196483124643542324197961662,3397363060115081973566157074353214493348946096879191206236301539848191]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 786039313373785364543378185161524839231660441441267668345156118309674930751765408569774229996685681125758840871355729845821536121004976849747129432958010934072218792082295601131131388202769280667427694637454881666489509206978958866080521863707325471220010223251982652913621505116629716422590834300866375933139093823257482412693464243244828010257535688627124063689635920788336983121157437771397717807524801835691584146509764190856155278498982606705013990582213702168358761660177600789985408083926828960716143365155238440430453744410132325663376684919085354843606863330488806448726821993034740182174662353609662464520902855406599983781065620354080365222042015548363223393170397627499597941419556372627903294003986724862284258678345183553908544339214075260914559714081170856090958061644898476278653067522198921552429958518510496538962594059124724985069439395153670018125350437851871719598842976393209754364753559474666668378134967026219035390854519155018468770116689891524887679217029802533375840944957807839127579202054501860798757353816294973683418102971939476356221269752319458015634727724260423498205916042616406301715754526611251864184950857253153136293696273920947260659558618279317306247695591867734281554164587659007442983688330826185064034740086428895179093780862134764451974966558252799814311803323933078393694352438860001072487922517140053826304578892898655482077012941941494774564997342177308648860194378326029282030519211443477488337586768047117511817641023448903167030021506778327608786377541803740829329646164144853489337235296114709397985145323027139975458310467890422921803644175503228355088974438898898876356293625671796218390553249172663367847669535897691244549504235173395035342275851123316573928845892177750544500290799157405097467005392080924980458687057716944020508336493319753259159581075104009953245055041481764189569479125558027083591862700501860815705845878246360947708534440546750116978442643789054539570218151319709557736641172410512133754522650666667705915251391143060620174459435743550679182272052532075403617218169254266954666671616823267163597867341038823400585099921115882634674941082515706327701544028865073982858487440501799649847177735085624666652129867968787071682395363191895125630286442243056298951671725917750576850755952832178570687284728771290051370385185970877136301287789329697475458122907044785033350260424483651699767322065324053902901384276030301848241683921671787906104300861103938820681337604015472552592490248452323591828536118113893766609564189326869711690465236306310229398105879636951697207040193012594300894243660101840225890811440943547871282823298317056928362178123562087539736559800115945590898808914826016200171831370097400643124249422136400774696404226740985623696785789069771360973604679490913322909072023373816004467016402969401755631404487131612146843645)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [102284046340,115170390021,462825229948708322984861304081945560264798,3070196483567473486485089398886,459410703171527897864089825,1388518230740618571661052367214966217617642,459410703171552091414868204,459410703171527889273860334,3050406367162404153156858982640,83165027350483895985940322882140983904246717837545305996701945,111411245306,86177919227,2525698738978613970200258130173,85080734004733911041514707424098824486,89893234651997074993477389612148955575890526253445,419652679441056394426137890165808859097127908845677674466154295703,2535534551182010452659606696355,766340951198824878658454770362028826200009418746573293,11106996269625737985347604540034820600515965432,1897368297116839932278630308330859412314174602575128767406913748278994308042764799]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 721949630762510020161902140679050779106728742335851757537819909650918413760771840317225904441883963821127279535151620228014026829889437008962483089790252209413950395665764933681409793154575452438323266312930804561121478296553084174563639442547259650789712931770144369815559059061337772933801122172577661711177382034297511945488246576626853086149323641120222861781355700556388721483167378368793103896737418297066111101594820533983394705620475762358975905743928725791495368804697940084346464552795276749411696388969706999242870503465263654363052436950253924156095830896649787576881028919261563509635631321479739637390339147755665814736163236466709694766785216923809026122344509751170403328927700440483023009280396537287851527705360049034782053729713605208678961383269983875514133922885599832718591397291436992867281671738162489882054007980238171916165530122355317144358233415210990164611321370186193839303825135574905332961644674796296845658362749454734030072370496018119855116751458667741913057070963408373214312643099239621306583772526640928430986170589387443454289734958879858569079711325960683273923746843134923106867937254944255379525723758171678027522947123820262489577536687487992827858340917789173964046140165056140247481228352655139086990583756474054096917314981625164838684343682316291993347282818003952021609110597734874633329142923799969045440894547646165449814073991225066834674368352867422326499369114933367563171832233384010534122374055041087089156493223835983599094043376125680261683112669412105164497820522611492820767958688802713719803063941593087324816602712948572103919463932206944704975675280787452563532772384316164956478571995174139459409659407402875085579969583834931069992600906397184884276837261636984473441303589061258401977581895820722202694531609040982203056491893136478100015433164493104566493877109830284369695802823091723497464127792483385930768896016902070932635741932515979111676288403464859357689023732180845493947184106817481379858959819603920442633642360881676024080863850428356988609739884095442794217356321280370324882008278718096751059713173865679517968266788330997212326710989130031217155553412441264580363509951632659558843892963676830777258754991514501876809414422444367186168047429721797968699569194055341721061843910901551632850320322414942801533804684954677164191636782022670043464262796649122725394442009271610820923420524663773603684459268622231154869280789350955745658453247141848917357989576811759371241897709154294126021791226791833314399158288187187171975827479611562202804883604927635490508024081642889188104890949001561621535381360918581063848393865674137558802299674845391301300254540595529401494470575111676703965884610377491203090515704803075207586450442306866346992411632606458535951171274785462968425823139524680230544926552004886513846056)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [24339961226686310250395827816444425,113023103502,642528218566996242961017271830360450478610,225988962712706653615750856540246946367,2535609513881102575493447627329,12668217197626220155342313316212396410123203138,696981374102783361978372308610254248522324,83085918475215906520611185223248294506,85080734004733915321735863648983724812,736405378269160041005347285826214416738210853593985867,3119739471842978618173023204174,3050432971794649077610860655439,102285620048,2535602259293131190784246821713,20771653708129329976184471011898195,766337663667667210305183420964033218427995655412560726,588077058089870051169119714449497123009373,3437794749981133983138190756118653950033200864006624662595139042980781,56497220452723183958112934563301733294,115168162735,3119720129029576518541408613297,86177985458,11374752196704728780786442536572299278034580426,3437809562937628920682343979356246807529947188966507646810579452998611,1419779519232844765840328222479352910605960247933501488853720991569578097147959274009421246571970345086256644869761852070165170009087]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3561948292935494575502536812856812974925118442266382765294176716539124891585178899455554707209294014948987306019939055160645600518366899388156019792041524461470279355302035389920257438385338863167822790412504857384552083739961318147971582309092486636716506965678847742319445102061047184376366564075101990248806802600635818120928536855071687281287493887210198495245810763441273168898224859380118958770849705955108398786459087984259069696843719451498787137963342590748324109789055464239310901361263238271756005811366367796090585217283482654870289166702680070931627114229760568168591698530808945060811623931888394086975405234309420350754381459458184055104601488981834823016982099819073000206876208924783766384235052950271290651780583084170623775206624538950411835479520018792955644859632374988338530807279864217413325283835821275207984987579063456869854299955494218482581351058319951587075640878598892794005331133208754485402956687338090040849097487543970872635048936704634381783689409647942001404363075609175143884611523088120304520632551859551524100258680817272965497321479167018112181562071672441546826143902580099705412464381617459956363432964113901430089254719492580036703823881372250579092191164119204497821222660749240745852513726434538673902771548941292037986575862973182321893168430883223887997035566639618036477574054534786563137317508179824915120503838635743447230324936380814941361042833779765069913886510524628690501128970704836799439006829834964564107948485190516667300253593191583721572157782159593594343284495947313434551182146718325577513015020713503892111841371719616872457994377597662065421040062294655505090858058694302216675926596202715469514525674469126570231547737009946333693883681078635514660241697459691892867324599943022421061574744132653000321816172155893818930807010766665144018478329364119662902025256750553389614506098765518231145248744036691974555944097527474523094303535832580834638311254320738636286591148735137638243094993384238013679865569155363664551271343978052793284036602003103528520500862855774017070641624016880577058837812061934341963426865178392793786820398756584127881936306584626230652571281832707555535615727496933633089294526111713014229352744637482038241210658408374300609015593479459901896285637886574581136821622034555854712555424738563148213842422664981769438495015282784127536603687483317127300905605824683582530018033676257409431414601591374229339106977216708982152279858678022896494604164827226752048511527342810434695337381640648809809937134835315088990315359048094594839218596606739038026743165189780729629963639575543896816976431486532818338995598873292102126192663959865246683971659236345298353594954586372981353939097038114400461942869768729751860445947795583998661453826312123904492811684621129084564392513614596561947650816132141276746471676751562332)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3109854085711353904159242662983,85080734004727866412452671871337378891,696981372966661357008612306674601079780429,6277838140764949923875465542497707714646189848257348154564,99063215302,696973397761173752458366480077895551169736,3387117599499919468162947462462,696962762638974782829834699979535342908804,6277838140764949923874134854099045030614796373861354878397,51428221694642492204601459889113999110907380465684070248920550,68702879257152825490092552210412928185180731332208303006299634,3451278016533363756302988648787096613437530128688019795325882005894655]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10326257891686642149926337060381268181430066369447978769810997311093461632738823412146796233230392024253281759621367941202131715679953488841272128242833794446194738063522799864064547665754314385108736805589759370255120862282704551810876254881945202626041576339947764323295563926170934427283040012384572668724235355494414765777733867695075513976100832123282229914655394323016685606890860109813999554575430029879533082234950267271267597000843170777365318401037521289496883004050360437048739002398140173635063885711146182911035043342134144786208821267183525549700043759303484491356955627992308998360523481669051150207820126122423335563152255476549315762389393337239884024191884115128390916442340978971302517016403991096560861848283837562464008205067289714481473290970135643160376748385040894590769002026971548691354003164566731607622478233093034712372500856975125695076999196163670603185971795699126065357282194421522276618482573810822712150540168341477343644402325824529363085733626558619246898119393498132800689932573162659822635554195786163913323298025212483172939583521491856345330439780575815755692665566865331299620877587486411548613898546218136385859354790140557606069672226056014116325434990994456767931681323823717702893000061314526495157959943543654864099249733634289213219307423132062522046646799109054570680403863147502459573652110993333257715925993007032080341842178011148695133138473364573747554971614696485940830900894760239770163285279475827262663440113165135858062994139793645543328576211455459300947658681778643325489287384819337728618189441747681806365353723705822075726225188258074342556704217000782047783214455047336736971114612515710283613550722758055980015984937442082521019418013954066462417367037888245282069838525445125602241041489110381673001128229933782463173970811069500699573601136204327743834646642119686886696156422859098547947381033927036073695343876560374698445399025551078180194395722693940300745455757252407821905878562626006291327280172688461815533178665614354454262908264439468403584029467722858082709455929962691222395654730341254521104537544366976810354522893141428503210549593141471619869899720826522494646299720804981438608706026741556047979403622299184399483508679216700668964327319927402356364837122783773989589238570986282779131196410478519430151393579506161036542421758319375757197413572806840820599038698085727873620807370587445255952920508824944648066837883664731558885388649412460301248361031044093098771391451632779021527184412737610929002073325812219646441241438463148304384633565272211255036650591291277741512244506511629842055260577799810406216421844476547034552887191400350460563550419886558898469154939274131931613854737697676987893363714239477329331211862734409070824575088748211626437411227454)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4594091680337704495,3387152659234150033340698179120,85080734004733911041550745017210812032,664302963572076130396118206641637491357313,41764725707538480772739,2436495720376259463444413003397,111947724435,1328607928045107887221026085143739047524015,2535602259293131225981238654640,34015257286520169426056547900088980008750245211602839521530317459591968467,14005918903577455218296457596034950816995391189,4575940928966801253,20771653708129331003238309365987177,24989077542822864854470062236415850,308312391536045576582018923,401547107089612571844566854427338159822133880459777948805357287332,231612341010565392880032500433744381328745107514279444593755718622369664645044,28162535937938546562494033033350388454342260591392704655467092425969678276,208704454953063711630667060735558727622,8544979007736087521112902356630050037476729290881956753284778595556025517324901976783929926924278,1241463733419653102407281607920772575574012,1393964742047600022666694530847886170798079]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 98513368383780480162308161728615054895429186617019151273398799500998727803567678696540885743928519621359709671434795615398293652018120919997884322726948672187578335954698111837107933700561741127982157651135006927989700351948133565651248103405549425995940889694772722959045130878026899423574874446473699251654812407776959390379917819785716476818528838737763834383999550293043706137182972892527382978700830238612858194632579741957809602324503937781576099836940191757416992964794680539295823857388995295458207416209336471981180753740384959121894898948024441068166054028396936707586035692412698031397881118499810543740234131695784859736224490989833730606937482108262543061925325864520578422251482688979744985444458882084692743777393022154840191558175854886836079079432952773234587354601520924295550028931626613502358010171045866005669464376359194355954006296019133826239128868414097208587255745419852259965577251132384930202120154755310566753406217910140396884814778542296973115377607171546041102280383868710453619633936723731890291177292736096619145750789069718158679628970860347949979148498289349724311303635787959658355059429854368789210507922977200198956907601282894248561666631435472704842354729396872056714999436179980523086477584050671459734242804499113273654462129907545684631082845761518748269390601279635074675600921931512997802638857481937131392090192042857496990973511199259569567574945092504270323684140232005849786428695189101859465313569821542398862573407494633289229207707571607687500043145531967898247473307792707816240251802928132665979129057922065727494620814279406667687925879407955142522906523247073129740454388444245946313600351538694646628049206845656050791932407412589722880173331282020866780134730811265933692670150461933522876124469163792450827770804698442035067246761858145201989734048044404845122413036831922066493954173045507757063580022123161639281105941280985164964858897413725080598165977448272176675989076598303075618064422476392821606644463887527179092237139022717729648191882892973993096336657880532196684293295504245356715672850098573707797427700653620582202500416041146610822497284121777155537091591044419632016504268153220815226717763324705507573259102049874834427450604529500517966902179898117229283440812487549368115647149297129831879658869777999661986444013681786555546150539461056378660588132499902298995315925181972292735071124526686362255341385030171380380063634196800768067675709713264262904521720313412450518301627412941425857260503177887956111220248255979186746051666976303249376181632796099962579768127342540355161386497789818732588854138035266984538536441093447353705826287959964179132176832320640510667695029834897165572563109240009043597859973999731779211022175392891233075480684787587374429491095364764750478936849662217708453438047565757265749278194596108703055335459775059184069499520816637)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309522645611292308568750156,2525695111463248951900774840399,309522645611320895871072336,309522645611292308568750162,78432646458880715076033638846721898627,84413118002231678505266880406065494152,231611678348552994432374357671393775149578475279751457719317189016449159444643,33207742636835680073926,96379582675,5983518169665434642972372733577628609671595562779781544149,27585315141253940307407638193158358,2275978631354413439120265872666259140557015,4522025277860919515,5983518169665613146950573155804839288413448051990266296600,25962752021863695222973909487761690,3440877671008909597,85080896402660028639841881043818789152,25962752060549764298605005357627681,206051029296172733480382612589713799472,3783299521304672359502078392625,25962752060549764298616001279211826,57850286539813209782579,3179184781838709303914417502516,696981374102832854185859927442766586460471,4558164037853526340,25962752060549764298607202233399622,27747505077726246326192145067981127,3188933404174858568,15416364615533355892062609932007755,30830530399284500837729454212954444,30831174205477067134524202970691917,1328621885588318635363305645375816112978255,5709682305021291062436870603135111039586056529,16950243347468194115653557255138048141103118676,4139826251733796529282320447829,114741705656808581752764157055650083207239662287191,152007945772857442984475133914417482723233639610721,2535592586705766489045004106083,4053725705953753444,56965455423790133950821,3783299521305176830842949810534,25962752021863695313052503131994471,25475964287855740921818967542937962,30019224103154753232419264168442220,3109852876785534289526578067822,2232336742553406163182274897551306074863991,25962752079892577412450065658689917,113022515582,3152887019799787903,696982703574227486887171118535298458204545,16815458861065705349108223685051515636670183822,19554471412359263558652876796737941,19554580369218378979874963997866390,696981374102832885623687071989062169442715,696982703574168051256699809261694903007644,2535592580064073812629827598750,3763492480381408725488492263839,3909590724255070624,33207742581858219571618,374779844185467209630333347,25151356648454109460826506562877860,1099418915043443793822948604325,25962128096456822802563098969946535,25475964356764069755843485191027112,35569520432581857261994,120899075936034176599931308,120899075990083970003450285,4594091676043065774,2535592586705838553247386483124,17038918253233552427597589240424834338576611771,295012731618618168333973948,142909129782475267420626240623509223875,3369077396246772164,3369068598006266309,287758586387072642670770631,99601332680,28042366043818003511755,309521760131528180134328780,301058541308290045415537101,309521759915355398020544974,309522645683343303389428175,309522645683378487761517008,268413411801766773490661841,309522645467170521275644370,309522645683378490714995155,309521760131563365849479636,309521760131563364506417621,287758586387072651260803542,287758586387105640099297751,31141418925040334649816,31141418788700892805593,2357317127804789675433737370074,2535602258997640985652185807323,31141418925040871651804,20690524067296429870383505266751968,1355845140690974540594698501302446861040099,280504145665282388561967589,309517775202462680950520294,309517479982376745077553639,170161387127454905169625099045520030184,11374692338910596229381475954159636119389977067,4341982467162585580,2720497454436792814,930964861716930720564104907504117656496488217524845046,169496124072522344049376725302693575166,2535592586705838555442114476543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4675178791299967189958017324235191543818064855996648213480541416553937926513705594030939127217756880238898202024198051905780036724436769550907920212815942246700745137203384778835944961854122197527694477623548116375498790149594246192998636549191441615550598256069253779679808720970848420639724414607257402490507297280826805631454489786876096091947959762858736206233588369353269394702944045065604044870192167977834930642529696319675881508028341009799230900352746578781676809282132948799180397016211997710662464308011453013944182521694780111887135546175937731739861818689578294082386001717550459453573900137175433268419593478838165598921587878821990113938262150263101385093523179181774652699551971313870985130761191061873026767263161662719016139067824496445875154800079405528321450312099313086374188524608262224373199795988886626351081525559648296302481408868910050342865515866257297879356716271387612113419444725228723367415245370337633823684505410608716388144886657369440511400197628516155802220265696790131930818088423889367488700584872909602522806987743805469852444171838766559731871083153773979209883610548837011524497403956174433893927588918720037458644048559072134015317630397800209788112072127732055767366129331944798401741435670267035811759956305585169306929883738736075189584864396214831648123905662530851484330367355594193871444927969941596033864722227110557268856870585629762429545122563326850420702292911777146651239973744669922715821982538740270932883132071069415030328464879991865361064130552226058697233453658686407266978227984398344669325115434859083804484438923399306426693073193657617380356677379690070342077877265940545532486700463014146273228976371832757313056997019662474325225498436844817713384572816408216329236398348749359214208389186051300804078249504872600083129622188169701134612145258812807124700570345293361292682043039222176901603578827031658112871124213670550238465266077291632067509658631746966414772667484512078141568011659518145870260556951020298240622185001260607393206261111317853264606797149367658888324985142629765084050691178582020053839372395603695678056605210164689998703692080144410932294901520171790679027805400657978087595000210858423266694316224558524218470325602107603740731893087846349553895708502879273933701300436975014684336804215833852552375246014235059749827939678685777186495024823874737637438847522477157806949419912681413198909815512739356560938704048732603840354294092646285786066282234106688559327449087920296301060443206143750811293402532402806529239722214450004567986502542935823679679963531728965291038901885338627140456899240989683919926801001191338281795206883217457840301613361905892545608222647610254567600415815727403017687180625048563157496332394585944577305731073383567965996044454672718438031815014604542373004914575324058260697769620695268704580660765461647443065108899795568854870173570048151781556557672347441743927006747461352964943665806790483019445692002014745042179391432353779342538780442190218951503674237074258845930331400899911206444926192178375923714992391365776117457891163724049858815131727499224947789235451858375951747358575334348226327595516077272859741570374242193461155604135301438311634197)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309520579431865049446627840,3723874771756449871246980299266,229719520333741153487632899,766340952314009142561337162370511397337004487390771717,19798018802064361204399836962634248,2466271571725965855729620105737,287758586297000650121361930,2297889961289993362286306638348,287758586026685715627325965,309518217924302857793485326,139584156473190530322943382098342048556203567430165,3783299521305122776637540645400,170161387157165464931324063995904571931,255111390304719586532735517,255111390304719590827702815,255110504752891269138299425,2535596212597403075311026453029,3909388382436473383,3909388385120827946,3909460959330712108,3981454775251778094,3981663689977248304,309521021757351071120636465,295012141034544444907207218,309519250869919995003681331,2535567196016494986795332614710,310712679785004512639498811,149813597041370567638409088542665610436594525354556,22433925260080350935614,3441027209422125632,4629977526081436227,4017487967631129158,309521907309153001846815303,4629977527157013066,4305718348078332493,4305896475406318159,4305718350764522066,4017487970317318741,4017487970315483736,4629977519638985307,4629977526082484830,4629977527156226657,309513052187373504032684642,309521907597383377998527075,302266581504034150681623141,48051862118,3441027207812299369,3441027207811512940,3441027209423043181,551988661926511,3440877673156917874,3441027207812037237,3080783218087508599,228505427822304283287534204,228505427822291087000517249,39192738434,3723998085879579574934149282442,499217473878668,3080783218087443086,3080783214866217617,3008725622975838867,3008725635861002902,22433961288877906836120,22433961288886496770714,268413411729680579263412891,309520136421721925729860252,309521907597407572891482781,268409573888082164520532638,309517775202462693835422367,309521022045592449636383392,309521022045581447272348321,4629964325499452068,4629973128035973799,4629964329795467946,3909460959331105452,3909566512447371950,2900529283439999665,3909388385120893620,3441027206738295478,3441027204590287545,3440890865148443324,3080589700819729086,3188689286016154305,3188794839132420804,3981663689977641670,3441027209422650057,3188794843964324556,4305718350762687181,35272498801250775022286,287752387290172995747134159,4305958048057801425,4305687561752754900,4305896475404483286,288967806904047753592552153,309517332408529725697309402,4305896475406645980,4305953672291433181,4305953663701498590,194659490793035626886118113,309517775202445088764476130,309520136601859309996358371,309520136673969689182354148,309517479982482315373722341,24795432762900789836520,30845982844473566051050,223676071791196132978899693,281709233787411594732616432,281709233787393999862151923,287758586026756085176810228,3405128180814592757,3405110588628548342,2900654627765566200,2900637035579521786,2900637044169456380,3441165773926578941,3333052994590620414,2900637044170570496,2900654636356614914,3441156977833556739,4017688098882206468,4017564950893378309,3405128185109560070,3441165778221546247,3188794843964259081,3188920188289825547,3188867411731692301,3188867424616594191,3188920201175382801,3188867424617249555,4630212836872174356,3188867424616659733,29517979400753062624023,3405097392878205720,2792555040958528282,3945494137751419676,230923574609438719379225377,4197796888599214883,4197796888599608101,3909566506004593447,3765451322224032553,3621327334833535786,4197796886451731244,228496573277049315358849841,228505427822304281140050742,309521907705524752689806135,2535586532924921348221964860219,309520136673969680592419644,309520136673916904034286397,309519841453954130643532606,287759176700890805498821439,295012731618552189046373184,3675377153470544705,28042041646091064785732,255111390196606807196777286,3441165780369029959,228505427714204695943625548,3404862071351163727,3404994014357568338,3404994012746496853,3332927624226487127,3333000207026633561,223676071791196135663254364,3333035391398722398,223676071791072987676588897,27303361114261061024613,4197832090420263782,4630116081994840935,3675377153470020456,262366420385347144805694315,3981659315284622188,3909335605878340463,3909460952888327025,4017688096197524338,310712384565024142766685047,310712679784986916157438844,4629964329794419582,4269685155697146752,4197618765568097155,4197618765568031622,4629973125887441801,4629977527156751244,4629946733313407887,4629977523935001490,4629977523933952917,4629977526083009432,4197618762883677083,10884054153185894055848743645379773535771081631,295010370147080373776563104,3440890867295927202,230923574609438721527233447,3440890867296451498,3441027209422912427,3440868874915888046,3440890868370455472,3440877673156393907,3441027206737771445,551988664089527,551988125055929,4522135245129923514,4522100060757834683,552013628652476,4269828108046449597,4305817321573137342,34535385691398438566849,34535385691401659792324,464033369701317,2720497445846858695,2720497454437579721,3333000207026305995,3333035391398394829,3008628865952594896,3333000191993920466,3333035376366009299,3044800599483169749,22286315170952791145430,499217473944535,499205662718937,4197601170697632732,4197796886451796957,4630186451814726622,4269898481625086943,3981632903652064225,3981663689977641955,3981663682461055973,3981632896135478247,481642735614952,464016995138538,481642735680491,4017421996933463022,4017692479478250480,4017692487531314162,4017692487533149172,4017692487533476854,4630212839019920375,310712679785004508343483388,4629977527155178495]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 123465195274614105146772720925451535821019366949141883688195601985202344695766265470303001086079049563620652620199749092181784600882493933436738197562246318992599851489487495047879788556353690480024222799252655681553528895952265398268514769999204122448229578202256532946527152724416040273985990998338655577772031989615050260105522592123226391189543013479659708089789100894411707550722689967305552050571148599884450288553150951469970079505539656138837223704927650089802403078973388962462521655020288131178783758402663038114986947278551714090138576027987731691612574212106388341784991025451999540293887967751748534828642015215597518374187883968120141901596253648870185315868637096100473785741941187108705708441414541754194071264615622020559180981640311549766922497541721291989703568792733887395481887622073536104032164881073408256759352702475341983685023519004558271547047650089018701744904022286023938571866372425801460497276459178419893270878170870571058768770855300608141416666038698594072449556664749894831379017385359101597542876976623471581948941870288761058599946490100051451107182452110833521308565944003185848571708854280763738040533860401625988819860019085423932358996895944216362898977828926495125737459827139822763586570045540651159835002343870768976532154997425244168793564451612874792270078912213281070216180250548541068398666740164342306035087656653563740325609701382162404061766618696383018298158996035908959176309954734780231323438502166975862235888266339131852871095798584791866119260171151632084239967460044824007397681371382319566293137180918793771105946387093787269748482607847067859873865083095975534493715165545788629456840655378417960346885880227222221119404512806801795676118883740438702240188259347269568389630904087411301978286082720879634349123448074144990975676735289603304009355846000242934464471579779083145443344089738828264842256103023600222815880376667446023246366658162072102462817283960108761630417595076983098991362357829160546870226765408449304679110261720706139873850296530485652251265104902437737248367797379390101495325732129094101422542649869493537735465254186102864188258745007371771438201974877913319384346265647803108684193555174659410453094779809575590037698500126233490097774189513804555797384097449816017600593667666901424751945560597336260741197903638819134478431567372392385847837158212114576139461984635496438758282834455935386276606375584985668238946418262036974000054505856319723957843714700676534198225633791788945584921008626842134421884391471648844884299121015389835356641189218619686570085635780551851936522103379162155730605435875565089799377570189666504886792110731744719594181596027294114861425788868695988271420945850692850569596739328901493789890972588385006463361657718821186147484782905911156837557022651013775042030298287754914449107107766127038138052778862427287107458925833044567469347714175671504656385206163747685738028706840676682670199084670506959422698574308633333994232614799316525128149291968096277663255059333337210373898172653470294557513109325012496438084909181921944480188303061182394067089990076275182476295663699915864676195210826165671596429629673384929825970809233077702074273314557586916503228638101636130218575542844930967006754315534303178005427793846189174259993002904717634889276048470625114907104435506972603454682872425076902492884730087445671439955111277787986225954578830082331710988337968911361549393192817105867740536146657896692782618694060717405629957327887117958178198783267721453122910297723974954395695882041901085121472671629903013457914270391802641079513429195166767789295992014881617687557403489846422347474325821520328952637677005291272685615080489940416984297635845294799430356725)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629973128034925570,4630221636186815491,4629973125888490502,4629973128036498441,2756535063924128778,2756535038958844940,3765464516363566094,3765460118317054992,3765328176921721874,252695900209068110098512915,4305962468384455700,4269924875272469525,4197726519855430679,4197726517707619353,4197726517707553819,3044800612368333853,3044800624179493919,4305962474826906656,4630221647997582369,3711405951026445346,3711405951025921059,2720363305428270118,464016995138600,4089706112112344105,4269658764196854828,3404994014357109807,516831403260976,516831403195441,2612402256549461043,4269863279802072117,499223112531000,4305808519037664313,3080829420392889402,3333031001673382971,255111242730654839691263037,2089795128825477468600090967105,255111390304552434995248197,255111389259765711230680138,30506952683683298844723240940551244,32911261507815740488782,208701858448072649331527969200734649423,25476598186909184560250471853767763,140248970009057050586333705136770858070,1709704233517105578662106442995171943431256,158193547962067818469394385606964362331,19311062682817865342301473676672095,2357292942646758850787544349792,139584825675249475184562900526472073065974495919203,2535596209497863682168065768550,3404994014357568617,309517332318418141604494444,31141418764507072642161,30993413601521029469472809687661683,4017692487533476981,309517332318418141604494457,5983518169665434642972372733577626191524790413943569824892,32026574447600938794110,20771604148206500149117485887536257,225986366395878851690689998055749368962,3981663689977642116,2089795128677705346631693974667,2089795127497077598159337929871,309520136367678730201414801,28272842533394098610461021880144147435501217366962241109367197717935078548,25476598182064921902456563477429398,14005907968678642374657981965327813658442382487,2079946075590784898587083554888946464537753,18287651050789317766623762421277597601055030426,27586226269962689858565979924741276,233961733657476848923948129604219092126,2416739458616631809030189235362,2089872509376136549776342596774,3981663689977642152,2535596209497863682172361325740,255111390304517250622635184,2089872509376262899055536848051,2535596209497863807529840819381,464016995138743,1361291650618841307717754821739864920931516,2416714067188878337984466926787,2535523666421118062492677782727,287758586026685711063923912,19148892524370049631392208384965835,2535588959040701918089651305679,140248970009057050586784111278996274385,20284499476152486352574077748591833,2416720115802473131051603606752,17607013427296508956954656413596900,17038918247247482632209857354798635426695036134,30831134517649563776085810977094887,29517817290953390505193,6302352073973355473196838939090788740771730263087774612736,20771604148203547805304189790895373,34387469458657462336783,2535588959633159713592530451728,2535603463051484207896172674328,28042365907478022667545,206045836355585378224356339145839983898,19797969259068852521725497854606622,170158952515266893959070879408716463394,930964861493596565605001497168629137781083881967729955,158852969029199059879975741917513628965,309520136673901510871498022,766339123697226627867739125675267390525291000254414120,19797929663123696977594531801906475,29517817290953391619373,137392573159365415312520490496597586887562333535538,139582818183462019182924580260398727068437694070068,170160981182107642875458084692894334262,631625209071945064482375013997237066996207568201399613,3763566225299181200210796920127,64283799602502006315082894782976337536965199861552315087371586,25962752079892577376419072032881987,25237776137969133468997,3763566225299181200211601440072,309517775184437295378808147,5575828793952338749215623386406777285230935459,10883956146545523812114648051977955536918199797,32026268207215463611894,17606785606431482349205083577630200,1203320871385814162893594057709058897395199]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 274701729437615072566996206678863126063012738530833634882903928987317348278838202481763887499594938070162217113375926397061135529156660287977878253818120842293345552157646806954755839295444457733456015563579885917405729378552204564970576676608435268031088990003018253978565857783752905686426937532197228247190843426965366887497286252464975879150107468405864080695980674769913907860077541844523634551949732174907735406269668320748438826059955529519865558795268748702865081917770887557180297165073331485236511681514124405756303542865955723457843705687517429083044059067953180734753565750492509793234163118703577940249602316725229142205990813761820981637452536583700154613176579418861190331947891371977850966173768067505788515867509441008393966913553668243708230473227678702514687722489570223457791317214870762830996716799787754962665702649125338276736174120892719636269201326703876429612568041508221455924880522283341996359327794116377660235059057877908379662131576045555652184315421377921817288467773107355231655331610206858904396311319137055221731455986515949047297063557296810567138270591472424080699377183252118800830002209391705463539735772603088785034657384419852752984562835320754854795431241086196125250445228064079506512096727093715250276418366094119488723070635021693084596953965875600214939623247429976781180443042378588195579349298408209245355488483931370149791801099586549967265303137511515048073103174797084970198204395792785381000116973224100067726359789063205402213598177214807111349338275757014933154042301477122013187692647316705654688532152685685970066200167673778385146520308965676788143241193678868261423943280685500200706299810327224595380711359319272872647734758931249621111253737122087780196324437311550586355819752087657103849797598408656535639832482662344333853517115517044087418687511026199982645211221338886881059352802794344179118255635200014277318690228064514661808187256514771056805922074413825903030683046887530960928822121394081210740968873720098196575071612150415166561502636416501573648055736310684938662375931930022259593218206233843514776425800232411789182183118317152555063770209002619509963985812448883483416724212928752729127560594002922135488437740452386138149675173047646991575686798293132858602719443572204598313214468607664001861969323299610589292264977748821504987256609132406173075442315407900962592703047960254867522340972241109660380724815484278327830876783648521692555222257784314415519260292376767742132161285612025906517304471660019685105785702000486594052273995299382121729211282881358368972093113802422557989854769606680859525189703914409675912148921198326562652316074102649522188399005731983922428994040402056215406898720253267185984776094601891345625659255030965300801095066769554965884469638966693118671422085609445252735356966695806713707534433986217644328289569307606509995840390128246247091396941865762328815311145355130716261114382560519647328438784593560454249036132865249225862193689468461729297107833117167681330917266321176410177496135666234329714030577218417859052492685055947039656100715169940817024154217161298859021659300390930110600817704237376134740689000248164418116536971314967586467787770619271016724973923075326059016171144854003012913987172299049639922388750974986164007565922302)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [61151384419650298246720495578549927426,2535556302105585362056511208966,20771544752477517619692218925727406,255111390196360486794805059,642521572183222312864880513917073539645339,25475320552990240451914939197472669,206049730578229280672846980363557879741,113277796235963652950721712050043951699117758562238,2535588959632727137108580515777,5983518169665434642972372733577628609524021610190105132994,1328607928045107887221026373523650928099273,309520136601788924071296970,3723878398533872699535383085004,2535603463052889469532605988813,62073965498628176284832538942774211373606024218144955178074079,19269025437530758196472756408527762820208148452,1822403708002953971267475029992,63286122570193925465788649746259236114918279063592281653080557977619312442987797794057224062257029600921078349823]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2281776735442852334606235680349525743127862607180054388515009087022525226303027292212368283090874190468710860325875528999317762266841438677501750353457664292582742676641303102166387944498167257040156032142900679508491021245145098606248724805651455987978263574253355021340621397540024535726556520389409839567399983285328718109174545058753317972885272775585727221454787956010611746799494766650204650387609079478258583348911639827804799162606639054413317925789485180598908292647475708714899234684990380839458350233715546229241105040473176678906258383777882970930017588259913865690408886924641078470258858519022870451800429045151928736232195079556805037315701981480365799323329519276640987780451492281186086223002888062657681467043919460933128520005815145124131358203401433885772717854998674262635481638445979999710349859655403790323051134058585914386280764340649991153327930249764004623574706852245294124382658177673446190530884060084055414985531168630848168530165254677824263084950286309583012033670539773456424375764847068338622679272305841890773880735573696424166380288874743306097026303796448030310747704725027072215131283902244072010161244857771304051032123282033112805630522936388756092117969181794363509545456854855047426946042988524758066573477503547376218314227321796545033084054082500947703628809647147377497599217601093609487398869058510261322364279326691497200020695739286527026924068090299220577232923394684701845047905381196162160385419051239631152546958831953429409254205214995006147328897429142699849187553211833236873447386412634690873855961810567526790264643385832608625558624000144785184508287965042610353442710463213960573339022042709731654384041445494176888025444305335398420049603258233743053584069437677297641426942594090009245741179309995026802195441939943933944020142646519613692485274902365796743775377165233250573530429726410476474797103532246325092150437287830627506268153285246129242268937331214196661150261067282202903914752348137780238289451156765837394203923472938318217744834359936325110131116803785997043014674003296201548622989650547659110198474983232438508238846477120247538094632686551787830036447581538481576671675508677729631406386962350240506967571331119912769749247390462144360691457012745613907901424314558881598338754916332800360619936908022342050623602636655559997971811446060694481334511768353057167923085131796939579341351418236124465266047317118583641532283407537655172882889665264898533628822679033898756698345664583434850441516528901524922908881611858336311002435669821972795896170844084455416571475378454948194724670157578826167083808385411832475603859673017368520769063749262505223195988795058369684652009486417580508117161781127651378115615135714482972459495140174213607164746976716715573582177175571422518309959613968374656190499542395425951259313692843382655388997776373717510681355617851410786)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2416720115803608128319800754202,10883956146545523871544237582402823930434732060,51427338809574156104583127086980604145175846203454967123984426,268409573888073338362642475,204719042229119257209067372012783976492,5068891271607975356043797281974397446288669619782801768939000863572013,208698694075220725545703741108014202926,154865366161579200798224777933210763313,66293820720945572205376545300005212735207312677667513261998146,262367748839148635733114947,34387469458659610214469,102820921414,112547045232173291310914938691307573117677523091529,374782205260624452956700774,11419310144256621395623673954580346242983739536,730409932820487627315963468528052221752226592259490050,170160981400017739494110209199653798284,401547107089606578956121517575515634013371056298537801309955735960,20771277306640126298655609104318874,170158303695995914638586787173624431004,730409932820487627315963468529263066303440864869794224,730409932820487627315963468528052221157738247307051457,680641836205902341567658362895533547110851,3289473901278057094810010534858696938849835648802598596567848583086540,5983518169665479342468746606220585865778091610413703545318,3289473901278057133722126253215857740625815206863954370246789276025328,29046718226213709979128291342664181,138856393486123898254863483248850875792868638343671,2416714067188770233998001586683,4583701095672369075791186226876854230603836020317996338630264183407103]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 177131936973964209850376658324848769609989579174190942369806492016008247805577161025347007993808021495186950593233479513344694150311225226219091889590120112587600609008730305816387226427907423286851243769755221331784216512658244671138352072341868078138542972356819787397062052009878590139655654483267189081826661806119985607286361698567608780585334360103415373713681178984687212642279262075695911156111083491673966780353951385403109821023101565594025172514123568600510888441332499680736923607866922884597976498030289086123803726648016105961880830630802045859942729547697681754465902415645788490618473980816400778968760918498748975778980505138314445463540288431729256816222338622357652717084121694629036911342897756064143279043465845185041313803524669424030041858287289215708342382953272819095690281561231383252376802155905820383351953292245715702073222601142178572204376162837684796311717719556298132563959796185648442197867882776274857183184835427158738659292634527404715259095915865263567523053517444789331946820100344102418291060430224391322379466971767646587253803513841828913306746280870429509222057416886445746630271962408652020418465927475169580328121450168577218287141822615228594433198598129810792586206169401686338346210567780348452743070914938568799246467481162387460996755678018684095341240851056371026050720390406096113289807803570775014539978088966832132490741096587391163516766662733957572477951794880207441881587525301914651787439598081940481334198331952768665869102519165414931755012568046627514962066526295219049277379830780686750512087268681142815062510834039948279605835142225379986561742922610720671072425742471909732054120368136401819172883851644901251846855293723667527706991496178676465133127908304111431829439699044316710813366227839712563143549876180802553314564030992485358953155915083528286820702843630469439917830584067249748367061392322760735881818497193006361493623496378798533745019390655022046273095716729680659491663355953650740080705819050104483248649132474215996853579528649049176807965873861215473303991545903544376039822431327135707367571232804120554266657423225926913872477644861468834643946784884953937378224839141035777026043200080728509099139357568204927261823436058422822579646338451501682207060051500876908038697128268596689253372991372563454708413294417768075122840453275865520259402899083759724357252237339917701815189019610284701373626061579528436157121566367399735428894702000367348165189787621859016763539288236253343580345397332011213711060318015373109430298323565473929078354571028331049281912455720866882959942679723111686917828197930556373727108661511482750892562270516823753751029667407266799679408393858663151983341588421927413287033954438964645418968735201159522102291162341159269029163469636133475508296596749823088944593686226100497399871011946901566018745325042898493756900030836819139036110121733014244325865060696957)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535523668783165995058103534175,89161368752500931068843196841803249653042876695201,20771604148206499716719142954353314,89161368752500931068843196841803249631052644139692,309520136223376589712999086,125622187678091352572630820089999835824,6277850105713122067885224160342673334070001017808817472191,237951202477067261623241014717791847126,113277796170622120851677637218921167640960561660740,170160494612290982733039075445945353031,19797612675508432251159261955670857,11419277491108481827818618628033462587456471886,89161368752500931068843196841803249699222365062074,29665697277200490480572,87330343249949997210080694257227359475344891724766,87330343249949997291230159058227290224380807398378,2535603463052889469528308663275,766336932693753975258677641640470387748764758356771839]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 25673754095523933031468353656092544541227721368652924395232654429127852748003467536194178680076209355659927574427379538204968935253860613035757766000503649852327615895829409910010152178018943447451383649287311259510042252328037415068484617891516635987203668615202977748926568173521909194668115524161031753669672494546789857598403282184891684367685076449042405085529908025107158010082971151838459307150940642513078031641997546441085146202633994151159288997566913836016500812396832436259138091426589290043193448346470506047832933167882309715408263843856637830419810920633353056218324990586497935156135254349472612968644564061967509855017287262761368145484928425739813276621901762069563522115449869368139873916301480754006486269134281726381482653516435253636717352773025759966978995253237205574799594766132204676401644774738909926138278554094211435125821389463083228849836531381795861743324276107847560635084160404762445729088433980992650561501462253590513981554372348922769694235503143152268829308670256200288354492976630786462464459430220414415651256907711815822837728607143620614378124974132840555247090615907574345699957308029118971808586175639310559244202738276996479293725493422418015640559108323043795367059441925200902415641446063205655188578720165213733330640587872815088512302931315113130244792468933683542430325293573996979356019526876808478291251105529942349639526501528675120844901913077201795338664298210274541355806373033212520589304029660124406682155604452843971772887117845330842054707786201420491338853852443443746427445838488914854823868573381504292788089834677245303965988452417665859465667472139456904679464553672436333071038378128097659314988673097388039174850769462798336377994226920880051487896118064044454620930781438807268325638328790605642171326380493085602978079016288527927413826150813875766699570085151233622164420689026863799155496588873339005190875586004405348871972458498326273375488403698634686993030313069856582034102454381626566661349093953311369440389755206034987003713647213423719911155011205726246387833722478388045729074558682397766439494145122092399732922463438104383285372118657977362680180088961508450969839045826207272834709671351128368834915021938896349600021559331858351028086604321528774001275698731058744914639466013370489416377370624296500904495940809815921058745972186176772239871030687877107881228453341399921083473223421103355074579544841217180316087434533388125001844475051110903693970658691661088520519423656673479500999583394894214839070267304879343734568623634858377226739226584385580864498903518811498065777925754954516355283689871554021426082546529705856418496801125812357853388994041934408380180963836392069290844874642108195467557494811846799926012954410020619921118214392446347025620872397869915319783251505769397359859989354703230996)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11419310162868003490219224819935459533100139521,1328607928045107887221026373532447021122694,2535586537648440792181858518151,3109852876785516261938761745544,3050406367014830200567182574729,4278475537019274897607071057051,730409932820487636621127693113368833799445574891521233,46773449806562797548835063150554871227122862671058,712455751250428917811063412607836472606701178112623828,2535603467037908793931378738389,20771366469761225126838818269316310,31139653351249556456682,279557613266996958626996755637542261617906116103680034430650752720439731995959,208698693768209177803554084115024889144,49016980845899240595229676109108211297839352493927870590010718,49016980845899240595229676109108211271242836888453439070061997,3119763660248158960297195816373,7181536936628081772861282191551364370730501562,6277832145319501251471745936902930840064022908832511346107,1709718859893411921792665994759421127738816,2535523668783165995058103010753,127329562994341421221455847918256988946659921088793202558829981816179135056460572378711521,4697631723147789360701311018829976622849083232192734651961117364022380483307979016052984016468874796588779000,1043083780049644939836042349679060916015767981421897744912287392928843786003812791089254811135]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 42867172019953558967385214605256512353270736947434207776929883637955954901697028839697057043553710585784134221717544037215542338941263046208434607018484035361461335154628099825447593351681474904146648006292197774399816462364154512566429444599527085399490178814242550215306120498993747101030035115401810815194412477669566762907056706905419203537021246842241223368562184933332351830138739067008536537943983846659153940721819626225816245059661793624532475813160973703554610075500715083443413079143977139297615837562160854315916457288562644350834095676426800065833891916327752766176551097816607253911584793407691247893843202802791936293719969252575519684492881619489742940565436448086332066851889239659769074306136704781547172535490503934421674572320864702343660177719245115008589681842828208661090945447836357982449000896285934603826119651018643417387583035206884042802184964169504994363560720458141739484980882517039815118049526935908561617848392243624205257852696440456526733814882713477662361009760863513764024999169392553893130849629273901481506024461433222856016542524639619185367058201664704192712246875497702870987841260505823427805887476186285318405707707845112240398640383703363968686000000279321429426526888313769559346601271346930010990192083633464644353990053580373576418881910785605907297903048635441258435084346761964866457233781600952703204770157821937725449415772071038868878466800013116314500022342011265625390240158088159735891784264971170437320292058725696913102875945800029316171115594092682817833799293717039008801707005961989165336073896178645570402289736845652790581011498288361196515763441605645159331842983901245549109523485179640407835093764953959255888246665175752727662575992459663419545472689101559589392737848367156765790842803237424727728683021715026152486935552375872405061209714382416290111828053061039379374226170846734934162427583933212989698855248670802466516491773035998947031422776717472061378991135841774302012676262041784296279104534461960000322261795870832957906866636623352851097306049999856212500469787586077316015832887527743600482822137377036687663266063283012738334061484682776398743239868624074969165213104090310938836573697733163634691412579273347668971284039281370300253724095682066384490003042377241638797216392546791718907408658362938770359317584235334784583408356687649982205365187488979881950927391015214200596491044544404184443278892506065736379656784195711634085484330698930026632585680867231862963518969009229637468559673062534579342416922808888612295997744122242371281103363415562613288019168010658667505613927556355313588856415383067401692091851134614909611611098540882892077272595986832610885385709616735394319946787618416837375390867525771499619372051773244693728388680892652246138229955196227285727949193788746603160071207359694869425862350995077362046636922915680393878228212710721535641719468929)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [730409932820487627315963418994727530357657785244501725,14814473436040829677992392871794702248157913718637792405608772025114801304385184777960,730409932820487636621127693113367652343109537621788470,401547107089606578956300114107857182982890491764563207110741903180,295012731618481803659200457,730416875310196663638091292789865400719256790368176123,2535530923518963712050282317820,1239259860559449061433731043859274943634690612367640575]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2516650092116001256556499066268716446289564991242315465937700035664076524547941790505738058430706067973218618180647827653836654590671923236938962260206584727702758497579787964501316923978797381114135787054715647149633422203386281731151621158445155458329068227738667554655843160738281820722139451625579933080577441498074368041514382128136099588325246306366699724375424685730777534713100744580517804767883464600156699477914440559077268199207567675507985498815295767830535186031688968032631795418410628971619819973323374961642083941694841316130670880880562326721728336139631072325758963429167617874016663871622793381841623073667671143046284061740316333136191904068737675779911549170815492928493684500516949570851975146981432089742175621563389194655923308426129159312268855274943049330095671383559882714547584356309533023647060016034757831084879935539921827029134219500578329697187616199465451437201305347739846923567165941949859085573895312988373941133261344957618323110176999962779370557894291098692257132227686838968146803117631693956240769176917419405716384093926647228461236552148939477837696372158781136786155292779145941273085661441601130410181762897724769155136053877415262236730579686905264165455268838102088174868719956474805154613855162721893426687077437897185571662147261444817765435231496746526961793254685711269845551956651283769798768500711152229098494544939956486036969645223202926886770376291198531917709799979997186343868524146180452954690219712564030522970258251814993638197905894715096120248538204550247544020846661039407827732141806418891644992788208784872757855607726045186210728172460967410835030452596117990867696290290263535563818744626748320743577271584222855275890035986995963240548945679425655251571507758534857329269293091210546488139504163913080078173842275790294450069030839159716854420663671572839949866671141951620673177707709268841457952415100045401343081403630142653753366529269827017138424688879600365960530582488619667506307149330802088241208206081476655821937120492716649980394288654590091538000482944173905972414170222651966311939449613664947709089696856114648060830867007318279782865773171605078984679570254881937965989687242501523188807788049585699186921436380230406865344163391914845494943250098710927703408094759492430275274535067290507004639277342177030335288832006354389543773180664123334146743702566692714636949167240258907937816377435067069193406245426674583628812248125321890411001410837855840164950318664247039376475795816220882442802952593557167304403291904675487834881427720289406677809558884070363462409910668945194915431046422111326927111361571943967891277244671932310775271341007508862930778422913366584342424279311424939327261503886907946360015596292173748230270572676449538561138295512871735258638300391912832560676)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10883956146545523812114647313873880063587305536,5983518169665434642972372084976326967581731867819397531718,15701118582513277272442195284519463298136000586,3289473901278057094808547115128585283594411783929383193116501225687116,84415876716961412427884176111985215565,93546988816103059577860400883788877511321533270099,144231542195280531001880487384172185686,10250060587243885172327940880970556827202890707524830283866,18778523406624804517959340297076498156054202461,2831105750530578764275223232555355004313791354919277141102376731144809171785599073,696965418741909699177306970215297899219044,1747775317402302949560148850773945526765679,2476135189960020289121201899633,528258390901041596885997093360236757796717222132237335034711689339,25962752021863400093087530717988988,5983518169665434642972372084550426021320338846157544278148,2169126050772260778434832582790,14273669416717229175973176833775389386764404880,30507051718885703715301507660007571,2535565986352481416028188264596,19311062682817864531690915555133591,220752856672418559759741912348246542780298791201326456190032062470308729112778,44215152809978762990677700075650505004337710254291,35450658711017613669359714656037578366402292508656114234169273254214027511,2416714057743893126681283152121,25151386377154547522457341328345338,401547107089606578956121506684485969420022017579974584932921952508,2089872508490602957958806456573,17120235577462956537719516887468287,41634785238561183137363620224089262715010022701869394340397953115656997132,231611125844839892633636181585124241404967477979395245716386072612207573518614,26947370199269843720683606301205497281616628531770195834445429930812426548,345593963687814790560940330005462673063906847801617060904688819270100079003970,49016980845899240595229676109189430106627284503600994760706380,1328619228268290530752143922775737203050830,268412673481456925527787856,131787672507960654454933841,3801304193355794771,49016980845899240595229674779636866225062494983951315310135640,49016980845899241219688677885644846695914258544854107551615330,89161368752500931068843193214877153967469050644837,2416714058481852988010491693416,281703477394408096768477546,1676988607523698393455331857067281700604271,31141418773305313675637,3289473901278057094808547427388024041907479650948435535488157859367301,2416714067188896361180948875656,2535603463051736517226102475153,10883956146545523812114647312919092751181466003,2535603463051736517223954467221,2416714067188842309187447966103,696982703330798934585419080196375429761434,696982703006072368314323423970137694259611,2089865254935685136043339631005,7871663434819631294320812791119402237265081960765974333866,3289473901278057094808547115128585282296337569295676285983881438349740,1897358344798243846701781675702251716695874843468299839709812526535132271659108786,93912364154657058018527619381804648996128752060907,3179152131248083701746367908332,2089865254935775146463235885549,3370394880902850317262306831262044298964585562568604220312195947219455]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 117467639360790685919083337631021252094034317243312612619205082493301927703069741279579217510844510587044234232108940920247690886337312774218835096178044279115529213118321559528066365442231666376873449507367230834209372381008494971757438624539918631566710617410231948037496010910565609801355318558591479744503799519406616235161962157431665619320967408738020018679166623207944192646303882962288124735039609426698483027399232608028531808970375657886650699358388717275355946324851634921229536519793582966677737023766692595842256631307301045079240709162792891732350470623145960114933565574052523222190526136153515943141282101968766695678880054294154142801729327445346347207690503172184045057532286992188451635922600437590033560557959673435516644962984666078606719039752858483443539730798790925930890862935799092711914397871793497470324822089662705195082164095484811418288824332480235899243954189213853512055599011109495748495822677700342087819591027760396366728713980925323361159058762377992740893869384739072082815547226435178983588720615001161916980508780149126896842182123984233452511518517452658326925255979598491917979793181395629283020583850783723195898738877090970504408666751527617067426798756242877077693185683923859250515035402343967929080304995195344234776257118767448817371754530276719936395821202333381032629941473555832611412079724411830493380190776672044120073075929997205763275636433542720281701151181062618137722471153480280328648972705455411033375875651462438142589497314660754917484204915599519722011480989372645316246473791908460696432369446693272340711529093481683887934565086248564339539761373230579224316509464327895354750031471868354347416481955473220389657576691678106527436848974814398745171874569275955487171547183831783034287412152499619273436710316971249528690335547039311289662433332555657848895952860424955188917576892124767445875080839153867994236564496683837571260367261456385152963664539966870139545738968867982283456514734093820493665492443522020961821825164932034423290031348419551682654175555860136640180614198153996208100954408495756176353612809000285212695324011906366727990900850643126997022217357612644344394893122825318185125923163563372207035879009803746180852038137970638478714822689442582910297237375279149796104435445892340856230683499074938657510673324787385551910648900989721235567520940951852539907461983957102882090358851205777533848622849186831401027356293500572147125583200711572690070393877229407800277229751675862627520611843277518632522029450725327930089383024652986137112373228891422129186442273510658240631692048419119208127621581136941390954167248369030366566873562328396977446561386239028692105068521371450638549021108652546736615468264912350550054289153325721096398091696612758210896815149407007758454520253142390984689728934806698781976482061459028085104938962234316283297205378190100245667014752626628453511279958076529121817394837890392392688476390404410670511403712136424168309731150970482204028)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535603463051736517227176217158,15165835354229010283055492889217943822536428105,124239058483274994543424200109920762528125145762488,68463436490493846029255085895156419300,15923423603954312148881274049119017631467850530,10883956146545523940868879783464983235086175064,170160981182088304047273368893250358106,2089872508489161601566737648477,2535603467923658562921021721438,170160413353895926808074906116721429344,1301323521556566432948277552972352617532265,3289473901278057094808547115128585283026791553388157288581140967246702,175304869889358400647154544,25475964284228668315065507451947889,5983518169665434642972372571912605311571291216191826086789,10304464451482188981087557903174543,229718043531108428878302098,255098402031207934277405590,10883956146545523812114647312919092751181466520,140248563736845262069552200040003357598,206748599865896503167896479,2089824137583921069811901090723,401547107089606578956121506685815116097938762238206405222364793789,938565971935509788366946381765194316776959484564535997867071351939617703626940653513975326843189486078975]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 114264870463116667020876276164141858504514793933092352500704715112997646096528753647158005778961434798734273139055574395078604181007909847721061524069520159626032334774638463267665469311386315798003103379836741855554785515350082651102792582614283333691195531051679571358483620835171132544703719577628811097392772427009588519459832733132119531396251718059739922385272397561306397173557056427588134338553798602576248325544109819482068794730703202297676880680806468905903357560375470016043064019089558601393886275555748853236139281389486315207072173035820706713483280522412484381264517888719344870852152221047931516511594516984177996644051161784426416072900302829503761749591804268162934481809467847397709445256230802397885560315510603035473137071097023924207316412748787093186277243761390693604190249702944958125878375254368357258465546618149091757357169100242504438206024552368818777111327383947359017031596708985459295560037884113236354141851868941336346016892847440325407394157349740268076277506680608061832491766070104712503780898945208456714751441095807072400513438888996776057162515693508907868960525209731319891728328699287847738253258456211962512737640435108564113706167764620072325983868549705666130606063588341644979352642903621759072395090604943063322775195390951109549900174250175928020776908109473226196617931285474993488954604574431800446917217389294761757364453711844594125360498570130837097054328513748553797381548703885063883481452267850311295501505221706030427673302198049675452162114545149873312482237896578749612415316970031876017324172581326536439191777595329861443328481329550424784342034384367399668629768432399451755746235556724919526853749169829137039645934833418837299010815267809723018179337033734276384597927108928044078032044056565120601449345264126650054678514990817834544290366384757989805756187831484449430153555324932779379314209445787946247704079719801123242870664373649107051064978194160536563017729021957463983805481104039695133355333983743528242923734497749121745777362228425379320165422506399913386679023961816305203951982345893157578193901338321509271357069702096440573170092066329136547243001974265347445710646968173043720019988227418799848452896447465124972468446481167248997397723102286192504323588504889978610555686628970344620834661021180090220369249849323545009465199571871598754797520229011296533214968119547929206361835935919444834248962722926867077538811994949786536402450713135828824230763219025078871091535868551354199457045050016145623271040474533606800610829757117121065113829530941667064078530622584612169516730825371246552906546018301111606136376664517870557966097552690384110190789943237199916839597816436765125626081128806674725440505974264502338712944693853605012306296559945210664272952233989840999407631030221671975126702623490536248157440713184807088670591518047356784799460)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1393958760034841134663689088052640619842701,10883956146545523812114647313603639894541782323,10883956146545523812114647312919092751181466933,140248969385068773078003384265558936891,89161368752500931068843194423804198576590032915918,10883956146545523812114647313657683090070228437,1393958759953572857849591144051878759779799,797442096718331868972650453568568511748744668380306120221169557871939122974781039388129072711107086929394,92968503033561060379102206439369005377399918039526244301454583412945752439946900033326563068381515263]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 21089701280970405636069191055100026328734681645684676883657758777178928563727821781601545640451439042390038864937357200710120662280321917936656320161424222006826268400429763149452971055336963912699351291806405629484521086485039003567617720754045796056233288009808776385252349449616238793184618515524729823305471342136989627984390340222935150778596889639390991281752538213638501511455854673912477452778632499263302930686792510965946251665321481999861302235228028095061407084599105438661947020538702195973849045230830431053771775960959778060722202651809323106842397360879329044986366496686729858731227465272852057800340547496546433908536932202066196579760666479872096564616266106058825522868859024035541702483346530199925639645077717908367780621295008367364008726769905675259019243841821729058818939019782012676662315278962670533485431615145577447603412757139556993646795842311709623157199124766607415830561519563305605311360051345592647026982642576033133732220948506528835914598161034933091378383053484834311794172108338230655085668164232198868804824376324776834844844381325840300836228545306540654034918896068524279220846808148633397425550935549040725732577743911854204108251076742696901264016737343796321344379112895688091925605213935111627789964786631017543440455866397614010225779120524187461533560549006141457694851746883992760125836113461437131770330525672117235636697377069123219597387906039533018852826034519915908026696723266738869075239817665276246916076980593917922894702008202887547832872636808414651651204694198984230999919545378202957283521320402623623980858396472892273806891553651245565031717188334211701264155018817819773307921028479642898076790279117361798698692077400036865985444629211296809162886831049877544252451026584154137073494523966492682184031778489792773884296735157515500339960456351567701282444818314406649645695626393598229560783967154100947100740562515268938731968225954460359393160525722103362997098899998422536630489802397786699202501805599811096382289732901757227370376327180212541254319688152589219800109409623554760193859660874395685736306917429794034243433580211930395702765872756945857213554205363673702606862465759200523230067160544650463558737662172694293106956087135687766690954449894943472824980925681604795153987747517537278474402353723458144450769313528822603569761796625490536601168086843969814405780250931648797426948439768325780668183334447028000524727526818503114342096680349443890746378543293305504936746953323504463079519878005828643854117623594821332919740613043397427198218453141145355172455746450142353224873778601853865355953567698489388111871550673978237253026167269302898412766841467668960936694760205146197729827750509381201947214787301899819160402208981026451043412945027080306787246448589560759322237)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1328607928045107887221026283302122651832143,25962752060549764298607204380888912,25962752060549764298613802255961937,24647570480965761322844,9220223583782007859511131678725551476467380938417562898273,255102091992534220307025765,1687958736883519081410577855941677208555370,1020149643147435606572920229740,31073919300012798323253779356962688,17038918247247482632209857354906794385519366103,75109252228188723651690083224048455646,17120176106770980056531816047103992,2416720115802437102241698238459,10883956146545523812114647756811983182497763325,1328607928045107887221026283326314055127038,20771495222784769132556326953570303]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 30237806409016295302597370113446358304556535933873580337256421987541169247733811481291696961688834872311421752665895478407812285615596151872760199532651921871525905731494182973054326395540021731931203049255769628936349740089012975472584638017806252616645346578625072522316300163974281300554209296700934933722631868584683855766530112812894657651097504989466673970251184993098362696636845872975692982789109395985344112444058856968797429176195696085093637720787927907098755971300620403399630883710659682961835934409600337750992405865641986119343766416958384830591239182062530316916524647729967149491830066032355132429167846276856694977109312838372288370351546095904523326892734350627380787230329550545530767051560143453608817324997648034830037713645314609616737179342127688196677677047795118900827608986891351370065174791459308626871930209763802611720919462453991621431999845326519791631772930269731727580454372265616606171298898090332492055362160461452760643507283138114266424768596554951804830985362313461489034136616988716107028362492647740961724805641466049752546880101509453840864128986436518684645651728803379244823417422796449671975878736868780162279269211371293063766469595216118157966639873701546910049678302186796599241232605394869892532038920954495614492128670019631138838104706530456195654259132352938646485550406162851370080526394674366090851132383832936569356723237203119813794463249889174050279025148437780398045262754733710631011430157642249263764905067867639021951840451654807790486414187587423421616921461191080161433481919229933376643478064783288683623152139950867956842356395720212937468327754597774612178665892939355594604595609860725685592054078495796346819916697785915830023540018768027788435512851744561986844792655666161638383862468517445658846886262884638682703703209488188563538263448836729923897286048548892332587831977509573951259523991309228163716512626605139926032814226536360784494399957554856608045956540377608151003230860824450348729906062748789310163386466568216311026247259280487783731780808084103246366345634745819965857040162486739917699728711124717545534230239707220275715138128014754342382698303389165810989914371000838963697182223283944715253087725743556729762160737801785606025755933505890279555296267489577538683788348890958040336131507325649148892702589989097907717335532157411058918770765134155679127539143119664354936038498709194047540384703148896205186461388530837355723974287366317913533105509450678640690684547484607059853755030615435094714317057914669869818757042720285149089323114143876943465120733337402771679441489696909303594694855820258148180135171173160799805726904369888471296869620530626654970675326712627898612743723797614464447706905150497081441178520922905736549967554396828300453665540582283406782608816786009427833256933361346640211457836144959046924)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309517775202462663768592384,748377999726819856214350960446465436114865553933258766,1328608592659175121239630432856923429589090,3109852876785516261933929287852,162184964318824298441115677722242338990,85080896363065286210822361660052197552,10304305952843871322184807883919566,2535596212597403075311026524367,85080896363033853696772495933120106707,3169280050826692272139925967133,1328607928045107887221026337501450978906423,26947424132331634001522251430009246032399770953977093637624245866464203066,730409932820487627315963419005615832772561163063841218,3289473901278057094808547115128583289509029191311753792318543789740484,26947370199269843720671619063393414009588797422659552535828466592631411145,401547107089606578956121474014719639793031083402677917784032072142,769330087154950619286723503303354123397553408061657594,16815790978650311532749530845589917063464276479]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1979854505310175580876494555466106809008462452237052372862383302186792945298283824485510252994437945631618179689928436062824184643607601509875104488197715776057370363573219122768941558328431327369068513837699225888112245347493237630608794176548125954635283982751848660073414741201738485133467849114690875370616523058934000420005801005327832828168611459391150618957921244485933104649745572065211931151820411390805421428609035968336309074710246730352506284595385235408288633147206588690988709863516022215838248041436667508479634959087717191388795901034481979720382168932392978675336624762223212297895603206304394993497559912501833367316595718270022229156181405683611410368630112722534448553245134842214074815248283385650117653771388910150542172909458824918453705575466782047118130361022390906840786135628020044156507219007545849437737201798586338711209729928787563807465190364825713986363275301749535068063680921811176971332884272356817639704524510889498270789763648674702300151434511629132603060365131858509885646755331209045240112149343879182414123853455080627236389344686274615441103493811380387577231472836323734463383110536828576243955447822825895641618780210905413135264802055714029104892531469198821155655606409244546760576316109746426201342784147959745161921908005874800605036102083050353330248694142507554825866496159524981248040467959632159571083468072356238307667317633759361322614096728851290650702796128148357860741024885158808820133483154247044731278195699360854305548417188066946420611489512079822697317448857044485245371980211426104739702170507458467380248607636802036517577189621744240513261288329803041022775571801156374914510882087497865379811849868771928944601771660264040008098824380116436830250213749487649357660613896124794662519987087460981685684381718358639048970809879366306196014345716663773425031429713709753658666261954430012143269228646891408936920128015889143357309930809734633804661524647742568522611516279572469150897135599011129249575800963686260613571139173910786164308026451686024492379157576835648776016764304786928581473104857140246815449780244237746920771331648880174369211192173884384702248228990572257399994911052814618762976124052041870857890554803379262013903390281166810145241839008869153111241362147748430940992230360556651079318237921437926245250587717098984045669670615263064743813830700219758398829149417821983846011593245782769774381887314196076212251108013460785455281159253650480351171427652507022090163339336722876194016238030792709426208410588698838506705124672900826374250752575604056826719851803987513953603636689447722461657194504786570445996941941126652054350732490825403014666390366992954764557683384502701873549328709845931254941643932058905553562905065547197749403992405141059990524853115469952270707133030466024620228933763211490501188252465584456053310416794)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [89161368752500931068843190792893462095487407411799,3109849250450833332205639357117,1328607928045107887221026283451658380694277,78433620489962655892943373659790627593,1328607928045107887221026283326314055127818,89162127021408447044266624871514775788854260454226,26947639815197587798819589581189605361688738003028977561719794436070626143,10883956146545523812114647312829020754607526792,5983524158900125755807243691043423377957429366355710104533,89161368752500931068843190796140863678199440004064,730416875310196663638091292789863186965857157340124135,14386269381516397496390013163326968618870030953942008257883101576697493682794593454487206513005567]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3592547384510028903932095514915410695359154721936708329955836312315119610617807123294588666215441236468732624158503948247067849486338041637048616421320539048024347760125621038393411688647922624533188474246927974118825569094731815031300425513867111331042249895936129170041447077437606786376798648046488417806272341603724261780906085650215058175200009727381109824766304040114660771769604004807906230655743781975812984622964978424731311301424548459385362273888235492643484342632646320151900561267800864552197833065612236517907143983168159032541128761620697056404897920230615446595246582951478601083372892209138875959708523073976038720137846703184396575166287131301997114979646775517780771228795420709556278263954695459989978620610088599654607199854187497160749883633233394559915538375614536206745253773641752039667753131863223232376302796649737119447821497636158831072943399432863111815545394464330641703998031554448701068906607054303889632601784998374273971462860048026762002044025523853587062793150278708198182040971368244112047455880067949424535320466834266073147182175744967296070435549130772599875759773407252255495571665832898552824847901685268274035276711163361226588627221383208995457424197646664866942650143724819151118882841969652655867622751572882474374834736618357497005639560332848075853168410524674452158100458020695451497337889337158891917436127182731196981060471535414060131994128819586710806206744343004394741942469521908893616753831325822951119316462711442715431968544194482819267123309340590926043143755127703284594800646841907339698015046882625291625585198760394186405097194218224316476780638985483309743921149831532460700109147440019536963027964010158602833718097018171433282423415227826727510809839293554896358116765588895293273652631635422346682343732299218927880812247623885131891519193974063098123836240344230240834721208169693755396068605080845529635853798329433277247887357119180376791333626993039519558266119343512852785091767233369833293718652238600184334742295064294197678203568192592603181132936755352695438813485487957286531194459979504466795511343175358399304120421616547267676896438388184852765523266436514966567797245951374120072105920283634935290803681881184047819609011339289323047012266912676206589745330457799716724147424640137403872336503492958117991229372708039868963352306674522747810424088432060188987482627015152742720495693803120735640294474876283388548996400082741812902019961355168508268133990100370081056792759897812345764648404601834415317526208145364390159862787770253061814750919452425822546828248151362056138489044419191442316724963122269564047702096005236711722384210649141056250031932368992585142377931792338455281755096391599936898810730196168390001430615938760305371178796950929482766461639878522337742148739112029667437079588199451695669823488289842746754951867990780493189)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3070360906481564695563203171389,162183584966443833889285434973403141480,162183584966443833889285445968519419241,76536407876004077307328917020319751839871284052907435110618517,111002789322858787408833716095852402071,2079946075103452469752179762808700253459867,76737275131536451091842445669481793655254534137775618706560428,93912364252663698388642599245666617823027895653881,5983518169665434642972372571922537851713163316286110750207]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1150878819366660077375256991151949953953569145107794337269198625154377846240861369019694023199471479654919121508497098230703186566814886143516431237288861722395238570482184438069280853972613372277836841497989303988613733725454680756123660512227799733483046308470143678024077935263196981057054997164376840372369912879702921142577480899811611024361569955302856636532701951933775373144638120162209936689686229701513966477764357401258426966103134597419796410614724577243221827645039761511572585457363574069727911069630330565389433244346300631338696099952904585171643099056080920838974470158745796446891598561521760789274754666378828224342470391538617410799322715795922438613851784999013646040816446717220579350181319589941297242715594652398069844387394079203706646642940874351950501620144871066269749446688668916175055050674743096809544818720051047627516973314652517184926488206868849408464078394068904473811937872709639960561935394712077208630752180722559711921840100617476384302019922009787651598286141137155267374904185672738240311121298134452562613900778806116389487374735700707008434131025970549473584003287325310318812456018972085059491341380052597747085592840285525899335843015978460362035367041569720443549715595107893434360947119844577010471775311446197084409062186822499213060220601397303247082092639418024188730649079097612750712259899380871687344852073888352744231583109131020564993548957907628476402101068280767978570297207380901908451344432439154660776623926893172966378716619268117393304814746855053966776887773258544987706831670267281006367250588236693636407750222852411270105132686203381326989689581305624032364808292661232078220493739549056748870759997712053627275692558778547620167686292861286501153163407875022400159833982240028816477559873191557381409495943949945566429285363217661076491397401178489413298210127773402194450875736784947051079970082278382905360213852401900798659446949745484705498811991211777690572492128242881729120500855165746449361812887025792472448473145315218355091429097081139877668672612151261332092432296810493026916696286982550772770869513189141100617203671684906829290164616861665460810877092199905148640219517991682988377357128890451291390874494113818685114442546669446255232548584325281805615922638087526468746169686875869317175253030660099789691329485138130744793918320335812962048273314893267555452517729061734299752954062934693825783973691349363544612761527927612386857613147450915032788322642345618391195386449953913132409404628351771471792415701929286485531033674468170096583048844099117922580086002413247730971783808114920760295259529350859925531637873653960595956496503815913155916687318809715798822510806733006076429509922149069300920263665559714687309068027713862286831534157457660546653440067502123217575588303148837086393262600232316)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [16949894958811318695454366913460113834232436233,730409932820487627315963399169553162215426127184188966,49017324148853676442233745119900553936718600563502280728303148,625340748762904195260063376559280152841721091790723552278452557368,5983518169665434713755760191279413838726123885189980411483,11463911639972785402636580218478699891424941746,49016980845899240595229672120531649374979900991940995058685634,3109852876785516261934466258627,226183371661832464231691386929002836046789490658401052590666310396946192193226,401547107089609578689124397757366907631237830311513581946124818147,42076335203936554929870893043507175507849275394656593377066503348457232115,11463911639972785402636580217938195368373049096,730409932820487627315963438801768306659828760086239041,5068881398580631428807544352159302102185639718537955275116069497263945,801924864875887261057018958564988358896837161127815126878216518228469721021656418444050104490953926006629,31141184643297147508654,11463911639972785402653506213637505572456552441,1808407401860452841551805770479757487663792026742046737923055798826768613765994495]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1175722692729982025670219572913559522438299621617104410843082768870690042257840262318390323339584403019357711458566954008819982263538171151910917900923865942384309835045059686856815790091308024531668687750985550015536825774709215191473741554972033583015461612294927022652998421847388035882552086567036147199845448523199665489438025517959928470207334005658065037559705081683132907629501105848114147504675867698897365637045072650218045668722608015104397755727653046765255842364793451340585336564575606859616249771743839550647852212147014266528855545055800714130533767077012333896823114835002420248956021272862822387214609280632683804625156806935889600769843693686175885951005279720289033197571495998640905170184647728302844868717575731289331955756703413726972824569675065486711245145438678118192653924906908554804416387149890844358011752086851724017600643250152555765156179417212231926904077303857072355987144475482282166411753865608141057429747010607451811912078358939922119907968084592165312751101048171249402328946599795510496693019030360833359297423746657440290832666786365961769262713823917973814097666767287870950709193619574391198901657063169745796596890261967099810847241847185595021724612048619510895805222849759277680317229294599921101906014429751594420908084462576056624350935966620395592671326649513674614536008734158299288842337358377972735916805832439085449044703460932623735234711852153500753650093585806910703494496028652508264050131421474161634711117759185078507397104902684503861754554286266672746305591299254787258433531780778101268902308641081109992902344951705753588627989891907003463421960588933227238382176675926462395471606500316853953214899070958276401997640414297046528544695850099827994732519378524881037451479603069100350416182807600854434104909993637565221894166434143439199592937852366635952687481037477254313749910394401561222503791139140731461364889657256108128654702446323006388197377300575449559352613308309608699739666333192626346503754655834372594813810300622047515219490611788632337792802347075504523205736526642789121702040468022708346634564774620779613363162165923717806599921263707494813797711818188724543298818354084730372540712261332485571211841998980754999278911456698405797606818077225519685326301195019225451014835773454898325620959688076201217103379002347876382845715847629489678366805438680125181572519797313646919929998984349515151666177769217399126543886632477693282168463506984594883985388642461820592390838219239749242746321794902578745512828664247973963028865171600730376915016231122752606300738334839301885121578160954206698998082468151583703017678220817555638382959176273199004255373013942342858232000935799349189082540097666298827524954183977245504962221157127378588779399808481198617252043731891741899812563137629490353708274144204193)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [5983518169665434642972371679219149016785976820192634656784,26947370199269843720671616870917852526027989062224822784566491361055791129,70711257465565237558489304433148861039114086366264535867447359,3289473901278081668621307066428349706016709142360675876350937032218747,24647570445781389760653,1399403276363865405595285671135030660749570,730409932820487627315963389284171457629115032275966315,1328607928045107887221026229399666759227756,1328607928045107887221026337499251955652973,8631745296089506537901526420062119244653384353276708706670,9220223583782007859511131678725551476467218808830977562991,9367343155705133189913532993391407115978850481037009410416,138853539502582322753162173755065684996548887239027,1328607928045107887221026157306888349210996,10883956146545523812114645100066408643433519477,10883956146545523812114645690506439745478777206,3050512760898671585546111965559,1328607928045107887221025797001325973526904,1328607928045107887221026265371289173547385,1328607928045107887221026265300920429369722,9220223583782007859511131678725551476467507039207129274747,1328607928045107887221025724926139749554556,1328607928045107887221025724939333889087869,9024064154551174085641263259171074065862895549624863349118,9024064154551174085641263259171074065862895608999833426303,2971284597203671494452747327872,9024064154551174085641263259171074065862463204060635781505,9024064154551174085641263259171074065272167393701930129794,9024064154551174085641263259171071647420528164443580717443,8631745296089506537901526420062119244653384412655973751172,8631745296089506537901526420062119244653240238088632850821,9367343155705133189913532993391407115979138781781905299846,957898874409933037405035735088404492388185066022295944,957898874409933037405035735088404492334130875377572234,957898874409933037405035735088403606890415337319094668,8631745296089506537901526420062116826211305198471577786765,2812828269813671312266017528206,957898874409933037405035735088404492388185070317263248,162183584966443833889285419580240353681,1328607928045107887221026157271703977122194,10883956146545523812114645100174495034490411411,10883956146545523812114645100174600589754161556,10883956146545523812114645690506386968920643989,10883956146545523812114645690506452939618310550,3109933883669921653864525027735,16949894958811318695454366913207912255099689370,138853539502582322753162173755065684961364515150237,114738762486622424602801374005948757159815123229087,1017761981475006820934658665898122499154922210654607776,421298183998377600468114344479801224181327442659807467174005496226,9367343155705133189913532993391407112879671375864238365091,16949894958811318695454366913406105823076080038,16949894958811318695454366913207826492655851945,401547107089606578956121343330338302391703733718231853283020822955,730409932820487627315963260520268762144744548036696494,5983518169665434642972371030063199456603794546664710003121,3050512756323879055266142935474,3050512758685062296700966066611,1143474506311661766346866820482348911022266103668595125,49016980845899240595229676108945991667738149623147597751310776,49016980845899240595229672785794634824511827186680872012011963,76337109970737358009024816636318419463446947858686056971819454,16949894958811318695454366913460098441069648321,3109933883669921653858887129538,75732938853874582169557935973256189876598767542635644446497221,138853539502582322753162173755065630937960196004295,1328607928045107887221025112366219535505864,10883956146545523812114638606055889960273107401,3289473901278057094808547382759307067646826703936279886911454120434126,1137488195605154387993904527394241731876307974784735695,7847107579166171442422052742319582203949832877452127295953,5149751360532861807365106195860642642915335026323542284474110840854994,231611788749493454380373377657381797498049588324991051474101434442494069627347,730409932820487627315963062437776169766806066494888404,7699988007243046112019651428188558974846351811331748714966,138853539502582322753162173755065684928379166317016,9318303304974539046149662286815752120992201710127102745053,208704130048234070303141541431724399070,1328607928045107887221025220465806879414751,28272842510356633073456072275051783427915577026345528656106342788899985889,401547107089606578956121474014719883251270969717870220119234238946,7847107579166171442422052741844202347941520453479380736484,64283505288529276456321456066137247471843322387141956526332390,5082371244941550675947707546885896327515871903386515307993337009461735,28272842510356432206254416697402861499629251161998447708746070354746595816,5149751360532861807365106195860642642915335033581967142597345210718697,49016980845899240595229676108621443345483846641153972257085931,3169355006294408417527798946284,1695017853537305882314193688042543226475927056817691625219875696971120372429198712299848653311]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 9967233721465850028485933192417809100399278853488048695386591985981313921857426757173414461340941481548482153232583754401870832441355404673822374769865094704838345900000731544016228652686120421733992623405248940809053475025728243855294281281954700652884427446748303612542287365327031066281086762455536632406898496124021692473807151475212446161723427117945902194188208926543239985351284379453261588033848403916441862609662922991991281955018516876436841195564517942020188853764365452156631691733056959732859328139422440470722030157500007433252551268806748740702163681850014041590913194005431473374552231420830520684813655026314714647216361012907635964877233206449606166208326096612958872218139829600989024905464950894735922886471834874529681520739286273399340768841656731574715758747961287233085896990901962054846525378563220779683040785559439732893117785123809025672823134668714374761113136033612948909450887027387366083438913601358841231386343726395777227165199564559383490582786275864130866819503039300462533357601812051447903252346190352051024960570378510493655493211161346061173571362955236836153659735590504979772393200991069783189015256448047521028565679066608814421739401973143919168533033685011095897402771294602590420697266858287432387104984284253343460238938165089172373373620322032782211729551180485571120437045832606630446999798569743434092669227270541433791413439718881807533105778529997404943840836110048171169669269716105537044810426041059852775422651555304270556180669617412829281176706584845758992817552346110627305728308339812091893639288592315520968121775077490076750378586568480777777118477471961289436550919458968499985264554732788047500216872630380630527003600553933733380812874538372978694714462555896004021187634605849539351691653634074068611224346741013790977717760287617193858620468624772207963603029445117028588125159365641264695780121793961590079090336364432090158364046062469941140586116293364871931825666945082699545281827009882234210638911334103418424547904844696715982834558817932498532944516735625137514801780967480447071520551058564364922819529182258796612574991715533058296928784857064627077884590646655131645476609164269205332545219399716511867271360513975465723238552384163129776259642513377002768978242417462372924766504654130924538192213815673689345298733391884793510146395052504616499741345864704616022460391099631143828203479386803018474514977165620070557418920004786615607347001919247718894252989595114242052223727350211393705769788455768259426114169397128750882849044385886261574007260292924258444107936657757475567827574534946322027465869061274122335885802295154475156567194447243970149132315955698954176652768302113161423355552162758216289215107828800402892353562858603864800188069349310581364074423438408234304778641967702048288807239752161964359026399454724058129327134200530526242536879470709293272214245013598834970149993927739534505278240890064298942425345493908615121112498521721034371072396608135123831665165727915046643852409302146833182301106342181546422490259874713269512483759418208864988565853920651844853402345776476517027900459129514194114383987260)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [7699988007243046112019651427851868298380399127659379874323,139218914911915048482713094954389291658819012581935,309516149943092677814508080,2535569613129940259915714222641,421298183655074646032267340410126061308968532522700216627998153297,10883956146545523812114645542716213218618825455,89161368752500931068843194422032878824141091691284,10883956146545523812114646280856282304596597526,31141527136799070837527,31141527136803365804824,31141419010825595345689,31141527097216652237594,31140392088932131396379,1125515574192139631287979941250677669962716268184132380,1143474506311661766346866820482348910734035727516883741,112546510030626070225495846756431574737169448622878,112546510030626070225495846755988798805416686017312,112546510030626070225495846756431574706381243702050,1125515574192139631287979941250676932363169297444297508,1125515574192139631287979941250677670250946644335844133,112546510030626070225495846756431574737167569279783,1143474506311661766346866820482348911022336472412773160,939939942290410902346148855860359586407883924791188266,939939942290410902346148855860359586407901516977232684,939939942290410902346148855856731923451281303680146222,939939942290410902346148855860359586407901520466991919,1143474506311661766346866820482348173026402365720156977,1143474506311661766346866820482345811554930554745838386,138853539502582322753162173754179898899687009082165,114738762486622424602801374006391551075177653197622,287755486162934430027799351,1143474506311661766346866820482348172161691444445109049,264785896022613034783497018,255111390304704167599364923,1125515574192139631287979941250675456587614603661204285,255110504536542539393489726,309516150195402008818047807,8729825010704923424836460629908689846448639017862497753920,8729825010704923424836460629908689846448638984872585517889,9367343155705133189913532993391402279537071735831276739395,939939942290410902346148855860359586407894924202531652,124238523129273293571125325422884817943806253914949,730409932820487627315963399198573137720754158191958857,264785896022613034783497034,372364058473490014717533003,5983560076764364800077361464831610587977281928242737896269,114738762486622424602801374006391551075178190396238,379620269830417386161757007,3109933884407737360422433905489,114738762486622424602801374006391551075177653427026,730409932820487627315963389266036094505299904367090516,9220223588897620521883825158874434201749791649189164145494,7699988007243046112019651427851794552281927005210558782295,3070215826380479234160023034712,7577388366531759800394597038912867599168504810696086575961,8631745296089774266635265564243257250906809767749556820827,3545741970973353268924210731868,49016980845899240595229672120937366859053842104210763681815389,19797721619072315586065177366256478,3070237592653150582284733635423,18904463642770898426850956665150304,125620402954761767886160056092097698658,628631757877546607344373314924394853831861384136189974914481970019,19311151821751001351771730061253476,1328621220324441752937064339498442038172517,401547107089606578956121474014718341689138533882139940455510367078,61873098222140791043008512925515499072646570508438095685999464,5149751360532861807360356092531877850790931327915260520012807700142954,68301144713152406479513585770084705666767155671626190374755179,11419310158215705514875537217151295870408317804,10883956146545523871544238322074050920899861358,5983518169665434642972372084996132799284316208000144431988,309517775184437295378815861,939939942290410902346148855860359586407901517514201974,875220383128439,892812569172856,59326026065709973920633,59916321876068679572346,59326638665224956566395,108191341436,3991254102435333423181805804414,3832797777406804747994717903744,864225266850690,475121130313705348586363780,58293620997097221675909,109265083270,4090301396164705704361229638536,4169529558678970041954773588874,5983518169665434642972372571882914099934971991388551306124,5983518169665434642972372571853184190571036685131796372367,89161368752500931068843194418342845438060659661714,7871627507820025664155786294892629181290037734253179886486,2089789081834979869084947012504,5983518169665434642972371841131791754076707307794199174043,75532365912317862451723681445421288797606953753859060386421661,401551124630942511657485496493129330537965448738242935450472733600,5068871523343772234596749357353915029441395140825794244068334558436259,401547107089606578956121457669199081056641391892630716465367931813,34346541096353762717344977084976831010334596841116207292137632249592863656,10883956146545523812114647756325502063765019581,89161368752500931068843187166263757352578875055040,175076843952285666330228684331049725952399700726877684738623766410758316183341801801341903,34791681906119989841608093350140694952871205071172436210375442182522913493577463161853688579448968913130531560275991027342335]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 25741075184905761128036002781771701578271178810758124286439189873656353186574769006308620325680499992594373724898571402539152288915753939549334514600031158293335731616060256541446210978406834980933463390028185833307438405276587385885396789702818604577902524711728059007507310092506276562214191001677624035895919396319545293244887188882947934106012471926309002258734405145607709616751026352883308964006060643997450525609727605072515489460267928284077380834784124441905694484010411703524356287768403046988515698035660765276026397970224082440330656714965861209044884521211867812607381242699088303454933085305473800375900164496964253157635846118384644082547905492055861661989506347525966552749323820572013990338473510000068249708668290590356423358312553024754706814722764000505690158314767222981605063401110171836001790360523996467164018536445235544966030858684497055903400207452533136283939496767064623219221055175836925735636058544764360071945663209054695780613613518761260338280724986349068420309545987474110117939766993493635378763760643244214897567402726889843798553486388282769532429876831590980535925986374489404052166900118779319312061840639100180945813710090419559942493345351703616468859251736024980179724491908038150705828473917541162064507010611742299371304787819087536582272107063959450732321535241724417453999944862711422144361802159970495470732255080943121370874892321545467658100312796526221844526106529094902562301789862429921047509656125733504565563721383475830722049378867469990820173320370396951720411699277427302886470802680515709438724086467073769641368685939317392701743286857669408184927913618752291219161809560591804022589733813366794517716364233708212876607671172866384067837891991012337722778025579375933908381497537831367472548578034605721935974867898226500101619408664011469623514152467315117141728934741256853858109553903523958323845099568963703508515147833111484299711088817124143822047290229304330883418494080203342702351034415454938793159931401507147795549891808946116320973558763157493282961901974150008134023928497632017468343334659793969324910387394163578521935086661461896209788290269292820474535928411977148317670116955687110761573044922674316425378847122577456012808596517454937043578406879179242324410912156709974531973765740711245065026299055099210602122851116397197746918452291771827444071458051905710371399118771389730238741232053037625969069707980552692538703726736918964468245703947203856077216203754588328456868023053233309932549896795494240570315539764782106195056377078532282070132750924325711247404996501832686442266093248655537216050757810496880278186925340046035616833420879740028964035216648711722848241842349370994791648436957156280250167375140391930014193736932812023028304471739971359539057087399150082552590725770219872680709496713824875448617484861236967520061654296575350505266603948487192637897890168198068758156051656951886010586870756904201262827385968887651762367862940558738073022572369174686728382401003690826046745199908650497381528656653400944706947186212186764959990793304278601309446757712487739065388878341307449174405290480943379619789730813822353897987960428592332589492850231973204430503109163499032529076572)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1328607928045107887221025796917763089816734,152372429647893174746546258457691302893181891173638,170160981182114895691497110830899486001,1328607928045107887221025796937554299116894,730409932820487627315963339748430390965366598958767480,730409932820498528315325154716448668667682841850469755,10883956146545523812114647756757939986969320914,3289473901278057133722126387210903007291111755045530696111883801026020,10883956146545605120024895961507943583698574840,7012989953727480184298200822542906578164044696939286584831]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 8745523826806338943562876410169742507695858009253315314098308139943456594055816407158360363603691483640954972104211287103806046173068120544482054113747002308459824878336125319873698951405601114900745883025738017837841494372778372106643226889707110972409252242288868318248104135966264265054492904104063499900912831638404041138363130122882020456888951208421894182479900098886678931859931964921076288030814415045593404724644537404412172516508766167536279056294161251909208738230794307355545250134070322650853764398509729095745368778508720237346027636721250399428062803877747936387789446379465152351139857448199458797453829700248860772996854635844673096896887345788296399155321536696424046935288841103026851658382660932400260127846071439519473397343226778388400290265356296132355287066296449656154645046346569937960376917781062695673714043259636648636344174801446607308813671135576970806273150326020802428025697641461326252960701703526922989170261312611817227772410444067468134017730979562751549620559693571336658239390763347016942640911092396481968088252773649805332886669494863976883870843932889499707399661724203485431584652607918343759909858720133292312817027245580530742807427423395267862375063807305892675167504268058966602641217804236489880487448115918640979774931704654026863020841891101242202433068996443288170512946381553568931554123963657007432103935064926491080134615305196463355746196373850336491292486358559913672646152188234038041442378374105995031650929032397706747203788978474099148031185824939371504654196885770045184356029858924303195416970906636067303513936031016579948826522797504963588077446611513121972079972657142987745132930849609200093712071295071489280972504449851860127334282912210017622194324317047317303231113039410837128831332380249180205474416246971695502507473242954710587081078374995378984570721708465652156974017458081308061488721918664164672606970774525243292419994647258925363928274032357493690589406148748329731632716894479821772838845678608903702676039743205148465289880232190525585554333470063326613094577812408727203651046297216141789001918281092405904777154297008478776232594017886214220467227991050504566833173458900595496366643402881642406110150438609289396513732712152742006060960053700689837723860005117497255193029938057197175612694441451964378910045108277925018955462205785776534191735031790698517917443633323918055058750451193051972504003578451572220493639620214593234976098778072480233030419650369276337872114109687314102933444452573625193485405917198246359897124513233749752640739159055291631734977465815822763549949217148300413831021470974256695134936834297278455029017821680437420022798457898377545252675384507251101276164720406285120791826139200028106273856328480993508042880581281689825832866077177021302579471149513472212553988024685281403278310214467675624)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [162183584966443833889285375599775244157,9342823227051278968179799440956999743219687466640201408383,626986253320225401667816762526548538584282696613489317402133847950,1146467661664915455523347966941162972481520659980017551,76337257281880358484756359008931603481621035419237039133876115,5983518169665434642972372571803627902045264272491583299477,138853539502582322753162173755065414659622818471831,3451274724319462443437059041888758715704618458422949550737895550017436,49016980845899240595229634898009779460895918437493751373815712,5983518169665434642972367541260959406847610251647678078883,3070196483124697587720091852708,93546988745324332370155854189803711176792731475878,1393954771863937306192054685680561054310314,344689337990648261601112958388294255016077574122102929800420446778255475662776,152372429647893174746546258457691302928366263263161,1808407402412889138328878614002595905359236771311673273560979532177864748197404608,401547107089606578956121506683818434220294875563788484626011316177,5675470320542299289349250573611566757966120031520597915016252397379546,766336931801696930110242356768367698256069732477100003,730409932820487627315963448716176037553676268702982116,63078301755335033749735767884581287569723162468607942839951340,401550924180549719681155422523759815492816806790107903919467192304,2089872509375343997605786378229,626986253320225401301638488230459163336681058626942369802352517118,49016980845899240595229672120937366859053842104210763413381119]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 519952753442707177230467211708416423268960599517496942817251208026514897727819738085363242362407238656100229899964250907590024569729434722250436702385964084451777879106952597709177717914236509418826180033105139740882544042483891609084817037615916346637907417612086789950991646234305204226437537182694232579090043914805678543507783584513017947498390587449519157005368791376841379214690654969697487777772297245883828270549043998158825907979573099838357894231390505328303999565421891104704138595855000942388300436422531762839526703537776218121205943425284358035947073188762388273536558197516004395096633155903343791482049222488739295842319966349886628581817679755821144334551268051236726371958487311968132440770981441678716085800735668226534863722133680287282576818824647637449119090956387935075608690423266614742083214985545744792824593895747705216155170321679891940118708123197727553768947681009667504162099107010240142225264397174971522101305653248371921608611406443755668422254193168243563844113599420799915799238562564535555872334757952233092283300974683136172590057794991017729075082229101483105644610347265846957825719972477050449351455594046769589612462998169442450341155772063488956017473593426481733198050659936750349015864620734661788231126278489441647199203217520948888106926739503224374975554656774481506548531341031511450151931243265451471475431440986230303624992172015310331733970286395531586499822575806168672949849341724870501958470346348489111446457265089184978626210401101052149583827124121678461075892190047719338667826037674916736898497131732727783038988066097752396039188487743356366976341118562449947000923026904774109349979299045423788813241702016547003826266409066563403906798410525592733088670381089900911470221356238849022738298527336140474860646335087389910351599994650573109545180365574990365274008018449040704849650875969382686817877030911089164469973813699945770418134042106818943958529627321170491249619275398631995020519105410682636701579939449129554406589789505160008362708174304876374421876112907282473774736035490256688600878303836596526578645759691494392595066674021308087321349816269895014443726337036595201377342200206812016278549309381894270469000578815367233688950207038956547019195287788135272231614842531427208781489726509723018273508755997910486574575318412874379950504610795168452794238232860738581512065467196473390391517179716916771786227380318403627907524607148312652454004735146815089565689978737710882368655904290974930724905060475229684610248469333711034088663702389163966760545846438808106599055907693549194506666432090404061050587166620456306060166111463435539832923923272768074905996533978879109240065092980782354391907961519950316421503080499226449940186783044712732670953160824434331535436929019615080410092740445312174011622468080875207065177093066603947815423882735268729798073899950499369)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [9367343155705133189913532993391402278061386253130041057280,76536407876004077307328917020319751801184477107515593371607170,1236262322262526130817782363141840287374181948957057155,2089865247408422700479169912968,2089865247408134470103018725513,679642399154503994650597502072294379496128605884332918282684129432,939939942290410902346148855860359586407894921518178458,939939942290410902346148855860359586407859735535149212,5136271387199286487463022495578477616042807051828109988012232669061296,5149751360532861807360356003230879784178099700612284512592230450389172,11419310149575724166278790794653773337010823354,49016980845899240595229689403092030177600303840737926876946625,295012141214585055775711430,4209224636489051769351871553735,730409932820596529638134269302311404334725632592109770,5983518169665434713755760191279344924346415506733321347294,280501930254419549094142262,75532365912317862451827139248585500004574565739102719118860691,5675470320542299283356362797291646975385409716360733901152231946641816,46383024924333866708656367941884348568137495658728981112117230004935254433,3451274723917311069638857043648560903526546705315370133690708696949163,401547107089606578956121501233317414911479046588075703769188196794,10883956146545523812114641557534948353018618302,89161368752500931068843193213106284566184874402257,120899813877867913964773842,9244743512435862081244865231159934655213625621623096664548,170158303695995914638586791572744823270,89161368752500931068843187168478015168566455624172,89161368752500931068843162982139410741999407391215,75532365912317862451723681445421288797615218759917207127253491,231611125844831660690862641637170004557038960180483847682047598316491841135099,231611126074025768984345363183247376817263447833486785156389981558794269680127]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 53278818375906802838649976425874278238277118018086830377116194977233590382034082572991753157152110854444414657091931695685023594523555479311966352417726257113622705700470840675233072451737964600773439719536764808364133229585715406125100726848765789288273446389421647186642937225532312662027944133816354114513367093450882971462270397775873609861995154017998109789904432681832965130967463609588524034533099869203896060338223824713714680237850580258229146347631031448591526311558016049938118058025634760737407874773875418474077015433665043137250863677743484674523477128532864751330226015978649368075590674636518782676953307716803507593562364498483415739673839728664592809115248547821835457323129611944562331072661762820628114582393820472675627512370641349963446544895441367501001104234924420225412214014048065454981462637943510020334593970089474396115824717674925599661625715302242548498338541973111448713133482380853203782751190240364006710460236994153101211179074178193136524807011942184069527510905218595208973325356931733265294735414638707879491417897593070277050584007213668777694583092771120583250541867366861433958465407906192616221489452700206671557047489077576042269592747397408434208690643114085654634154071237431964791151336331755503757984090483638006900508351158583258213122713769998747391284534068139927697045297689935995403755167976141770849494736703298407369118047999081697263696221014191309926343553520347944604827108288438157361261640703374481862453370441863595443047576652456758832003853986185933515634128556284476223074608370917645326931455908998441894727353099637135766240395643441314637868487843685622213432017681952362044469236315897602351079359828524113186410516986553428943666377183302778211695031750371530048598764294424030568858644520899238746111207427453346486855428793032980217343674434708643148733059465897568484516443666738548264366958420438493420714295432800481557616057166066923051744558964923373110883850324428403528478924545058085094194608554406932863119678977189781260552858582821791246089551622696227351437989575007940896827809215250354207536872779863530418823193622343798223958450693354871089604814776581429249082984951235264843543896670164970911824510640878708091653300209057137038324150773646963881825499886057528655729747525869124187904563691697687868076583981407495480623960374712388514952945397736635521118281740575825217175901469589625665969548616089045505613307127049340928318505044221264570615803607986052596720982885596299730821082474634644017332817602147560845112812990952496158334803364895797562613061277249015206589450567490663250366949819613295220765273228981142122860299152579576815627181404432929937174291251799802196684550684174520014536008652863253959013949732680881666469436984976383784920929138678563654978426863752718032974867392040524891571108063034606331921756768523189390655521308069053358157047951965882189132232666832922326)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [6277832145319501251471746342620452391000691141684291887686,730409932820487627315963399178020956263535705905357423,626986253320225401301638488230459163722925605324414483080999264932,10883956146545523812114646871152011299441795813,295012731618585174395216637,3289501879074479639086079818305799648862062415647798365494631015047956,628631757877546607709971802492493509040423965857830952387499451158,626986253320225401301638488230459407220823093931025115894875349879,340166209504815593900460446083010113238950828096600887466913118395901674251134,730409932820487627315963448716175889313204128315270055,866429391463373,730409932820487627315963448716175889961722474656621551,215366036767053075320238500677504947638536795468522382753668892322313340298562306187387903]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 14803962384809882215594539958996936781195371721306586861031547669288531499602132595771743932877005251528782594034836779986928352439605302841937938444597751941516666556458269970446737079771929350604278076764599469422467301950934849706265650369764794213277767649157828192346915472354313557602984566855594167064745308886541330094997980734394513181047925890860320504441744313398982343231289981695750683188570746222974855563037919574967840241781161011961556809300925890175030110825157102330547205868945310644797768603009916247707168558814598537077681492698106202034079271221000278863935214884461855364291422666220825513275159074451864674326696086282129133259794528216390360701949567333295523659362936574345356311673408372764747561973112204006025807440694588978993262178735646508831037530949327915687317129165014519036356467448788244577828004756305970188766797290331969428264459572412106391534209671889066101671160078306126020859444150844816720236715319343508602492940450582447454373885772013064816981865883169092703699900064351921788496276532633410936346935890787642777902553934918654613449578436042253368831102909653852620010866720378402813648464568308910853844443538244090385543673232998256834180315124659298400485412228375769243344924366255125293939199016725756640695983967815764474386514577681149026162538043717856136443702981505127708239020378616957570041380019551531159153963581199840992025335512698527709654787569268473920606859721954078532884028273489327623141628755872398968244323010680734010045673553116599675338368857607868031711851715978952165365903205033091670285137330639135245001539137619441610720221944496464191422190154388066828620852283681557431739469334909175284550112615678508738483247392494042571135475954558784812907202795755632823748171590959657960057213711942275598551746171629445435203506474567744151736870685981999250257525634704214144376104190499094944927561680994916440872006181064063496501825213965605846614786015418923705108449038028427639446833189481054728033273534137044406412149208026697842009251027271859164577176120624396323968167218204899260069026313781697326387122456530470692734011641100610416505830230141246723445844412178513746746850053914709893816861884430836851303933977026999729759407021864732519807892069449409227628703885747562784587976440196323747961696967997431549524853445609643909035507961613153365721934455721212996069963698172352658939630984624177333105466688685012858174712010933931478155069507691534693909352864931488117423034782367771724436573791719912251257949004030784930738755007080359761245486410316705755064977666673930328761382145166353155705627902820134706844360622447384725405110803570496866566171607844880925613555859396640243963834806017873221708470604804477493478384002463041182677961327346606951890495843740105608278667673708531732)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [89161368752500931068843193213106464721166964548719,170161467959945384217607486041595241590,927971706764954298782895262537684347710811051700872400,10883956146545523812114646871152017896511563013,220752856739854631344970602325954071978058238952599538009773090492707838551340,139949665828587140312058671476229442911978665207086,89161368752500931068843194423361314595833635595739,14814473436040940348606380254516717709194851545831716308716554677169420674588807718384,1548334351094259043311825022846057683393049647157527872655957515072877286640387694462292157951]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2838138284279918599071473320108683884516637467817295771647758849563496425862887506051377252446715928760972707899568192928535060376973550615964369588905884641551199768231232548112505160441836910887998520763299106721221651803572288284114158153534476604586260337441327448655090223500117212584843797187824366279736199273260077599769333190182024207985960663485091629599281207216942668235536129430421446637177882022195650466955436077605167438164177835054520193853617984418320361755297282395260563702773986608700424022685063493584061450216480123909921026136962281587715075457086006610737760395516512720467190631869171046150036078575272077580566031124072477168380529075046713747111612379143376398041810018817656746006228553648099216467988880027992200767535506356733991000684330845415255667559668176284767097948337290813402582234769043734718654629603775255123339982424725986799000030024231735934589594419200006371900137228922338159140777085578419820476860517678850801911597926174722479100808191326448305964430708259355595032747653921215870852017368970416423912476137644728401566885970076088825310960859508917581833554859192670420568666774051377202056046912072814132626667666312070592668448404692422478613324310337566916459936218684505269679067343974508957297359728880169925792938289751656109966609424612277325209373718618147753045643857687917175928523116461105182862330468727985146097192252887505312198459601306362234497342073690774348046130333217100064877291653137474448602692076239689581020924405725127012503040279170166244454125328716843756625838504090953991659241035120188544435554877149680344345344225920435902527866949894564058128700355954117225215847311727394679187041365986761554229833643800683955727378469489211080943515652501988056028340544809590618872178258037828586912936891961571390182242961314364853665094667873067581110418679283232997762038483048537230206124886496543055103898286927966837534885775260389601018489044011164328735497811272003191791399521512016040869863166242556630392905790558275932015716558807487400798425273046200371260642967288525359886287931399334654212448711124146277198994421296882889982891843974140932995930161813654774849194719731356477322686125454550967699566855885889296218038706012985613663092238484715066118769585057503825079280430176815665913931968648282346065765623365439747286064173365742751324585211126853804866433536464288876946819763724968809804065767841077184441779281457700510038457497370120993098649019771765560508600607750241761342048747633751768440055070045566240688956440234456443642786741712633421476655729677582363089237604386196345001769242987480000261151902631366677699294082128162372840265851954400469631106203727040481322705008032763267282968761182267470201030495838234361911753829041739205012699105761589191432598753530458565895647731659483852328489496626696)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1328607928045107887221026229388671642953274,34236814113415044673811346753338904936480078230511214748655586011096475195,49016980845899240595229676108621443345484289363011741286328032,1328607928045107887221026337494853909145344,11419310149575724166278790794653773337010824987,10883956146545523812114647165435212153784035116,1328607928045107887221026229283118526687025,1328607928045107887221026229362283363887016,1328607928045107887221026229263327317387226,1328607928045107887221026229272123410409448,1328607928045107887221026229258927391827947,49016980845899240595229672120937406520283648923207871591540725,411425156311147410145515799611535541856575565170289788375027083263]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 45768810889318273635817416255627597889356477162392137081468902814856247936052441332988948347028539245163458737699591727265323238797132356195937030792120932083678051627072694169651755873365236371547788333507280684371072962643280721513712791590771374971199217114777760772666182827797927462294620675110268532802240384305786574823395706378296154978353914421887446041585178726377077225172262626465405147053708989223983012114979675281227724888690520618438767589252533441450862022629114882990111653986139884979382625009680119924567913099449365732414918362781000191545551138527175408629946489910285112722228648914261094314949795433792665612616193886927298158953191535339822318732017334028319689565813544261216311144545366560887774727429891364280686361032004180863812449312779522057614458036205818018347530012574774074495275080365873771383166557520637039869482739268272844480666233950715417506633477616385064508447548092587491431745014591286217387203767565097868655341390828767987979954843720985750532379313985353696345657572835893424006258034454134521302776919568715781737562827622911902926236761415961274763983463850027229682563896860369336938402945221356883544455075140318018068650270791618651969966623232277350420831269453856016085769034324905672382378018696115628907864503922370361180825448077942409346866477614341543280678609161376504525821828385203176479518182427476090484810338213384026658904611845701457150605521535215650454497965212682655206787212002329659809570964559112688982421730414765212223847251330146197608667685734180656852906076502677883708801618981825535966420742848196989195685238370721345099670328912796592815840852227388459506609523401147239546936731600116179009141511089485515922457487285169999736226108908710980510643286689485984025856168077566975765184455469967624693075666776753130806337463139973695157856059451397079418587462533074465171464323113678478628639969626400414292651005988435207003094986600745508999783083284826073913297809709386587723951160463127440294641927538352972110730865446273198585374216802590629139180573485074514558579970562665842331499919539910751984293067314270940990904909374409829931514855828290069668359902225192110153491454121203450053789475877091626391506534327581959878897712684750142894654456806425678705219827301610508492511926207363843769540170503563314083294349472075998044365144096416329467660829751062691256002254248651094420305337812079465352978507466339586548193503821185184338428927947039624940669800959814431690749064108850508549432247181294093205112149889756186609554317002766144622126299253621934773874475570588371982268051600437136832433741580413026129882474649142073422290869235834326515919258292144914714930340909762309620011053515009878791700057851622379649406635698890950784905045734679912856680017305228924431432691325035089276)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [162183584966443833889285428376333379602,7601926260694133637499394441357032512671356096778848954467,49017299628925022588012014047805977050003907476706473697798378,268409573888082134455544043,5149975154174853888004634591708933010066757188456241536721899886668033,11419310160875866060805818807685960375834405161,10883956146545523812114643771090191803613112654,10883956146545523812114637277818259059147467126,4169637153667247622693760625019,10883956146545523812114638458427898575262247383,1393951447820025694639940287568012966390232,5983518169665434642972372571793717128176063542517073635836,46052630819067157028539443456572259505451475119182693666448898070772902399]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 17062988314770464279405117123249588634498532064064247349747587546650733906920263986322892795200084700759132548772719392592646590901916784310608883867715979848169010825262500812923740189379927425058144193410652642973311316854593867724687009490433549848366007554994542774852537753907366433158023154440815612366775460376313407320400788259555342060592907166961649843861758558775769864820983326517184207474209289521286386734426799192442046032154600480524614775946343032906971598944305607849054534362787261374784939431906280528949830021442498936691919050545051503111370297902800738579807204046897272211559319590589298986572823965083587817018101313226460540308433638024666351044329028569223737226983885308287046237561788904626814488075630762135703052631719282090537581599640833202352269000100572577297682334853776526669020363552921066962800010204553676894970904717592133947250391011019948996762006818741452649222758812086979202306545508800447501745237339323074789742570613624986830999566158378716383050894550465881317700910141008994378170793047316969993311266931633504008468199570117564142844815472783093814284383651102269629489169687551124631483845465347567028072081815779922843210474412349829381650498871636383296743526725581552794974741698450324389780178814038080938121090647311452014008395389364738950960931624653593803231946141738950523205165497562640101332792272895912818390824571639050473684482712574020742347999454737500914051135018936335777614454073470720468838634019848610221746584333945047176429306445772192192255986210083838859971228966585028809840345287680799190234779290008965849942838237810360831114551922919056688045898685567975860457328355312690093831820311924737186248797415288400345854726800160311242142020235194944515777497452538138262097146225696552633741435927797386652021000721372070498627210906717811701469844838836226447543535489154652121486638232098513271191095142745605329095781381426438334050905317333344292356968469724181549450439912306237719236317427287202543928393075367403230312781650409676146471483984406379776618192767796991118644047895047830227337367280045573368310571546789857697760982866164001497042727038490315491602109362134025994787218076296254831049471104887590081280823522853650052111713406175719682636671294915523394123261253706810881432084118685385059196938299793611063236593421270088383965026233169387191518420745652614264247426150656877571825983967728224626362262910830776787222699685502800954908168286431347302617709660360231741844203151495878682279960251529637224801339399927725252741877413410637167593212008131143333530897375974155229365379592920266716292670052434380554085622337885337284698052724694123088348927140453907886728437224181801542516637835319666157849548419524545385959498108704412259622635101726307403430435061815207566592795447834720913395585510465051960839691452815620315606971577412871431410762239391118564616765713380416387331713468)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [730409932820493083797454419701025727699813715753757389,10883956146545523812114647608048983527998286564,1328607928045107887221025058327424201059111,89161368752500931068843176286373922530299774692155,89161368752500931068843194422918592738064606358519,46495299663368436958647978510793480331969672394055508642484966634256165887]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 83457534364639290674368768540044960277081974510397978961189485352766471757998508440761595659897898671270204745383207624207087890644817110997062724579449541159749261077038560154057687282488008273558865624875204976791158780473721233451404589986251502720038703206288064263384510670692511398963081028922828946173044800028912005066650392787364320020307374773756926035490494657652111330401216547670083594604570583099414856462242522376715889461085559646452339694024572957230472912130138136033837267185904610919536828178511490976960617594252000767675429496074348390355472528435213938427266878520669741627182424983183232625954605162922349220566020915032594398457921582372773576779250656196740318994934945732424569488406741148183537683217192383975016346159510415317542450341859955709379904323504749367972662460181740311254562368893005359022455350012125481606696432812498286072357365999647927212307046250682171139754561854492059872580677445736559707997216864262658538327036526219516611108693640898611435268505210760422920765398047952852070421401261843740047440916978131686128957336111854704784462191204351627963945445435668327281499685265698151283831964403777591893972097357962733546747117363490739305522107054019970687801259565180160744520065878556370200059901255965471493464706500676022791837955056580796584649143369475553716010528510579497134305655126204229333242251641946442342546460771126584779927533716082230725923242439056259639744710309735842580796181429922137271823148722773423372215852217517849838039103727329386773837460491085427064058247954037063063053598228279861282498709875579041528601944121188907129615784003516589896405997011353432888904503603165537650529977525698864432943651402671934224923298186845447546712152430092809686995627875016995199980713483422207217697989871392028313122759166669542563019548423589707630509960028754774626421188713052106931000888024655764964322511442391011929213498534349726644668693643304625296156205432396088576957386023712561033920930742020977349291734604286755137193404032384677023138746260122996506432705527701590550536365018966258266346285183034069526380393408696948323724658797825252298317134266564955075206608034421570530802365053370978973340271629526178961453555020690148041057712641473488418206928612115429935511933933882352380054373693900783217882400681783138002373693914138191206613985511730372717789982546921499155337660585182711689865451310166139528509054975400656814767159951126023300245619977507009625375531671899867189065452348025431312928749776307720372719869097852337617167096197437777273855305669212041103304640210082089336869300652335095469861880739489489486146354427182259398102222197672162170443875932084942605136330885842769261940585485026347346016988548551273611481190606931202529785006385020316564406526259603461007807878141869722450100972307980)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [10883956146545523812114647608048985733195557975,162183584966443833889285285439821770190,162183584966443835955446959979369524687,10883956146545523812114638310817912788104441322,10883956146545523812114645689587599866499886571,5983518169665479342468746606200764311103606290160349539832,5621677136080789350226845565838381391926412168489824623402656396668415]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 4241684219205174195423321494392582427652826478379300766497891505265784555674368049251155718479086917763876277825711797426774562719821397594688710598535185591850729553887837572366524661248977874853746137881440030149792050220200887136383652414830127008212904784504091677647038557803888467135051239051574662106879590284794549899202613461141522064903421717197900657756799589801583013718231369589615258942053769039217510592325749055289196440244652796974961169810932740424964229162232430699758667055396168776595460508262265950810496817012980925541331322936456742363603745884752893011802654607217465136656996580094080785395575380476012027285993406216773756340145748824830248759464740495554919486017631331202271166176922345985718783047460299865859202321555136304441400187031071934609190531231103353862992582990280131861142881144648089588210142182716666445162108917665229867948751840553009166337252948946480063677509300077526146992074452266179160394708266208813953350881512099984657185289818888554662003756504517460474724770508131730481571720954103221880390508829501582321943073985844283891787937776300678529823041421791553903461965541846117291691744182978582826150504253849024741969963063207858038708531671099318807904937262126391169634401355938732930221957521954795684038231306823273599937692573789857972852590201253491387259461577789615402031258526983150289623305606631374249387490384779050058860646890854954785466195238095388733844112028568710743121062375589544754940868379054746610723488163681162206777846845595924323858737811015953766001593834518658748636818571141895254673203337736139535245001949755610345635581407809421713164415390025694938078910186900372762423500714730101284447098068427944906213095920062107031955941875590646689954471389297853474276646105878411712677358464095060778319243942471213382947426932230691336435825769818921354288300840543498415366737508125344762342312061937182350378942236399549746588648082466033814452307846493065469306699692464082472346015372939137148020584625671829016740582457670495694438475707230852737076418290059330589475068508713426600879749495545385263118002152970957758977240421799574135734006812372953611278650114004340946670666754786442269637008587752163631098062565230275835450255808911191134365445885645302687167698622401794950594282482496471494610939180139989316092704433341383678137510854741331766121640637684856731688304556752539737346975908777412714267706640913094135502138826716378854522854211678856629240682571365426606734871894644062537668803729466047624727051154723274810411370692431892170818556862206138320653980591367187436935501835103705842438249212913005418183190163075100114485724246433574333993570406762112351016736134161261112650896806111455266462580415659277865291471497548535879328059096655011347769081775621183284251498184493173406411787366696477321752857966121169106041822608174539221707081801595389365735916585307079549)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [19797800899224100816563144389226423]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 440 s47 28160 (Replay.Compact.unpack 440 28160 5588787760145070583370773866517055055234447198673917220426525602286288209480391518625294487744036195936189352924970137032667265178520740927792828272970026672012551229716657527273130967644749833342907270448206192004107749443132142571754020047870601311577367079334461617452136697733193608032725747575901828838597082099944988641024147590963585314746587630358715529317167851951358337862076724216895315323159392256169808334795867540599799263005001105178512090004735310015540105884961195509022771015604663066661844949180687193667844453666859645016238023786629211376049737289954719345779822907482230879853043349797892748492462658295424253394810111585207847993303050348978305370938042751252408265228121154706151210963303181067920945973381175529177990115509313521171630967114419752332547956325186735721103560772182627004267475841621732152441317674831928408432864018052278756695451222291202843256080446857007579858803107757426260850089593338472849801438597621412141857598070317919809731846342325249642046981470190592967600494342312529942454369808630121513647669439685555177030943534554098993668244258860325903712259919861534300277316384144362508375497199011156055118606344410869394615195526411319881693146923173064420849273571808821008190728713251368589086797308219859346631758444046767179021486864347742150423162900777922367736326388302383059762497555306971760731928160960873404972433011201728031767597171585632183642840823934824080216877594322316023190110891921893234525627622967675638655051980773280584348829249585627652319335090903307704999871129112914115906941740470183294690417019366163077412619966887823620000279127467126174950313246873567532718707656950743406148151341462687354139818908412945523005122115339628128390129118261666885074325384226885669640129271159167926321899781678645646996645742511058314009281992870976126917036210892759904928030174933342707634310455586928528143277326693711257582086350153324785095813203478719968116697751337149634456788968931767291313197536009481927013572591224318949509680875234941332901625260659572443000210041548721936979991700313771945231386897178061886701024386484752173696348740759237731067134215801771007819590476667606539616220459089305410650558227106459007826017483488081174152775035993056925459807600159517594171804594962358660340154710673430012144727088581262468010850529377367228371447120491114523447516733830733419828839833874647801865511092973803698440511937428353881690477595593437)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553882243492521073399142255402550814752217589166686561756584431583232 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28599
  rw [show get s48 28599 = 28269553882243492521073399142255402550814752217589166686561756584431583232 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have bit1 : assign z 109 = true := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 85 = true := by
    have eq : assign z 85 = true ↔ Seen z 20 1 := cell (x:=20) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 82 = false := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (28269553882243492521073399142255402550814752217589166686561756584431583232 : Nat).testBit i → i=29 ∨ i=53 ∨ i=164 ∨ i=171 ∨ i=189 ∨ i=211 ∨ i=219 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553882243492521073399142255402550814752217589166686561756584431583232 : Nat) < 2^k := lt_of_lt_of_le (show (28269553882243492521073399142255402550814752217589166686561756584431583232 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553882243492521073399142255402550814752217589166686561756584431583232 : Nat).testBit i.val → i.val=29 ∨ i.val=53 ∨ i.val=164 ∨ i.val=171 ∨ i.val=189 ∨ i.val=211 ∨ i.val=219 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
