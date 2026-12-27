import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53960544266,53961068555,178125447532557,107760998453262,178129742630927,178134037598224,389266044063761,354081671909394,389266043998227,459634788175892,389270339096597,459639083274262,459643378241559,50583172648984,59379265671193,182524567982106,59379802542107,54981756096540,72574479077405,195719781388318,72574479011871,195719781322784,195721928937505,354083819720738,406860377853987,477229122031652,406860377788453,406862525403174,477237712031783,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,499222576205869,376077810765870,393669996810287,499224186818608,90170423676977,107763146657842,230908448968755,107763146592308,230908448903221,230910596517942,230912744001591,389272487301176,406864673345593,406864673280058,406866820894779,512422084644925,160547758837822,178140481818687,230917039951936,178140481753153,230921334984770,442057099481155,459649822462020,477242008506437,512426380595270,459649822396487,477242008440904,477244156055625,512428528144458,512430675628107,24430153804,24430219341,28725579854,55572861007,63089053776,63089119313,204530908565587,239715280654420,239718501879893,486040249208918,459650894303319,521227842523224,486039173369945,521223545458778,178142092431451,208928955142236,244113327231069,208928418009182,244117085327455,459651433074784,490438295785569,525622667874402,490437758652515,525622130741348,525626425970789,490437756817510,208932176760935,204533591281768,208931639627881,208931637792874,200133397287019,244120844341356,239722258862189,244120305373294,525630184984687,525629646016624,552017925083249,31947657330,33021399155,31409672308,31408623733,33021464694,31947067511,31946543224,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65772556420,67385397381,67384742022,67383169159,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312834621583,257308539654288,547622564302993,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113761120409,266113760596122,266113759547547,279307900653724,279307900129437,279307899080862,261711419117727,261711418069152,261707123101857,560817241297058,560817239724195,543220759761060,543220758712485,279309511921830,274910928015527,274910927491240,274910926442665,279308974526634,279308974002347,279308972953772,270508584964269,270504289996974,560818852565167,556420267086000,560818315169969,560818313597106,552017925607603,398071263989945,3723878398533908750322635641019,249915391432600316959178955381265928385,402469310501063,26418367881831578767561,4089534573802983630,411265403523284,3723878398533872721526152499414,2287973139692965937119448600797,114733320435039852059043641884423257161977528553707,20284291498606783263838792694010100,24989840239634093041704590017990906,31583672463447323906299,25475914766627096899847910121705724,113022570749,35568925878272918294785,34388334222364423721221,75975725319,225978171193104351222588035008044044562,3070233960267881539989504987413,103893209366,124232813446966944188149453422171183266167672803617,567357127332133,43491332393,38960820608334628917547,3603249178610241837,39551188449896945848623,3098819629918097713,3675280382221521203,3675315566593610037,3711313577287061815,3711348761659150649,3711348765417247035,333675922930111125498958140,31288920875034642813245,336089347386791491111817534,336094069753274360757031231,336094070185619924984598848,31583672463447323906369,340930363327552033328271682,340930363831955191593767235,32173968282603196322116,32174472685761461817669,32174472690159508328774,353021097515452191936155975,26566410312165589324104,33650104160455031427401,355432160788891122726408522,355439244338615427194229067,355439244482730615270084940,26861594246142497984845,360275538129065881879253327,34535439789602838221136,34535655966783267246417,120960507810131,129756600832340,116561923903829,116561923379542,129757137703255,120959970414936,120959969890649,129756063437146,129756062912859,47815474015675051315549,47815762246051203027295,48110657954049469682017,3855534333513404771,4143764709665116517,48701314078768254816616,4215848693592887658,191337842970987,186939257491820,191337304002925,408630210234900743977505134,226526510551407,235323140444528,427975384820241810414702961,508035851194738,516831944216947,503637265715572,516832481087861,508035312226678,4305826106662457720,35273327472379380404602,3070233959382329738058779529596,113023684989,101212262782,3644649027093734715112788857217,4139826251733796529286616453506,114095001987,128159419940173982030434694,3477198968454582663,106041807240,128152926073697919178445195,104429883788,398962198239209832510427534,102821106070,691532202960220174630412454347890863542683,115169989020,3060328026086924428792954491294,3119741889989765757008772010401,110876397986,25151356629110853607109273890820515,113021522340,3369077396250104229,2476109802223759500195001864614,19311171596153290128352630305919401,102823268779,35569376273417611514285,87048562582899218348249519,3070233959825051595829419381168,4341894499788001713,115170054578,27747505066844585657975383476113843,58441194949686898069940,25151356648453666738968737533628853,20771554662043051476821303970763194,83493556668,273243506459279984385659326,110874169791,84567298496,111947911617,84566577602,30830530399284500837764649860338115,27585315141253940271372244104417733,112487010758,4169524721794883800937960509896,642530209001119204771914347996292357755337,102823137739,3793203040733890052310565654988,696978715322273219143025261026268733772240,84415795587345972134682132478004564435,3733781917667456045622029193684,85080409585238431989793608843868180954,111950074332,30506011840789780536677430304969181,2535573241236033231813224665566,111413072351,102286266848,696982703330828670541330989334585740628450,696982703330828670541331043375582245818852,287752387290192760381084134,101210362343,1010230405321830141081739137516,1377618559227823320107143890090360482370030,3855347386736611823,3070233965875637697401241178608,139590177222473227047883006925876923121614013043186,85080734143412216745472401551610253814,206039913584936920983415799535447380471,3367337155829698741366789116408,24989077542822864908519858592715257,110873252346,114096837115,3080137487223749159026731192829,642526224725002569213985392993450031518207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 201854401112940738253020295285627724059609299510440891055660191718234551106593920428279715321950344531744538829979632835906119719008842770103070894550721450826582969329742291167469424052957186585089378958029856196432545649555514059919648628553093387772425474742177234152718374165222121160817816285151971843860465531399146229247319018132115716464724156521753299921748241952763931595654942185611369122657520275333299863136084532240431779558156763991784553502020004948450355023587338573067503311621321217058697513436651374666945691858083715154900115206114720853915982538799506493538172369801522942897780997277544582126354994879020592343031649510760299473282083949241042386333777563629951902657984600582796356137876680240242277946275612485406145774216378257988688328793192478500095426871570158442726529212720108683537899016013961403577558721200184913500110285406204249144711235912341143751050442770383427532368708440484875212362106961772857506075075203676894421597404400556135082796922284784517165746783828260048664080896824870950660999762296526490847398302882671729853620504454136105161700785739300177214030029251280195757463792163985327637454643206024813735381006867452528099128408539999158410518276576053154822304201974984139486094229515869974203370066161978470975300546169175174387798683827780507740776770428321481832666314726806315749574144493719186778540523539820483009397186245501678430104812117069224624334262066858352211182101362921620577057315565908271708756172541547872261377250316682614015891064772992096064042973740133286620111344070003476442816804478900631467277905380620954847268358864922495266097111465962818921687392315751850101766249313034763731312335853866547750210721680296188969641275004086051848389158064846927716125446082174921585143496577162797557003458066727200546677027623841283773947616149976902839654998576220017233324935266989286229531749283710066876060131762566552182635815242415511928777581192144627210525504612516610279277559850825602893587123493085004938686400521419187137402327142384816222151091185113539946808325168624629958398837722545850701743866732726422933006607000830107091124442856166603899310567205853493681253268791841477164231505815693065553537889762752698985701954749652750392788580473523923049195235113056029046273516849851216475173376249630589674939007758494107978192622231053371804325224306036340978545135938628870198144224664747953292243048097604929380434119404075420257893656639360508645573881740620432826482801082633938162742680286935798346086027990456760391096668556102616233785168245979894833954314102798527166071823183560058680105390259427318269206739558375074581354006070229426274334378070943452474148520667473391963651211260246733536044462962533352505693304796121795894720023423918984723567166503444286951898686118994034652990713600331849976655070138966766294975476811827435422350625505608614545762742712554731277139128327140271754446471604459036126250911588447739225040317116992205390593321512184688268071676336812018562011847361842188809361689256790459146442623594775575141277092764633343938658478524423973580267308099657468361509167350528821644550522035629566631490409401887717161107064683094179873353637735976563028675617070437655684587024194777666676565279214346446022600867549998714815181006653497306147278435925631196328846069111074268866702098225153281835671038511012063398873362270636722005024674968169238750262995311656834546391157716630876239371444572270863339885363457227060518742776381632801459036358691699637006700027656469326503612438285310510407491841646194167948717545056357344956584296648120831677692639484655941523168654520468696133047325714645548005122972264775021496179388461020507805511904204616685736210077869289148659315985698472885712579109842397769875888368267579375031157366460374776309050493783958138505369880526739592584701411688571238624691976894566798913765983179012508842303537155946419168742063273898012961434508149608090403147389408455568766390407910192175356492970309916674786409763705403421029399681670746663356122106008966201474701596209155530216395669082561356006413603889037730275242306174978)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [10750260563047781441628968149718595423750820356,691532202473600847616202951691865775641094,110874038791,113021456905,82955899402,2535592580064145896618587558412,25475914766626949073676149126500878,3387146614605051960202877407759,10102976935376448183220028320195903705259300510370287227423,110875087392,3733769825604958437173826884130,85080896392781895029846871741784101416,696978715322273234860389243648972665885225,696982703249669319146011483929693956575786,3477198972749943340,30830530399284500837703066202313261,4630195248981086766,28883389355890008686047255474606639,2535573237251032055952574419504,3369077396250104369,2476109802223759500195001864754,2535592586410600569467410289204,170160738040834823332775934248253657655,3477185776999666232,308311358446291260796277306,302259497341747723753034299,302259497341747719458067004,4233768524702356029,112486945342,3733781919438451563085982208576,8600692518713758092571375420576324,93181390088923672619565805196524728480099152073313,3387150244924393752633692328546,3109856503267827205040684044902,84567364200,30830530399284500837764638853993065,30830530399284500837729454481379946,696982703330828670541331331641151360602734,17850540996661023403726973591622255,25475914766627096899847914417197680,85080409585238428742427960376222749299,23204007592449161826801109162463860,3070237594866759871129879515765,3545602941995052142389607207542,25475914766626949163754738743677560,60064508428173338612346,38223563444901229499003,3545608987804849924843509060220,4100212171067032228439365915261,272501313364277985388503495721095991937,3070233965875691740596769231491,36601673306234560221829,208709323048358604323386936292168143500,3119751561396466806824578519693,18554916987880809282425836801972385876824101522,3733781919733707576651456385683,696982703330828670541331331641142769619605,18555559510109817453162122857941545811464327842,2436553755751270367225032512164,40642308725192566668666403685792630504167426624937975296598617703007818464,11285511105620337410812451168651544862802744140,3369077396250104653,24990355134419517479156906258764628,226094366044209965587731286,696982703330828670541331277584759812526945,3410841386738356922803108636160895146142011327254282866449335767241574,6204284341845781118012426084305942474630313050004141347701,4035491371831497590,11285511105620337410812451168651553658895766504,168831915732862107413519435670656062443,6130718564090650703699541995679911373144750138182858347519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 24906149653439933746989109863236786711354339132498668789981488281619917006945978984441700411226733632013024062192270620405811441711897096712314915174920662536134109346436974431056008425824046363313876011312741929691245318074551523042752087484441645504877190023455052292881042015265036679548292293614451422898800627449175926158876736209946502781193961617772547944980238575218007203213485160342858423639265473375686288070879294190940694863244209735530515098353798096090519907329576998191517992451968623802748979457719364587551057366600982706425667802349543092893145617642722304820465130985190041209569141297222953610751067529722947072859266826530854101913299284768902357845987100040908182594923416457374312671098399810288897972935348935047585268600884562269506845313779455839205291800017299845215525956117221181959638537809709195924255684450609917385923083040867501941833178089932207151208364895193364689006983905633196109205730254896024710092803164100795220149121120675127368920472280330829884485457601267575103114450234166289978847933433035552543809599983104987670956832681143290170727611462018520374020355043317947402215563356175532643255828014201774246259978057851685418549377982687158758974507816567771108385496317963165011623619557948924953909389644335871356920490390966475084674815263400725388901539534993569841505545642546260640272964631649121611738999009641139955314254241785956419931779427915272316436006489181733405030648796310791178233543234084367380623889044721126431347563790065501586907812267607108444913035755726591777308009064731390357016605266218000136255833205331061477753892927526440898579726622630393772655869364538072941748098121259912978211253308223210443654554300711633929376652120282130440079027488336979836758666716638850325293678155516513511013812762583848673986059155705901883695704821729292144218272286164007595413598435265081372155276969179324725664896862668025657098718184750071751424058678462459371133039097021466757323944928298047580840701675564221432791688975799784468314404457935326368642726821637619312679427558497267556582676301797301137474203669980500497675272588933020947051405000673306485385284263521342048665659139484149435689375313450713606930610771609786540723527599269290324011237332481681208924804130487753458933339219076819148253505614742813595100536847473627940350735531913565998810542866511516687568182117902122605856915457162269084407423790450433581337370725600451891273357593237056610476098042960560993228323952276927028224742236007687719541836613197294785721688505424892223747280655936914901035216659945553917489710287228467416313434658636975504644389512758135899859650038004556572693365401123652981639289210458761017211445287744815667372437181329180995308501167716237854781301819503583278212389132139048585156124976310087974168363513512956462367228499411139639214182067096507727029005093822079974172463690266526160528818981184270816967368527406887872439986313042924839497258327684324398246928276)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [556418653623319,229719520261562581226329115,1383071053683586575675502640647921906947104,57850538824968112936159,11285511122236336781491479166601972624584512815,30506011840789780536587258002904368,454574852247070194982982964,2268179395919997801368342041910,268409573888082166668006712,4035695889584264505,253892933046530587658666920029402666298,5082371246750018094610379423494387005933845391920688167125771537585504,472702687369727457498830178,137757814835016980372136194797914899116792204498300,939964052963605136430976316860694142766222832213169538,30992789678531565876414271964288388,10928552180461337595131663498458760554839709104,733402721995510610442971930943612853214136360857146868,30587141486458975153764297338164730,4161710929593570811,6032593914142992984565629288040286949780795016961662031359]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2510689178001924995039505837099473619797597918365913508679559065883139518541610139365851105830565470568906475172317169949907241772155832245221832361686634460946104588379548601594786384087487484055683000500759461629732195996051367741874729582450186686127679379903329830499210294143158007992668379973312188709038326825829986412029163366889113255394901221360161489799658220045301538668171797382183382187811873273687803230449677798925704934473531745235032632586072114588207102996549377511263662298312691290523100905561509597786765835808713492573259601890835175857002423329460334747169350130520860329263742165561709267578327589494254506584381115223972194446147771073967912245476305886924999882438775704807682728503587699268294967885391429202318682407982485750295627102640938320596426846956323873060252063158829886585903853387444088189149036936435826919897399462284233735559901044828845944943600395059202540562750747077238870789702320615907169117135998984371235647150038797849287257433883450430273166434614438581528843704302587140537489323620946249724173630749215313578614848785182195882730941681808523278601657068539825709556811811616728715146369168579521260875124089654957464235368502060803016150903001271094007316674058459981565825211612586591027494844051563186974503675700226428392592240326778496133086434235764382981608025423561170987643164145069570674672761479066145171717485669852091074507371252325016044495310161530239648360019392849525121450834838237369324284034627574752788837292623498622907084436155500742566734357641498442879701419789496693251795050911830673890617753586388902495514739720114793103636432522935103627655114491102142514796337808741726452513286939816933491610363333284882584682237837271798336863441304508578240483641413444354831437293859377323900925706141697536185052838277838743522306364616910328228762145608517852365267330429645157262223536623833800142136545221981544639935075216810395101611140823707246579377560726564855577400702062101930454261867302684423772543390482988841369063629947621703878011722048728578458912631623331163785596668263242140127517193636687442595928201949220769844303635634183426273317352153334560745339626089176671049693440559273101912756084791192929330849346460291716071651313890785721650583294874062913092421887088934965452451954827731041344577502899239054105232459222344486277704773829654065360436026573297007982475441022489808829768875727540173409637742981916599834608808057568761869975528551843834277730373667917806862324511761460511293988906551272547832922809085004552062798318499271201683931680254624124626579031487063150501904393178111122679855299547708124175078441228577480468985717757078572201629304345604377318073474476233330100712200836615779501900914798773031800991379825719640508128116382748525912575600564580181023763209214)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10973224405721326509803093583754330665767048706,760351352782753878340561071966731363163117743478740546,1334051779841471874405720641901702558422690,7700185565362701071477117840137249236778696047355537823402,957901065368815115233848090866190930875162324389041953,1881894954670117901830983161638,17039816676437517644201890550110716361097058092,305886274782535427839039350,302259497341767516307396471,104432244600,89526699554899407616334609101053134092306939811797,102821304279,85080896363065286210804340662056949725,13471011355672093955103893530781914388577621984,630277664806956896838418621317245004706171416510189520984118564863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2028110171754088877380037481565428206467070080190310373104439547165736673003045128184628009615798727070775327314226999277879702519565721302544381852136001634331409599815606604469170036806173416375841688562428699222408129579777144698390349283684045324963962901167822137714987522153135253646060304111010119728092897266946437617754291897823722820377634344693899809253105167211271365898195682238843729308322169776710982350902467820854936021359845141036498391459759406565662469671877639544380710608479367258281410560011982082320232970665510100220845774001969966867414022343907919796230457898955671515397393713529993058599960591147317329034820122672253434065466593066221986523963032260670929850087726283730895650318972802592374183018372168311992809874404872503765913371376149182865873653429777855253743417137615332453321722766774037171073813046455807965881032916542869646668181547374903319947872209168833548279060087673483730142869073268498345566898562404294131783025159040496891600280011911747640606730232111446916630660947062263055804555050393843266742069813050835004429723403636810938837004413279722060313855352897200259313501963029436443675459308606526406989890848439570082646518385035120142083558676652154313749143407448237150672950112749429863107715615013068593706611845130506905458126768308602659493997737771049153731548302853853627021592177301749269909810909470142667256375003732187715292483028837294858900402100684063811704144849011197990449911211220331695053926829440274125534618425953700806664462690313397863989312216388868120928529439150351812402089510994106708954419539549179711678877239468811477597553854899782496399173561555053619602164238742618792807363423489846417340514307697380078893222706631025165252917036945975343578945218285962441456501905483198031195875901433002011637704260534602836316224148270495499577217562686185473164932111482432647345872945787330732606803298721839680963403460451537135931456845263518041566503690958699152128860283053965601845321075856165409209385511750046797336119068893605779025449425640357154812828930279650648657923962387198419630191180552612129884376665321448231888099770255529280292017308537798885242606208250476853299233748923897626538182112122898578134472371021508123872155527081632569668422680920733855797235416615424694974191220965923176286630493951567329259256848914662725519267185557758360326800828460446893750165812160332379764615353421076352891073483189436974074776124189673941593577214167354261214809799266801367487833337153206239816943579582260509577434880330129183547083179752369802850684001741536146964484280203547825435677987748152983512792023402070817235706065936760771727550288041070846668888402712937075389409773101074581305858402743640176173002581532697136881664017414988857248988154125369888)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [36601799413621734381570,115708041219,3179184781248341435964895008773,4161728521779615750,3070233959825105641224507431066,25151356629110853625134670737807558,1334051781220675727454034230730115645872382,2436495720376259463445486311680,297423793991242609477622017,297423793991225009503934722,305886274800611403831515397,138851264668665102506274301741378955181878775552267,2436545287220325404174139758860,848832104044813,855429173811470,2505888062421994992503913158934,1881896164924643589893055715610,866424290089396,297422907862856752688896439,10928552191756611315231138049767147996351732181,10304672454430535894237585413511639,2436545287220325404173333502424,112109183223147263587944814213863579642356118817164067731822396480292041389059214714268395518280767999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 375515511535148727167689463774703955970192981484725075564214645386090266546461004460659827857563566644714690384675857035657077177926767008111303986079665719151444290793909914928177660963047976128806483491306853115894228990466650935699044556921649764510602476040713988462903329714303049972904572835444364358601389983022854310843877622842842347947706832975709923282309607513294855721645610014994618010076364746891739589369558147910574418228421048845217935958496924694134445814954637061543806516408088915593523576437564392543619974674077377553776849282923491447473007520926462608177687401211783479034819302458607939580441038463568652319931603767582947975790767420412170575057933242681366181942660308046496487597110402289641423717836091143445066404627709270566191769902650611411120890591163239328079180979323192958784101964436591906326349112189770665973944426571324135758369843762910871591588501188882854435225923978790333676903133459974130837800823992632322908467179802830558269426935229856157957372530306127967324532686287382223176649383031009491595680416087891801358772417989564840831399078858058037290307686134833108724051628976912694829026717097853072984148689083552593870470103458610155805540239015517080170506542338226892976577937972505284907632122009910366388651608717361365900417484300435887454007017737967881566654422315562747722680097810752136189819678193904002080426086714503861076461171906967559875954301813439058657011618365841886155512116634276423728329582534792988265007733856812382861475835619031939847244461057583025530365265085188774439067966030878464465000264424858119937226686155708407135828130078030978698480983394719369904456711094974519831548392189679195379445137967216085587191335320522882244549568879229520446400927986958312274355462675255022084652733581311570651537597004835489539991563419502494749796768636401039446988629258460991235983610356211989563552706737077181835238244619159656805718321861834319536079265807889680563898081945265419192218546239505269990710128383722858439023014720487741894761442592011040197437777925478349421440749287436338425708245567926050582144709654991542703314993316405116600895385142943970464530098430766278585986577100573700533128746730863647785592439245922253607357881707922360817222864151730981869513257145377272837515491554463276452967010109314106712858559296307738367062368212323736519218218886460657483375536756662281612011663717233749927222643198983344127506647057142560045680830297967436976409689254664152205624124734453269539608840025285135852040019384129145776956593265853930589600075125216905335050933755704305805814431383547412020098560351664495502130132668293860786331245420352216099116786379947706537372782438345282487379991387881813592827842786515754407681961756964534841647449507210013680634765577131963242666993143955877806688)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2232337407897719323949993558984027379046994,4090296559280619463344416561810,111949290237,3733767409819642805337719970559,3179184781248305400570537843457,89893279248042288433789536514402729864919952825113,3109852876785516261938224765723,2436545287220379449570032687914,297423793991231611942411089,736405743599962436818813851512856653580662288877525919,89893279248042286080841848350101100799242165197739,4558137662456601516,736405744179825381415855891165267369657341557167528937,379083776427619467281581288311905703150917864068914662429472949103885658004479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5945025017061000329318615917801676537596336633241062621542136421236647761782590022733256305320071523467483920380934431373188292261753916663451742001378218459298511718621138755566801349173656316977671988399768301701754905117454697895186707635125233718329985588423849042544982514557490600515871549522748823779396183529286644284783550123450552531304609494426396113910717396411933297037901255604660723217721143769560520191020588371106018711170186700752303501697339441793207810328955844163290356342277841457100765250477878148301141204846420120380782884624166372316293266181505087086669970638334535748398022420336519888709215082865693030105562001906241058753756223367522220799422793728188029911285463597494387000430629124103847169663578560947961582694691329196371996964679648348822576517107829648928054961390784092193704678264966787333212011556402069137749832913744576563063284863118735919362442833501282249365947387241311852230725221977333134327458655236782925961085855256607996592142128883586747338571238471700935273525663975030267285561834483092634986848126749724530841845165812073917630784739859731181880241793732778594073338641724587171533878089110362857265700952723182324682312140110723304009650885144902017455347868633284221147969213054897126937552058274698370104559158339708149530756529681710202070985441029624827095157373011134241050216636665131002897967324796225777682441026124082450948788418731382672058502053836560186124601545653666749927879381287126619385032364768004788667017146518037550235448302670765794060097313767936898485124249690717488542251448655561191694795758381737790007937293116143284706350148117673842616665187010381335786185727348038641361691761572831007299407851060734683002584012358755824244600407529761887844863496593526530582770095338994371138743443001639882815015967949788186142542979313910421769009479427417724246819878932996229972808737983706108573327896290070347457804784155741315026282767229969813263077789418787125752765569964905539608503824957790151191763211175702751737399872679658314596317887380595114545990277590333032648847921202207315488414496389734443155496200298915546105148140682310407813158547474581933663463142356165145953175577683735445296302327576899281658767019064793502276278641529518682562939812710524247758331837668968700568737197907262432064344708729524047324887178895874695897047393437646999888223072649905938432057396012337721073183697761077195005520668174014185588233585339190908904054082583654964492123370562913911170060107495298339807594818085293574821850017100765954958012917680521863883329316187737794468028739864828835998078953621122909239635063644759557180825546242995195167708913294158424595395233602666352816809738485755757794989674147189246716268897948480077364100081310214712413902814286950151365854797)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [25962752079892577412450068075027476,376077810211897,2505888062422049035699441605702,2505862676308218966950254976154,107114896539,313124479180596406437616797,4053725705950600350,33208048929988852325543,309517775130387494726540456,305886127208499248432323758,3441152579250166976,166173459246060642724182800826098064626,166173459226252392726390560514222234872,162848117824742366600500614189907614979,28272963874550882753861981930589710244697954601945277298885623836606635281,308313424643772492255567124,2525695102902987069333284625690,9244396270969232392614372335576703750775151748446495874357,2436525944407193544710496951606,19960178992908758046963369266322744,204720989290947784714405152535094402398,101210692979,3179184781248341435960600042869,556418653625718,204721639575898661167522035946795474296,33207904792810544176506,28272990846016283335115673438627373497606281754104264902999588753951333778,4558181611248655763,19960248367123705682864207402868120,2436488465492509421098804026778,757358197652540299615330510166286261758935366410608031,230707494363154298742890707656472435095206448813355627208936836580044011118068,8511604208807792690737155071758348617555907834654365337118840157621561920428641678882503396335103]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 650544900889103115167381718403041276014845896298282316998348951095316654234753459433963813904648093585177787923076013745063761913509648584474838907424709748956654948165783029239611053896901965437257762490765796684584083657838824696599014415616592075889241362400661096210651507886916402364450245465684216510694449471902453954799669326951958680519530047315946421497952972643549276028224501567193348600471271860964752414170356311986307224422224832569722631521231702969553469021302823926362648430770124722158193853909011965378462199539060077801465544599620414336894484125797960797115898298941820682263365836968837677355317073871772774264611429763311502937238246481379478828368945686925104477113338808961116685893411743021656788346046493172620122076105923157894012341959800395119486994831299546541576772689973586042354034912258593112003134860626989752508921774989850650843771108652610359090509273033885705285828811924528079668588944651184007027462392830354879775252678916059549388143370214524988827909590040861316558502281492530812055455556900534454526881072547272684407694295154570599394367512246814252526654366131475214356642616964408557097516099012071257678769189719850557008571205476291749637500336515556631217979980465554497410880803594272119433651302878635111073692046948616492971461637728877516632092119153410575282168726980495307267538944870579794220556266595688388670693834856689228142776359762842476408389979437732573660482405661294755220592870447225783224087030810661018604937955608361421686164437288234295677077896633042819965997589655537332692437812319817418366299244848408489632520844926829547105456846816712804844420132714122482186704749785500175878758624955794398309538491893968557360190668421508274266130246694246368891847065090500660533697174842134180243612329216356363159933893308433170862061883778505503280071424885988817765303042028508307980771610215294032588652899736813393096490154318680086882316901426282249455553650970718752961227583353026629281816781316451732944378382315266447905902552424664428425373136927056883007520269433514412416041926523146678988835730828442427903566045354366644234002928068712875104183742878453520567361419195877443195752914899967487957527420513340787616749983493240928656567289439999590644314615072484030753017586300107373279546970184212989317149913228196188562533422901463246142541750770813248392538662789978867778244578049785320005757887151394955612053956273596706294555555782459022048802801702890007139329758090886453682826660054004926962775668048658190813920752102321997707647423872833553797996691455060765583012666860852120619186093394042438027628164377187414243185539154651155994401678948921876222436863709643580667245889651603538604893854690275415168062340081447899052035817890047441332495316552184767817040715974226476275135567138109513719679590088794242149068052782422489881621169038427367162536)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3119751568480881327823503171221,204721639575898661167522035946795474637,25475914766627096899854511486967502,75532341398379903987441628529558633796921059410672290769936138,25476548727336052450512877645111053,208709485287821148207919912448893034255,6253339164928025499469713540382095740027743033735473176360,4594091676042731311,25477232090789476877842319741460279,3070311339341756365707754545020,319173093982479522598756223,80427705902265829152585056978344517506,11285511122237716024958607999453206886061875075,37635375470912281026437,2436545287220325404174138810247,29856974723800044570508589390012297,3316476632470283859047578154507492529338603808907661417286013996670975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1683469647392111704158000709348281026815993807064118702753788399838702831323138911108612859517549917864232828213902638498650119015844446449496862242959368035873843496287104298253884760311085006736417700096868467044536358258692243900601526929012914364676401709433787968768976566664700241563231511370785151690167498513487840086843953812929558623845299662424632078729464635175237233715602084947818017674098626409726209685759428428049115607708630354342688061491566834796563711623533429699542340559648727796956704099548351882934423605328306540769762437655085315938970307375599741540498704369941251993030793971364300225069701855691633339804449158170088508939806289500358917148561380024458128523520289832576739488400516811337942981731049763749110789798277339793166315101279321227547392394564800015494151076617860223846679807522201895965287312180166309098066422357938396514818284438904248923798641904609045486871723318093044653165655086497804414891288562872681817898496585919359864139417719342396472055129933478700270452178455389429274520608260839996399626180720965204835804639315710554304741878464289892150477827734518537846162030021736743997334591663718508321336913788306536070714251059939755692198062410392020898004417567318084964144290249406447616617395342762036226870549121067132685560839721966483058042529443067959904744719675343087446925736602208021896576263965205305801599101486348459190688863842813323075409847497073766562779203015088210878867250834034387457285882566480133565505176564201296494059459571522396399716723254244520995167817074713734926854403880551085493735063557965937779021690216778245271056676872771197166282901807132552146423863044468382830789654061802145291157138598780095064176641130239046590306616915013875811409338014390524007939577012975851477160438079051041915784393128637244041076832853833973635380772785909335989729431174530667542975959183179055460237906318862895670893658822616014585223551355879772454302752657338063681940307602502468980671161524568569898925821348477516273876919894234664069305379577540088590461052208225517170608173815904649287283718015999772929260965400222351684411847622097923775202076281392977385041514435306733447747207134292588103885978765721806903661538186850514830272313142988149734388000705669542546014989071156523039315157802667338119857965071058797929523544215623442828821348213207619791022504140055791536991152345527911873043760384409257733033849137644986100863080700812796913085214054092733911481345410407249473495423711418124320374432968769000697862913382620201570267359792831283657235641242838351761727787413257509610077048435091234022037382377778693805826031210848536719271594419780758491939225424433066865879353727722137848961382415639462627548059693294447104630566467670539570980496245069603591148294349056958037176227592)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11419370049242648361624268570009117486297686047,249914741236772660411150291590392324133,2436545287220379449570032689192,1125519594793703848458850729883499245504003105424678965,30507269711186178832010646824689720,374784861645812063100149961,4594091650541494476,57259990729454504124762,2565098810699868689145499394397,2535573237251068084749592994142,1101574350763281627884464444661924412395944817617805668,297422907862720413247054182,4161728521779618151,1334051781220715341534553493135964035785064,101210300777,11374594284419803207325071620837535629154623856,1128509094876195720935175210283287429369403265938530684,10928612086775294294447389735473144044295987632,49419352896068749711626442588084730754492135481087977370067446,51227354439110484330824057701485403423264934999223237411774967,89522684957933789289568121389412651984757420106233,3134643893879939578,51227280879317213564963097130846384677402205023201776673137151]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 101770949887511695968393675542208547773288210576025666278101404910625820830735822330311560540357964418153634966937568572612623695185566597213169855473163676535612696131976244664181465236809373153468835344991573514133255298400507183570962492480032343891039678009484405804967071517794718093074590273165814836721818604534387870614258876202959445030467468199898160255342949884967701943484560240799318645207102066796996592037310576317193511581900803177684847311761924496896557792028141630084331146357006123567517050171913938627798811179056511728828229380443926734638765587819779611762855976870394969697535050459135524229052278642271210120379844388787615888699179642077680258816893047643708240008719343993081385083578725605922004864855660626624247609880448026270536593863620207400096760849558002350592201858574366966742912920570251270067319891876647428097537289493335279962946048890905559305218845513029862436734660436491687892678092655913880909621062635271717568747795395065328298097508048397634344069278156615835062066224879611776550278584851227355168756342950499972321214373589660877175623809519681821340891604850417879118069379457194012862754563355450554885008251278866132863889059513622301477343205925268316337730532979482139981194880408482337108058714234767726702675372938935938733520922568005001272141817432571641657787579807626389427256780552600473047898655744043927457749087968636087894206412492364376377033636347005941519827385314229074146858301787970390092504123152347467453608690582124784853590000745514517313968144961904069440560753485628618710067466254449398546739006489162575562756814446412837823716571773918361976108282572205944457152676729361484324299618092246601801871676598135709353731110597959058138751328143111280564594802251103724392157549742802173366990246611037317568318961218514183814327789840981967017054102601624179147088756190091464204474062475188158893926608422815947978865653879089596422080607743915452982717721321627826342938383549638227312294909632968625831003984530323839565402655072486630792573309772475918084762344899220934235146411723863111896196817962610439730866044222663027933509183900660870740732588319280841264745239553940385920250115708383795983580802679564573776234482231416736226486959672844101820531422864442965021083854906384279839808079911048686928768765085515893264331664462130680589702360293866007894814124796114095624392425551707611786197136693144437552720382987991744099281304835030403278542071697538659626390516293295843514523089153702291950714102344866561456505693137341235811163875700939116191690947387570938506178102123869800363045627459029677577437030600090345955748908514670129489536875605701795342555980683833861013071185734533278048815103114983258781389604929950622717027375478842367371223313951287447670312545441515680719059281351558310)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [736405743599962438816226163328956525839732623239717599,3733781910583005487027845079776,88860828385,4100197654363700845708936618807,419654286796020268150619620169298713762649544359289245511903093579,538787543917389,736405743599962436822302950881485281254946451077112800,763347066031253141311506500955779826944200491482489829,28162495493079219311849486369049072084200445464598357699028890551288505338,279822371666828307131982382575564628991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 43326888983154981547740461088926927327797589756949113457376357410328605922352028245589402387822588877864540546783576440674672785305628486355932342969380503406148563103485779658577067043930398822878444869868580028447403206644924887479542782672195631007012977299379828711896853981013806893651650852941805611051652484646597851539493330458009805732333572215994972267802122020369599099070935011450426052183526847453860158389297004423747419024963933188440877349044613313778603350820045455270660725644409779698045574733030150767426277172169143729581549093040156189399649011643872933850633784131668474283482616350359381567236780372847348848413924617087269315803691435036470117824109079765699797274260885301396002663025619319457801123656663719980551164606863849896036295790829927401456420851271190068059511612893953985510670966004621011368966482470341041912464029368157426516698485760319872957669468942458418629813604624281314983602377287875524322672514002972469280139794118763848465973807766199158544262513002927229463354662973855604526284962192221896227902148572735905399970968848717364351982000566069803971907208447112375496316461402123156797039921729811276528050098838368152486745416357892338976945660505155599598329375526178429609067765248405576819120750549250391255279218022379166552301567705775024921490581059634193121230401846789690781749711702409632726195738313172035958969283145803143942319566698486252765488222276911559969256240315185569495442382574286203703208126865701701270600514242614008509597436109355837559330091071547466165413861719285360963761434961494265487042769892589200144132244533441041261272647581824131942810788963132893709291360046650626296887244016696667223291648798043882540263878484723184812004542818206223020236557280499333019235558914136785401235936296091492335517009880047001351042565443955188919691474105157921834864984726394669254806235267921970960550513184552380679164746529032118743977823483458427141894911923517488573378412809827362226599702671332088740950026506630774354353760886464045904046999290457037072189921450174675854506149180571201672705323998959286621304849790339985794651647426358019544710819464871768085267664457788566158325732991301241974382393844153591304848351904962127409810310041065007488286342662731451506065072852420687527013510124142454903459100958053089261098533992242176646716230955288336107232819349177742683458080873000968659977215521008767107311149170973426703032603254060311168186971677921155839837472344711332006639560868590436896544719658079253086300178432534671733901380477373877937177384165432842086190653652555016094395293259370463995072421805326387492724224797131645591403990329586820169961540714197148344507401756110300191189656240480074241390655381045701427503774956691457035066871237697180796414)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4594166460014339280,1361274368951777881971129073968717129917651,166171187616183823482803831041543447764,86178112864,27747505077725803496247984981845345,162848117824794353214649142448271828322,205376111140952781382079254139010950506,85080409565421719069190764119618364781,275159607235239617200023450577058014577,757358197652431403939624632768786490963527352404321738,73925427895007137008125495976497495459325617780966231798883795,9244770460700694025021488648578733420547338839554635769328,340167535098490874939812413470001980977480743966756003770202224254193029785087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 58370661701445397569509592842833043133093850205977333584859088295584119426904201705409619533025508971077393118807122470542971172812589982658617307160022866090162517817862862830480928559780935755839869536998971924967236618501911470159538809314609301498723825483593802266792582994291271474173689944623493831356599928594258139055821556684212727697290569338650890946015536466999124339164069225962842911877858268472959603500771413290332837594484320586724185637537647465902848547489547432043971876048275396192296891777397618854472145741621395459450667647438460809502692295638015177190667172105240626664155725275725538310087276720468006963509856296974458903138675861910629739885238345164648960745215952519626878123784668131745233195107041773143100150436697531256883694800146562360392052793475720179286341656469171849411203619335946543329595628095039118060378023095727643406013683745095299388206246872063850127155134329944270388966265658767444666052031257103448316629731982482047788876166480266452029453962193232323210212330592399294241940100916483453866546370463514630546454665941601067927675278751792396225377412169051419913559231731621748415150043320799861714560370679263720611600930743980114862304511230820623826129323004387399838921046380350588061168543226990529312310197147283564548196022982814526908246086758824893200241696678129002794962175753852140775496782475709238221326801081643566269395634136722571198997952573963526282165424648792691274346771651050985073291685132661694104753263247925768013442308875899034779466910416591512538915310126359109332624671014584553749658639287486107841213765519206180397773630886154643536584241037606804371392127745469022929214920118353429724539543524193148876888194795421258107328544871767286441047355478146986776809150284771994243365102327324169806767831211629826603364032815664954522450576707592476076595055449841828979774610739063559551932469360580056998394415290391866703092398201989318982276435253075857411866183326219275964856287682449112015903691783158157026477252664867433401606989208089655434078016650478812686193244492480280292956816673493235532562137490144489744392614654371087557944867069172044670098100467648476638146096287234106240369038192880115329600971775063134726581695255622368669463271770981899258290405391969102220727382392873537736220317245266700554558513338460654409128102346343528975291880213150673454441705629564555086625180804727673566086519748307194309893138211756798803461826392357880320583139446602476229258431798784383415925788130871881830344351854592705684075056266367618271751125218265083500235056347936642258027741257898441954481923453240520093924757698341040748029012948772237871860225286052935413947079054732622824521244532805157092116480066585421140615930359721420815884780444381)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [25962752021863400147132925538182672,102284240478,4110115682525797128192438838911,30507170557502697688995005688719051,508035311675084,163514354623470143546391621480298915536,10973300689458287310880628110200978902093309835,102284437388,4594091650541365134,25151356629111296455078831629248399,25152713539559085437913798896756631,556418653628312,4540037459091040154,310731570476069007532664732,1128509461455888861819473096352782113422743622601058235,170161873994442465294372205366151096254,249915391432600316959214990779649632197,3110013682957681929533867337678,37634799062920428169170,618761141823507972016091981341896668277940001073009745528593229817,9220226543684184343189204528306665855338623541242611804159]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 250879778933209373460866477153966568988548976028154240564588469998681883787632976773123250857978201255712641431669449771058474288282700464004512768945734516117091976495493275113875731354733679250984517015206207298053000228478710484004077887350573644319233414570629258578235054304326572796468455964048673759151333275711133764569221048316773267755486658816233184354176613635391021743424554448652586974828441579461614683726650348214228717054289893704443715466137298498997189406695712417779757776726184539289867302342914370700759640406669904792282456793886834742207106886007069960927441380357144334456532073268461564380383984973535781385856422158192886405808280628469432652790426738645691468811732606544728587299869772775362438209761084511012218403482679240848068701911901265692414997089573387765315208344667881172317538187232078908013911707073832782270034079021932917257398937557880498227063464599539378697170712191909226357719742460569001893624806418396862089442658097366788094148655007078878225228203727354639122904225333591220287170780579541051940948950238804493735395817318275507568494275248847439156604526936871770294128133046794904387480573243906844095485917448874836372974344992380454266870688783070704807140637722055248733173745995355345235255459745934806907194954658410761247211816453611502215507416812159590020611713706986848448976031367951753841405716180663021291034375737731280632302302168550089044014862907684038709624782816316365270559726330689617947126307800330283958694133864337722989109062892726132457878012274359192171424425630952206939243300875895838316411330471002697670396299843031850645001930904655141202117803799544490941056802775090946780444535771368982004356240985151456974262231676463412566986783105617122214391445321791463137361663223870437173120500385199728436718064365166447645729738395204788224523233347905570357551065940782365290360802590423858020174881079730903842417665260921985634756544103423507428462228057032146399612171062003818564226799687086368077385010656175119953631975235794752626329063771042334382864658231434375886275765243142056870437741667009621240308740472192766962448966148663272803101522548976629492699492967922559182404126811120670593102588138131342680189993339555567176726240254237330255125094278673935332314710383158789958865807109433530219666475051934175098603029256659356161091746026524373841322575575880037318080553034002273737817416503650647506295519100713646769899100590983060286734412537306611244281599683179749361708182869975248331002484127634916362909218724297799953507251232684773718942268080716038298313553926442990337550685914695154424769903279698396147096692926842747196261688589057741330366117912658375954574102236189948136842185760862280415726483629046101712545690427901006223799720459986867205129387946232160810314887545495429448040)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [116243081310,204721639575898661167522035946795477089,25476934987603656580894705579698360,108189165791,25477232093217512236695176133126373,114097170756,19878920632903120814808673281288523,149812393067934484545755346517851862398563823561058,3783299521305122776650426034532,19959772941322316947979109538441576,3783299521305122741461758978410,3050387024349290319090063157611,18287661981695822283105577121369513093571717492,25476618072538994457226647624919418,3477198938120857979,297430878405752606573144444,2436525944407211570102243240318,30993433484731068329155527873440133,3477198975971043718,1881891328335380997083059923337,1881891329073827317545064671630,2505820363165869924273438304658,114096777619,84413118002228051727808036518541371801,114094942618,2476109800747713465601858873759,39109007160439287982496,8600633083084024581014113005087137,297422907862856753225902505,3179184782133857213492353771946,393664356100523,28042365962455753664941,4288366958481865786329352317359,642530212165224627797439172829179458300338,376077273344435,24990434518534052823641815986383285,265991427100934532141820347,102284044732,115170388413,11151559630452964428920575369611756411151788481,8600761843356843481542505494292931,313125069476415562310035908,108808341820198209905568197,308310620360366529175759305,3070196483567473486485089397194,170161874024153026237221331964535843276,459410703171527897864088014,459410703171552091414866384,459410703171527889273858514,3050406367162404153156858980820,86177917398,4594197249559833047,107114834392,71786506460144258936858119873542564314,3134635095102958043,113023101404,135204155827133928973630319557056680825087407499742,102285617634,2535573237251068091348810639844,56497220452723183958112934563301730789,3109854085711353904159242660326,23205196053572945155724280219904487,3387117599499919468162947459560,4594091680337701353,664302963572076130396118206641637491354090,2436495720376259463444412574187,111947721196,297431321235707770099149293,230706721300140549445920055832970535686253809991810898576119308062054891301375]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 559388228634036856481445742312433072334050487621831271747711505891356799688238334300690257332559908292731178532431332938997143302793842958682329764057287496160110116227392708632327788281805583793479795750768667174541152827674279864480673357606537964010677202932615167166668833808751389241042357850396450446679447693649722858061057410741054102698836948446999701242453615509500187621060736840501866211534116550511379193947729910240897143639828042605482741036835933191111577417386445141866259042281219925596885249036377089415562291019036493314763911811512740079563748631104717549875631180201437906725019934836879303036426572536038037837377181043420770171539115004608735625450297786367932646373619977643525180046221013985146747445031565451665354295910676620445732732620047952430880407355349699385617795142001660617869686955928957617378643892855378035653422727611502828574425551761227146735111564862902783088950169222802574537274905449349225193528079517567534573570304236467722509280084567042918783643105929686360097107724601583933706424049903586906705018567713740159727515623261912724606630200865054939598296804292778936709140125639890269568400628990123217175315164058444233824863195748017072644417548797161637440644920171980690313147382819934073073730332227247317805774800604968538257903103939017481169194253436452809598904106096502979425531609074710441726727357763115537798382962838511711106844800853351646802929393472215289770385845499428362066058502855855567803777833784507559155013549231396254399918549217851118787530837500851386079550763870854340565634282065353080086596454319138555457097960463860886478995104971712454820805456679939893455331504356284539201723711051146748579113355203573937408201737796787561054974926907306505712895780540639531740990151781468700253372851850085223206927882360007221035822453454289699407044522413563537203132313176692330938127118305095543191035414435902141322343389823148290344383143626940804739148307375737090152420197859618561324484563780162308178149043377155257622642080668942394679893423783939506937166458926993864289193725862878012625084492173277899282422636573490600237692406985937420087627760136115347533518610979421420821715341932150649397554434054872779954174920958726541621598651900747646020189061643505821953038312331236454361480705996864589033370387662588511757665485887450272489311446925548850341735021184200160411215865633643138114671854523266365953346289627739269662543170173717089000645660896056027439490713858665688897431748046891882400025747687082924796212725393301674530229056915587347054450443926158434871157069793066622787429442260605834855377279903398178025427024635633556158267146315360369956706199877594010479690365322366067268424826720477404830339253561841106571565952310311437418084560455347985358033826707963588427592154727572884507859010106156022323525355813225776040473709072148727049053590593934655169471039530410799015766240241975100190191361534762567171538614784901640714741906750460201868919209426309717594618933925638847901146037106704305945367842858736901824495638598336640598636)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [403192410755164298783500428090706401410736592475470071164170283557,24989077542822864854470062236412455,28884409429364483121375309746055721,307100218765186205999901227,29518267666326742805037,25476618036262660111165412687456990,2525695109101813856376252476139,11419293827322010605523841900147991065182087917,170161873954822339850827792395515407091,3119751561396466806824579050228,20771713123201273769947311000169208,4053716906638191353,2525695111463248951900774836988,190100293683600364851111315795809741566,1393966071437904609267349888834054372469509,20771713129250330969517005964520200,20771713129250773691374776335936268,1393966071437904593549247964258858303400723,11285511057762693044804986925789393319879715609,733402722753714143197852048857055297997320718472620880,1252323525821113308850080198654436314688337,78432646458880715076033638846721895252,33207742636835680070486,305892768721132872779901795,6008035104798738716551437236799195267707831540776021961716,19135427895245322463858716171928089375706688511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1642008339655849242298744133403625593451713705222806046640779247240965291313153917706052390780579136332850527728324327359947524559899062940512293420191699445480408131971396689357541309866202524074846872879901854513597273358185037955272660253503131213755825217625411463768523113243966007295353531719461192548498911152576933732358461299744521516021726262039318094951034489282252167628789015864407761795631651301063354203664446390462631791965811821994514538335437527103778023537115976751821412705370554385709827772709147693132199109352534091375289252901913910774970561468762416356949643437098032873140779833881657406282853537196512544266407458266360970990188233372743084767269943908928994224903870470756566186262825028913752812431748456694961939020319555410737132494475559403380535464677170968931510138030045443690443052112992593941504307063994689919830089751833918119695250238687963973775420377364818732757985584255890243512198302399221527771602449686349274390872254860397533140869328289001415313768861159129604740476946375862563359721396437551176951119014010987627786616561307962070585038753415253755085287854760534157758130958943985974357384160957619276629943550370527288995433660987466180717401249971125150916586625919458954119850318629993014474577248357250406771658191541045961452903325688172887758127701218743625174234208538543487539721193289509819684259841867895983174353992478255253046913523484451319300639429801210278865145278755065196306366721907924680298154752335556534149729412738698861523510891590985892074814671229792914463675151849118785652937338550796100868697876244091053690823619348701871399378102540006046844526609231837664277623993739840969075295828798122535450452399325787381799294216108846318233970902676041479050361275523469925526685805992342087973004756452949288016500399866778671223281630684763919614592461078374178619469239872931549320597912524949481511020313858314559099087710371638472821227118957927390531446937990607551854942087749925632430182228017205941015798722898651543469010400467098312562606739910803247676913359035305522893146835250066337614126430330312162812285988130344036681494773648424965077432277416149706850682541002294423061105183953985822164927845948879094795045175889152210795034991639306110720143760203505877144641681438738508555410901581629998905866979372561664713702479476462484417007758562102801848200087487340864453342456259253160603303048233827129720670066750510234784854457446955590172648721665255885431179059550195559399944974375696789113587303745576750274051571494984813921933446529843645969485679738171666299517259689568344616157446297473481353682102481832938614952552672227779439300464250905747006147451423582282589396095358061361711037744904711958578226232222926729236302554757608975484888146836632753760979044476962595251562737712243712649100445226173754407098613509925599788535064)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [96379579520,89526699554870160056632700495393176770266342534274,10928639306704812764247641541050641035907640463,27585315141253940307407638193155216,20284846099372637051291845802929297,11151586871651753503233614087441631558274460818,89526699554901401620666791466885265320700034854209,4522025277860916549,1393964742534427373173167217498737822543175,296221657438239394580540744,51428270740486842351680002423391612552267563007062326234590561,299847991904976554378931554,25962752021863695222973909487758692,27585275527174011430884148840639845,3981522957050457446,3440877671008906603,302259202013680962824383853,25962752060549764298605005357624686,696982703006131824495057818981187177655667,2476109802223759500195002756472,113277929338022908812024056171721091163050648087931,696978715322273208258412699375977609833852,46773628239753619989043458146156486531266333027722,25962752060549764298616001279208843,57850286539813209779596,3179184781838709303914417499533,696981374102832854185859927442766586457488,309520579395704286870810030,4558164037853523375,25962752060549764298607202233396657,27747505077726246326192145067978162,15416364615533355892062609932004790,272502124987514570634266953187492834746,30830530399284500837729454212951483,2476113429001218344082526875069,3763571070004524796694849007038,42185199317174211061980800560624610937387169163604707438668506826762235372,3070240012718399102587789061613,2080011867345974157466462842796447872036336,302259202175757743859641842,302259201437125628630380019,85080896432399607639446655659763576309,19879138520030887250426738220117495,69064293539572116587848361849604149212712533667321,16950243347468194115653557255138048141103115772,175466614937134324306280693829701479935]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9968859115622260920089926235368030768404631446260391296186016514770558552581938495548061379277283194295567300154156531717363136882753481913532699846435131962223297734444466197796823494263843433143635446850733262331651897085856865753599831937794840940740159206676335000662225935797939004174601673665286605248641572306136770725283376980639571600364575674002911877471763131764594165536521200335029763415528466079000999436715625377172351913352396715615396000295420121232905025418071705756613000898183796589461816104140136728052858556120838223613298627956164766696258355793548446053134190813384305921303671567288634582880673329700159080349590246983695704193474748263065383375409019082523520058786094600605741778375886074557358641595164272225994101687217094327295698625495931036442226623543737455361422507467870102725819796829952274056342476399476703363492116551676825901643387450869619218247625776309060766077205083517750249901777338905416641683260962115339112764609178591285552757637825959375298770039844442070857627164373469541705293476954596111504435345216984108239367093276024749795742968032310074263538808193171270292228565523582688808639490658799271867097620148310042006749282962010216834786964565148869428829280070387461993810958615669145439617335714866444373514222290283353437350514101236822211486187980153537864328386676086809704527745514265958818388717496604526623506420860979829233882082968934293543444989971861771300344285481558253857338017543247412823142033863647612796205743053524050029996496498743881145255271900834950292797533017698654332938157181386907433058771308414582125501716615155572324648231732734077765066206235369774308771530568931753932077799860685598699070476893126304208336273126045786543675880338682249760633829021196585895257566548652409639335102058474076076476734519887448242673441923862614102767064955648959850466592860309549923053938985831206849446508287018306661706499085374723971771250426134068338606466261935621943378583168572115258145718613727925256490136701697939585953159661663667690418896731597925381625392556310406171191969971405903101604088691152502147626169168230015133950909360905423238251401166841741153650919081571876348091285820354754161364900672650510327399219105780784335426149121988993125206979491848530078930733116485857853107643335180050634932733776013314944932162560256578177771371173998591499108371845976877435248394907756765408489069274281121253362564822339031558293349978626544181920191763794054315961085514854408970317041704792343262915020971965573116958797208041149330830247633827498296988667966448932821139830048090393543508172654489354211213742356855862413652522431068390196944800176009880230661467810771631896746177614033392227703637488314705323923713587509919395517333800145925273808375853905890521240722524158766290321268492433586780801897382378813864064200310661806352222602179200231651017742603016601966166349942035413227407535813657196726034774100238626919353555965)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [152007945772857442984475133914417482723233639607814,2535592586705766489045004103176,4053725705953750537,56965455423790133947914,9087004830548429895833728833826318,3050406367162458202950262500879,3783299521305176830842949807632,25962752021863695313052503131991569,3070273862641348312204681227794,3723985993964926174641589595667,30019224103154753232419264168439317,302259201436973890924391959,3109852876785534289526578064921,113023036955,111948770844,113022512669,3152887019799784990,16815458861065705349108223685051515636670180907,19554471412359263558652876796735024,3763492480381408725488492260913,1137515968105344382965258112406519603320772107127139890,374779844185467209630330419,3763492480381246578309720878645,25151356648454109460826506562874934,1099418915043443793822948601399,9006469462597277129992961671114298,305886716765732463999430206,25962128096456822802563098969943616,115708243521,609856457908538350852340871352281628945988,25475964356764069755843485191024197,2535607094258377719380438396487,35569520432581857259081,4630195248981487178,120899075936034176599928396,120899075990083970003447373,5709682305685904842409565089494804263347334736,4594091676043062865,2535592586705838553247386480215,139584334781162761569431340061723639231147843464798,609138569195104,101554786866472840134733409,162847874237802663940910118688618688103,254557546984997085940683361704951361135,3369077396246769264,249915715436162456119728357614498360951,30992789678531565876379086517939833,302259497341694940752457339,3369068598006263495,10053940078532716663850513610935970951912323281995993624428,296221952586148963926781806,45677100527549179792274289617232545303161377632122,2476109800747281267380511747964,2387020432536822460557791506302,2476109800747281267381585751940,2525669716936785051348640903046,229723062631012060769267593,2525689059749898885415436726155,2387020432536786422964679520142,559785095598262838849893139228559049096801204408135578,296213834469285135254204319,296218705652901045485645728,309522645683393883877093281,309522645683393888172060578,296219591114641977169883043,309522645593306498166894500,309522645683393888173109157,296219591114641980392681382,296221952586148980033007527,296221067124408040832577448,296221952586148980034056105,296219591096616583544123306,296221952568123578891055019,296219591114641980391108524,296213982043242123514195885,296213982043105784072351662,168831834603223692806837739881650925487,2426650235436987325025839525808,296213982043242124051197873,308304569161698425573027764,15010241004914554359460022606049214,1911606726310250776808783687616,1252324191165416587861396011108451980128193,296221952477990005100457922,1355845140690974540594698501302446861037511,4697649649309051878652371985320815989241097275710886578958269428276231066557918516495130465760825297727893462,408134348578729913979745065023001625835191493906521765920160821222,2426592200504031629691634495465,2318230787929883773973579686172361468587233508553616313366437288255751803403364937619758364187811749655235296293436346322084031967231]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 103499815834960664604019279843376012942959883838878008918491734103973215502749237679998669258334911890246412060707443990339100888104804015841543937520400085315951950703245710151822677171965439089072523098904434417430149744107648751843757085746148059709633569349764600499621941083045730791852366735621673533116889020184973578849329106764262730217727185088336290214328838359202240791162152575138381351191951076152556828465618429463310235758655184991916047262336215429322323868545251945514348871753115120518036244549088882679468974018240075357111792967279223698261284482343795833567911601023303520950214069968224821754270278579185892206898091026832580746372207518433695262657419350446524633284766415392916537365572925077473617437217960274520592259299358537847035667338474607691208375071126825744295188419143325981986307215752700176985041436246645805964065129151388979101550169187273913010140136730248993752191900357438880775177894900519011818909887603734167741016206653778792027779178750152719217529027372105583898195001635402216631975858205926201130768628713087356332028620092018583348073039716225384201427363694795007835852768665683973706107942818409767661770460186105190734104482812532420235019704011557112066208397579293045787594440693813891904155203148443651280366484056269467090014540864936310737714016743870815454391098606837033846625033853450879622021244540173179696386050819802552145620954716785298432853254779530416347980319465989884009464746476507612493750854347689572060328582405997004773402209868293954566614589157291622971833754307471592550653066348813980985161804663803795766429111457305966918322858401696029634299687168668501833569946155476407119609562969690079746003293653746780450882019767283292082483853674363262136147830579070075095511261667548393768228370003133559147277698177390711013345699813814321956055626669672680678130945626597953578263894958427539218637046937972484767601131469716661675545207536288726721231282536642994302343958368759334744540106946842715913056171918799024251817218355757313484537519312007055657428549887912362835191483418579952607955153227183879152895177862824986521550950275445722098815364060228088848585361858169010976499708579586247738353144304443839323269798272024407772333549564489423566015776577768347143301592693034735146018764742920490984220492930867291084019832968937009446873417492273022696695240345122918787994830056778815936641694360757912931620922560871423466478361372281525253910101599702765352951644941366157257836080116417172429890975975569145721964578004797656789865295444324350574560325133379966876843666430524615545063531445093845838394981168249870601912127462053737209099217342275203936007185571477595156422820765831236916063669087795037504469724852642969836708901332594946237695772370258989308846672176602908503436891749125352550500898398900008878075014603271376501539201780847015652513116229902514188714342403834191941939257311101660689495807708716405280636463594615437065451871095539176570713671941142340531633215573079126049396415125622694565162408202064797128762712321453864855819196974626254729066549187888180932418513539216)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1911606726310196729210108195009,1763032157536780691038927040709,168831834603223692659173600931691606314,2476113429001218337484919353643,309517775202462680950518083,309517479982376745077551428,3675253993133486405,85080896392779479539679114294409539958,273244834624853291473383805,309520579305700488205840770,25232585351094491475978067152712068,4341982467162583430,930964861716930720564104907504117656496488217524842894,160191365525838453668683377124073615761,11419293828651806142326854143336187789579137430,2386996253282308170458212512152,169496124072522344049376725302693573024,309520579431865049446625698,3723874771756449871246980297124,11419370053896082270756466032342572712672014760,85080409565427763549958279939491344811,296221952568123579696361901,4161768112786190768,766340952314030940571240039205911146868986024761471410,6008080009802902454097607710500930389798753794011667607995,19878920602679975396518132285354429,291384919592645743670374860,296221952586137968808505805,2426642981144199887496009986511,296221952586006026607866320,309518217924302857793483217,2525689059749862854419394507218,3459039408103797203,1430433976542902628365665875925929682675493576679573465882057019570348502337597930,28052000115460392236823888090281718192458397858767627951740305302867227135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 184440616068647909904520684081999597985236958860546499071971327465508946197344266845752686001835774765831253237150528314782049746403528592937541328471487893512666213577553282587805941498846920335257422104724002911959253116965948679170007750879702557803477482919106248100170009570265701559492288201208089317014034679359012632314398450719022902867811665133838514369747543337541300396415796542543487015524261706022707012952308705527536704036382280702890452538353024830141981921236720628759176244940026484024848512030065456425479488873491851943721297217605065189832151592071937217782496408190826438295390817416213345606290668493390500847526307978947973874854479176228339199904383651214152489315148454369518095289587314077761739847967137678257445709353566723241084760177217034605492420182456974663513940892846067828656550083941101377912349055438611832896363605964166120431049677051438698791449843512568484355397517350899658979082992852604241901323906242844405370425462156898509433438767239766117730856338336326849329162046026824429612745565314402649855070362001425661167878617094625864102950621972351150856283674877547619025420589899520646527939374611469928726149120422947174777221114876056881249844178154711263512089774286041622516351990338686832381838049681799377585172078447048283177200082512471654670880364250771361712058420156656141278492150740170452246554029667670222116209566707944438916224128644109112039970785340091334878693446877116273904959729175241795193466648833946985106840538390734037606763792763137269831960410538647719015585779079207029285686745458956990860904858252863227523946848606529344706540301375622434396345708916915095340994345114262474850387636588684046263528029672351927358065661071705699644200042095400750861441026459603328602283003918175252458171005419479440399693555619871424143980219506316349195315144185352822056396152176080780681905170382617130105599007740540348863082899638856604022641848717320944824727123284078351627958567946566607606135326747517942691015908172599801828993171763058538535707982010891394025224601784376810950849448908794597729532932601334408551162284746612111767256943654721002465142961648398582251170185189956515684503717058626262608209529382917378353085063051855928975987063934817076522592799337731604426921675608217309651354013663424039149386846879740806854106260872381072950261140795144852207734615698397808837595409303962940831953432512443234563931219127441415911200316056454321514270533960364011512298272225453573523625608882474397419361533099352811358485325964578172686475578349313125040820419085836860879622316190562833013967874559498813253342814456879004207039463924638866843275592630155527793779938048445862769141440666866666439550296364765548623136456377960355047473668696682588273268364122882451743677131516783410624278489709748710753474132462149912795603881924441235655701762362465815009008207531612)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [139584335042487654689978976846508041310344356770392,3783299521305122776637540643421,139582015476439524382179868482713238517459620770400,168831834444748022603723723628125827727,150546087851787397230952756506437988884651192103630,2525669716936749020352598684367,1911606726310358863199840776912,1125539690530392902591304071261182890292282040994411261,19878920632903120886883861653009157,296214868171616978472743687,296214868171616982767710985,296213982619788661078307595,538787543921421,3981454775251776271,3909566506004525840,296218705562802651772171025,2535567196016494986795332612884,310712679785004512639496985,24795396632935279276828,4269801718156768029,4522139652303303454,4522139643713368863,3441027209422123809,4017487967631127332,309521907723508356820710181,4305718348078330664,4305896475406316330,4305718350764520237,4017487970317316912,4017487970315481907,4629977519638983478,4629977527156224825,309513052259448694551622458,309513052259448690256655163,309513052187373504032682812,309521907723543541192799037,302267614809956843824034623,393664356234048,3441027207812297539,3441027207811511110,3441027209423041351,551988661924681,3440890868369666892,3440890868370191182,3440877673156916049,3441027207812035412,4233759698275742549,3080783218087506775,4233759721898455897,302259497161586142177211226,228505427822304283287532383,228505427822291087000515428,267204780931648221076173671,285334240503047353600979816,39192736617,499224186270570,499217473876844,2972696838304838510,3080783218087441264,3080783214866215795,3044796226132652917,3008725622975837047,367281180324728,3008725635861001083,22433961288886496768893,296219591114604580887540606,309521169727644618872271743,309521907723543549782733696,296219591114630982051509121,268409573888082164520530818,309517775202462693835420547,2900529283439997830,3441027206738293640,3441027204590285707,3440890865148441486,3080589700819727248,3188689286016152467,3188794839132418966,1274164079133235078681942219461672387425180,3441027209422648223,3729294964137341857,3188794843964322724,4305718350762685349,35272498801250775020454,287752387290181791840154535,287752387182086604690240424,287750321146750349220459433,287752387290181798282605482,229721881805248148834562987,287752387290172995747132332,4305931677227496365,4630226043360195502,4305958048055636911,4305958048057471921,4305958048057799603,4305687561752753078,4305958044297540536,4305896475404481466,4305896471648220092,4305958044299375550,288968249842247635700233152,20771554662042018423106774143873985,4305896475406644163,4305896471646385093,4305953672291431366,4305953663701496775,262359336277123709985797067,194659490793035626886116302,22433961288886496768976,309517775202445088764474321,309520136601859309996356562,309520136673969689182352339,309517479982482315373720532,30845982844473566049238,223676071791196132978897881,296221067034274467041981402,296221952586137977398440923,4630107279459365852,4630089687273321437,3405128180814590942,3405110588628546527,2900654627765564385,2900637035579519971,3441165773926577124,2900458905568949223,3333052994590618600,2900529283439932395,2900529274313126894,2900637044170568688,2900654636356613106,3981536154948088819,3981536151189992436,4017696894975226869,4017564950893376502,4630107283754333175,3405128185109558264,3441165778221544441,3188794843964257275,3188920188289823741,3188920201174725631]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16839554059184585903819008349845634943384946114200651262051740595984632267242523369902827792106194504022306876397031730208844526888526812952139189874872265685197824440801459299010199695377679909410832992618041677148910478319376828522181735149777648393089851220733859068566091811565280720789749935779405684455259517358291773162312030946940821240547067358104072026279122054260720999232576035267319337550857359304373108604666071849267661278017758629605649108429168526840395650511408645450662264786999181365021920720402696034178533273895383732311835274153753674454295881709785753281163666332424850891735696594041775052155678926455237936242864859883863679969820226574709933605353591666477345839939155032231650231000183506264170034825277753225520386036952289302589727002417128292210492372199275783752232520829307067298770637262958001211889671636952216474677950116607920986022017259853077598859627569853532774366063007953462829163590311816268574517706262702317564212645398883054783439991966245490364208275122507022289061696597340913671019768552322402668144018366513207049482410090830809524439994967835269585814920134884525873072197837447001862353823688882131951314516420233521500873226888848128788665560669799784991922172026954238042460282495014386708522564962040312092270271595302538188656707017851705711871304300453650235769988603816743793186814377884695029146494929720022819954301995479090514792078427448263386084640665645582931605220091157515675977207948256954025865899141645608040726141506330715853790531059634676578570453195966142347260447562901934253251757255670921834593643922367250359373620295682037909999085822789831720912261505281099919996074960811715180236266825546767388525807993196605363401401656156787004491219335267753494942707544673097584647116923062273328431693798592748853746529189623205711671237054921709909266546977442862267849327467974475172004603132476153040009246644196249669991762388594097844375188496671516137574369784255537460947419845178047123423095114997910663983596954083948440905499432983721498227687609846076229098353692946634772689651346328387042383883022612200277960545287027397405662863681224985202450058111418506252810656857389712629436466467771997448347400406068715076772747560910755272658097009429667935135088265599461933202731850719583444049664201722120884567472073684611252757097847744525661117854303216959121821431427062366851807539488123447397739999689061137981122696449748924934716117608922468747780225697479844162351002083259443426862313319732188667140053955064951027830948354703196494550719467964214071062474460347936936613311017900530579243900585211489032617655246915109479016943819009189522503197038864699633006845283520670306864559830319685691457838983080066493051823404164628346534379777458916001059056687366384035091993508538749657965053313066673265056025013640731846153664642963040971293869958642413384797125954924107981870275649700031819324974973856291602949001130599807410223135422694750657569483332053626630043957841709189364212726011729196860972738947633704686890683627272102209793962351650043778107654507374950574079867803674414871168445835096031555113020365934596989303559550994563095653140633367494666206608367893234429314691879131994188309511369891371592484242890275088949572362572552643567500773956341564345050905923283076097671289899344232657389309640509443181209590340746208029884549776)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3188867424616592385,4269801719767380994,3188920201175380996,3188867424617247750,3441139385647510535,4305962459794519048,4305900887143363593,29517979400753062622219,4269924866682532876,32173914217391661691918,2792359320372524049,2900659049165960210,4017564951967118355,4017551756753843220,32173914217384145499158,230923574609438721526707227,3909566506004591645,3765451322224030751,3729422548558623776,3693393751002723361,4197796886451729443,3693384928871461925,3693393751003247654,269622632606906276981486633,296219591006518189830648874,19311171596151813776082063695721517,34535385497884392076336,3711282790689387569,2594383459724997683,285334240503034159461446708,285334240503047360043430965,309521907561374371651925046,2535586532924921348221964858426,309520136673969680592417851,309520136673916904034284604,309519841453954130643530813,287759176700890805498819646,296221657438166818221077567,286549955228785299640726594,268405146561409287078229059,296214868063504199136785477,296219591114630969166607430,227304030166014491901703239,285332469507516692287599688,228505427822304283288056909,3404862071350637648,3404862067592541267,3404994014356583510,3404994012745970777,3404994008987874396,228505427714204695943623777,3404862071351161956,3404848873453007975,3404994014357566570,3404994012746495085,223676071791196135663252592,27303361114261061022836,4630116081994839157,262366420385347144805692536,538793986897018,538793986372732,4630239241257759869,4630239228372857982,249914741236776287631330993246945686655,4414013669700940928,262366420385347147490112643,3909335605878338694,3909460952888325256,4017688096197522569,310712384565024142766683278,4269685155697144976,4629973125887440019,4629977527156749462,4629946733313406105,4629977523934999708,4629977523933951135,393669996262560,538787543921826,162849659367177780698131668045913568422,265991427100947728428840103,3440890867295925417,3440890867296449708,3441027209422910637,3440868874915886256,3440890868370453682,3440877673156392117,4630120480041350326,3441156979443840183,3441027206737769657,551988664087739,551988125054141,4522135245129921726,4630252431639262399,552017921389760,552017923617985,2900654627765499075,3981454775249941701,3981632903649834183,3693261768534930633,3981393199377560779,3981454772028716238,4233759698275677392,4233759695054451922,3008628865952593109,3333000191993918679,3333035376366007512,3044800599483167962,499217473942747,3621331733416981724,499205662717150,3729418124473873632,4197601170697630947,4197796886451795172,4414048862662964453,4269898481625085158,4630221644776748263,3981632903652062441,4017696907860129002,3981632896133641452,3981641709677196525,3981632896135476463,3981632903651669233,4017421996933461236,4017666091199182070,4017666099254080760,4017666099252245754,4017666099254408444,4017666091201017086,4017551754606359807,310712679712929322119509252,310712679785004508343481609,4629977527155176716,4629973121592472846,4629973125888488721,3711282790689912082,2756535038958843156,3765464516363564310,3765460118317053208,3765464525222458649,3765460127175947546,4269872090124399899,252695900209068110098511132,252695900209068110097986845,4305962468384453918,4197726517707617568,4197726517707552034,3044800624179492132,281709233787411594732549415,281709233787411592048194858,309512757039468324679857451,309513052259431098070611244,229723652944902799149249837,3711405951026443566,3711405951025919279,2720363305428268338,4017648513778922803,4089706112112342324,4269658764196853047,3404994014357108026,4269929247278511420,516831403259197,516831403193662,4269929250499736896,4269929250501965122,4269929247280346436,2612397857966011718,2612402256549459272,3693270590666716489,4269863279802070347,4269863276580844877,4269801711714317646,4269788517574784335,4269863279804298577,4269863276582679891,3333031001673381204,3441117392730273109,2426584945620948373024456815959,2426514819511100903372652754267,3080783218087507293,296214867126663103170688354,30506952683683298844723240940549476,229717453757770602529043816,1881896164923706841170562725228,32911261507815740487022,25476301080086993326602535302837615,538793986897264,32026574447594496013682,166173378096610345733989323928787137908,206747863239146846371427701,25476598186909184560250471853766007,2426592200061886278865402934650,3008725635861001596,24990355144091514385934092302988669,208704130068006052082776665404684088703,25476598186909184488190675033961856,538793986897282,11419255707056040893447286419326240565765125508,538793986372998,27303793582970590901641,25152079633250167951996918132880779,162849740546309621311711609022926501263,4413800341358884240,2426650225843869741169612371345,1393959423026048163032074684456855734728086,49217823578509440421110531301056390831869584279234351056991713,20771614060192984914554013856314853,296213982043081590252189162,30993413601521029469472809687660012,282921554708838234358560238,4521897732362548719,20771614084372829724762224817354226,170161062569278698723780814959134389751,89526699554870160056632700495097992834090947491322,282921259560937452515374588,1393962747394131666345547475811231301907967]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 65078919277832696671579057730285334836643752465763477069357582725972318331753366508174139340646477456702151768920487632253801550583465959757532810421816411379876765062591151323023869438734277287886648642294988497843357109695818970035082425753636036493331796047771730737039790033142069837548508301267439444653712869544006364898055228703735162220771333390752621002070090696188727546515876534869011387429879676252334206687339051100478631732691606461607357929061000117814679556127613586812722030495259325987530381091797047366928079765216390839343904593547831139326589680439143760971374313499221002318548759945086246543979960065133176847125743806339710742655308387463158918634798151153608154066462765415930345718875343250352899845955973410184446938159505987139150593124434491166153579069435199966835540317041432964300148007823578568851741112332496583249669590550622474651076988119115703216611154343151024741192635844259720686980203296171344183993903149663279834743127918654680379055327826377927877059647735717767968469450965359037617579275323007779124385299756471716393023440071588155122047124703011413009798304363537214233137427205185764387409694749435230890325998864255421017662831162039588150114047370436231780856941394690089240143712481691399293607697038567954132490177203083109566781149347219954855208183911583164594190514487518190484906513977582184158680556844206174808752317218405891073873130510231283734993837737630336397321992740306848868591416807736584986836621340258872887539166772773760514358284469435751373033684739153107550375309494335752744768167369730431289881186731406709495153153368122617314363505216406480596521149464533490572570190862200715738781087626703124576810822650365078995438833050482714476780896805690625512568723271960692027719869983946059518184413632112353722335598062056899268849567174108488221519510836411680320824885620766588718503679914067962495572842278035415438910642553626412864181771896326567070435404189474283146630100507955578379654048521884711502294702770594849569045436869990941274897515869829028257431468359560301426215643790972949829781052918856099592537105084182294884213433395926649895858308138817557273936803669821536591954512518281155382392907925898586105416321470454181454586098591609187043890614986209912253971587113481832786898265034929014442713038790686510001805713639966948747058849244444240976820900726529790306107383040444820044471898938245460460899176172982893679045408874939517117141232001756604854150255875619949351016870115614617891142226078588283782091393400056828003264087474073213643960063189604213933098904859964143514076009728373346699535696748867156511610596261181069070838402057535100084879534957875886475179735082258572341757256571140128962430831985048706270656464599304930696488401216475740903775625955103341831655521201875719472343106689755307362828371383157966285272178110903406614459799718646836323516842190117930230546498747667392942772972802907152557805362406042151918519450079445326745407407465340480533615949602303765910857168665711521065991380684251524672963729357741487592240669651686889699153896564437191833118520202032569455786021596641798639271439757429765119161255536420843170447660402609766982866480504191526612293980209497110761826494831057162430787267407047312748820732704093929799230043999712908524722703163801999375600355709264738913567123748464785054189170639809509298838735328537631179544770280616007863272430907777697688560937677042642506216394883345657036775670379259020737831841413384854364237867107583908439286054839941066854374153925056033193002789259238586018191077775196110193103241122462865190387713036261374)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2426514818182701032931899717123,1393959424648799421503587915585846206674439,11151559630451422817206444821951277052963239436,25476598182064921902456563477427726,18287651050789317766623762421277597601055028751,32173914217384145499665,190097696554569052744184814922351064595,403192410755116396970140238526694194665079366003338382364497819156,166171187616172941526735298587947611672,170161062539571768690461231148835026461,2535530923517522382047029376545,20284836195852322714122854640334372,19878643302902249687733143961548326,2426592200061309686158818489898,2426592200061886333852795483692,29517817290944800503342,2426616373559827324721949193779,20771247579154222137088989876893237,121857428908643594212609301828869510563431529822545351194559777553959356024211515261761120,1881896163742899047671037572708,1862084287411054504755952760424,296221952586006022044464745,2535588959040701918089651304045,162845845937400619688279068355380065903,69061662046190184176186545216447507796380006135408,2535585328722621186348775061107,17607013427296508956954656413595255,139584334732136840938578000977190118616846420358777,10053940078532716663845193534579990236259352323824754308731,17039136068508309352191766424406051315965965956,3763566225299019015635474986629,51628892706924861161851078882481522808816069614964232640444071,34387469458657462335145,2535588959633159713592530450090,176521913789640917988914860,2535603468068998595945170712244,229723061964424339798046389,1881896164923742905151954237113,227300783106628371508704956,1862048015208382713494249027264,1763032157536474446264265848513,2476107378171798227236154652357,273242325795597270055204550,309515561250812290309240520,930964861493596565605001497168629137781083881967728329,158859540529910643021247144022458840778,11419277493765071600002292843221486669621245645,2030448968458081464560428922576,158852969029199059879975741917513627346,296221952477996602170226391,309520136673901510871496408,766339125213677301367821499299696233065379582661080794,6008080002127877659874314394040245325580724735318970578652,29517817290953391617758,139584334634135519265298204689241267157020100736736,139581792447172245314398615415157402949422311945957,162848117884240863132963164430346991337,150546087824524928441186374416051691823435850725098,1862084285049006488624959993582,1125539690128919524875725609377233661498033005483505393,733392491082570496482733996268937286220889463033902840,138853584098627533840675198603443426049803683542778,296219591114630951984674555,30992789678531565786320299386189566,25962752079892577376419072032880383,30506893262560675222619929460881154,138853584098627533840675198603443426056394310858501,158852969029199059879975739717953500957,89527636251550571571518591294185708666524047947651,115168229262,3119722547176363657377157429136,10928628420328906519300677786828315007060195236,1393952112677739308835643495182450819905447,170160169955019124936543673270366156716,296219591006412620339820461,9220421141535573976390180558896995977214300275434209654709,6277835138109434260186973764542502821147313209774219147193,6277835138109434499757058758246176487810539295704695683032,1815830761104680061694171275894416422904513278787869168158011600079546394289584127]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 53754921808846842771912856712544586457054451740370537083493799599231778466655664624557098531316838262650598717045308155571365648056711884344563590930907778343157883725585477621321855610902531443224393656209690216289992309592613789371266859761770379768823374396982374039271519111040351858720423744280522577820329166135367434447382283901487222334489538273751341039697386899230305812523082462211368518453773441226741125615571164034714019828915081109617167964562053260745032312716990036808804751284303888678840813574804099000306955074616231992784782682539345856781149119061125594442410820908909370813665538991011933213484750775113400961367084991626600120805957800983764319580043630217150696382063292909394871325068189509055732724671379460217227383113481336495442255593487867795040096860641465557952259755632337849995420891394079934319420385433436287852669416606980766278760745087249667873908011695510114648157203777473687566000610971657142298475703099530744152603624691985477847355512569529495871834985275831452018534014456917089930669655594161492253810710966428431356232649931178044599693667216438537398379916503846392152989842451972479744594860565276457038831780656035051070667319613893228078405677336287749828718188276929871201744142994495864297809559387592824631689627754530293189069362065309263363063654462788257309582587045356721654894721599251733494196882191553169869161598122205259652148987779885633132642047206415370255137075186933712078456743045775837211933753394919608489668850214349726656428247749655602311635091454571950572938985533619438465256898344125631211388559938767732216293445708102073229948261107195419788762762765684820821686818756884159595471323041757560876906310737504171759601514021806840220546037909305210202521718738607955853344209945848489364117577196279681166862755657371223056926375882010303665560463955162176353463253020489918199798309292527527435781669427454610472431059952808836007319359116757633830160549967722436027086865709777170594742073502473927159756914476168864198837138127874955576844087205066798083309662880557545130415612639393583796797828675205135524393702643762288019636072742523427132565305655495570539116507393659873625869051561636142772189453609248414201926865668781050929667598004426757861894357773685365506640746303937409111818557159640025050797776171391999585285879024870669358369606712054213290954349934433342375924836803166008410077387109224583038892861434624434013335706100688243864757493600833670998428326331684619820191267661452996714588377710059785195884145538604704592677311542513118476922014956704685976707093181939789007985423730899356145350462128217225038892083728078817806329001361329350060974643720877099026304465957339553059274831154871729975790240274265039713554357154378133563029235327985388679135712005911013841430329067800220475401641914180764574505356756856960630501926750692701942223689740295279345920654913974432235624983322584443045938896799137512464673404234877795000092978518556822902220670728282123861037565257651707619013806919440716774864188520149854538977778294790990834)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2149267030023412674834872645760,17606785606431482349205083577628801,19878920632903120958950267890088192,1203320871385814162893594057709058897393927,34978954355660457261321,309521169691611423269861642,2347403937116246814981006702863,1393959423431716159728032593769918753028369,2535597405583452259448451217697,733410395994252722043560228876862743522117085730093489,89526699554899407616047386459314116239984831150521,89526699554870160056632700495393086693873600608714,51428148131853875126512169528745190167494718241814715148188114,10928552191760181504624101651349398098053609939,10928552191760181593792054763386543570792659445,23041728536384761700718761183361526,6008035104796642108900794662376321184949384034529333131768,49217946118288140813379297258470529051782317908525039374744063]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 792740633185679112731435074702858096652309510766087488243860090982603945945609466163888516811912266529541009766495540352922340037182035003697990069378034163196674354114448529131346799410669750828455758994582186839105806494020796226065054532914704406347687999784837272802312653394182538946129011059778629733493729238785530165355109509940430430385239339000463569601261680938403519592386031981385939498475456491868400417783042242342921151098875039058032688567735807176957247990362139166258138919003395099233003998663109157179150366874443282763118013651074028159388329171527702046792274721904255647279429277004558678539294497033814125037873015047544901458187391481542323667052470242549581604282875330891188993303287984077097810706078184214756304044547020019559931446017125103192102691038882771768034994175170572481333869135352702658439141264810451797436908629047955371142882600057420792877681647607625861713431595235429560907377638037428822787795303255539196722202001663340025204617521494603599137322897247023511024383685543558838338555120132705291817351141450164305489372889636700145294402965606517778921669667454215652505927038536627139348890238482133085832265832039972196820788867205737049060692194143241236044678705157095483034742158724162350810085346920545479519256888109340808477000403456908740354500341933872860572042395917730332213967648623887483036489177989336511568133480155152118382299999075924418106351195053774412569231979803227606206081791688594706621579065693311656648291987568734734220862149292007016917296889525371691284007664447878268692955447027809700206878625033726528579640924375207276605370965884063725235255531384516965530462930735242228722263875822959746223890157814115448545555057439715918623745762859731368949108819499176705062197820860982395927681232102420739894867378688307054664261406092091285028910791780217123227900236362708637274784387990444854322163584030047742477176417059590612321751885504602933774683148472146902298354595936635248241716705424950397884546846821241580067266498251368673583120967867048885721113864177869016289818738695817836599409146458823718497074256532913209499590696840811982186353022255409462189784982317296948459787573141549305459108312040072344041833927798372482959802452294194390997996732833061305653833805500206000265582946992194180812718292899086233892071413948690278970303289547627268534528095546828380423660574088816738305009434475961301587791414400274727918823774436087026371497512072910832453507188169210471613292446722629372162478233401833548824053183334041214587039988073702252691504760374301890830300438115509961783733605901012686962190336162305198627391728724382941719214169306166602729896267012489021492720138284496016355866144711675002508686185788776016837314525441230412775104405815056112163004451128914072206838611893354153155041369829896)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4413800337063393852,20771544752477517619692218925726269,213996399507535068546120422,19878920632909614519117784406473626,1334063745084261069387385026925585277565870,27057784659200056784445377329258332293447412100112231342109880724208663501,403192410755149321679338272216166341580469763311774364784080862175,2347403937116210759795710049248,162849659535547306892629591574798056418,162848117824794353214793275244640123877,421298384988283658656138281568414145909160288826328286804982086655]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 525369299300621728140138010845600346578078085091698968887966795017500623979736469852169145780062647427786911446719275124174767383197455642407715549735603812022887260050188164083472249557171889164376587383314042139169479910975859612276047590147541345679152022342253122978035300149309873041345875275075878907739738003816111847854450496122535110867661520798751121997645204056174457946875412555140292289826508092872993874647112957086149017291381036825698739395173013253130452669738106897172366154724561364709147873458266995660058747509596064404050274628360321031974386161260159623486878583546965683929194305396076767785630527946760491348553301500208576082343903986153443750962884640128518380446614654926720494506525416916551039062186992195108123757939279474712463766427810864143674072026397897732811346400814746994812038559364183149513010144685043565353962419634772106100338877423673491300294719247349944161487690268269412514330397548662810824084129104423352007300326580241563192183971754859276793188726262338249975949945675973121084740123476445397195936668988352080941303422410317267979335882994123526730798969260793938479180533861033830359106472014650034781808957237101412771916996938401130687533742806359511055091126866127589266835114483656377106021478584899273400340196653348103785148880239288341404728581074290248988103681701114187825336040252395995496516185438033948161545458217327534686515778642985439683009310967346567453976765503817449459260170653444315743012909291665812430726455433746421577063560490830197956204210480923324706308773405771890174471513155032763108389136636292263661632323832956999126021655499277891913206567424617336585602299243473122561535378239540020072372440403939313282324457772080498817311234424621803281567111027686941101197606886807737568274900835271037922414870075595665503892892916621959635251118298736693296397410315496678986497525348066134679069203966097357815050948206421127312575822245094484997759116887922617783620175497483058634880957772888216672431252996292706450328899439591592556167999176172274028668105089473632455662204834741696505033289929591098771683938137526647499253296472990322753358532870250590305250745093870041142647786781114909817991765194909563542641798899236757749382669535307452483045324950234515433896086656793920300424934329141503795013209044979289193295623070269254039996634020945794480981301000891093606276795679832193041366563463890142985787992392103013343458374464536675936389157975790936837943477368283997822213085588959395528428055217647909372499349150675307254829124872258143958011424598918687464578394041902698044319536133038242233993411513128758295639551700794053705441700492905441804555916666926982438128016862136861133266871403184744264720196816783523510714312984306531334317896935084)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25475320552990240451914939197471909,2535597419750767988592981982507,206049730578229280672846980363557879088,113277796235978939965099261143255844133990039108913,2367208559893173670125339950389,706454458456824921785303732347384430024942096386506134,2535588959632727137108580515251,89526699554870160056632700495393158755867833056692,2426626053821181757683282918874,2426642981144938563597075955163,267190907484909716280065500,309520136601788924071296477,2426650234699856251369439313374,267202861029165454305574367,3723878398533872699535383084513,2535603468070403857581604027874,162837244967557947917180075089658723813,2426642981144830477203334184422,1815831666613908628380806251317910753147733943843012079436188436102157685046001142,144902079221356507044503551815887797752,5824023212505136029344653728112092171389142572428976861736909881720319]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 49802234455202370698892879891908445316219008394238090677462631842085607775514259082454555413503262791987229316929299182221405968702282305454781548061377344067890503357593558063820603292225168932527678646588200549234579214113703931636980331399957677168599655595619256844275488502871098866677372917634482858217843560383362181990083576371881679036961457639388095685048295810394182798751712983946020608135463700571363894179771024672116567301536147734747557033523637967532738615560245375979543364032048003026789558404129960204766940571926499685345402944834086410178798312890574322049666845662271655860727663734344297491445491728485334369831767929314944056332580249820083812686873503120180904136804295820579198893164608599042534048356178869163040651530538929081712252610857876254358076778940615065671501226601291434528499690097833296095053425589361447866583841915049020275237853971481888522719618110959727385757406045095873343826541907551099696004677678651582003950674363702486755920051348448653162857721416238805723352381143328885117330700383854408177858970411148935694510028924775386693490378553872375917001584962047000054934730428478750429422893223510017972438570973699710392793378506344268640514569898763063912045322142036240274615720803700132188243572971715179668543053395901530072654522630871636143467611539486952598299518849417879657478454232289941607030492086951613103160178650793647688041090236032957056978322165274786861733732622446612271734586201444973079964134870774734645451241782708632828908428694896896752361416199691151806096659601123533497932132128136889247661100259793131218171983360949816108489041818808035380045368232016831569540352575255892860382828216813446357783163221078115058249935881391264006303521176286230408942366066438752451671412574548695527655634664713024904911610744763209671146197876176290652910630807459570741996157183754199292623116386254618620812964087040634733532410170671972512338840591979274693011985623276524221439711981577050545864144138550077350902782316671612142596852583497785502250304688919312366696403506950240641842555388457859094709337249955217093747698244451078908010937113024114424404687210819154494992315433746309703787962847307222419878346492482661573374029067123916809753380374164801083911340659133217692567627538249651631639375296929591338370699901681613150876403129780762336214434093872026986772568397038432552913115694209541163858913855628142561255661330852914083288229552565472697378979983797912991102791667727616969206958181010909267334445124724098735107048054567667057274303901990615072289589924501853136684509196119031604723637289164143915774308976853741878312877617212972995195342693461330389852891174063287062185805402218827930682013596051284872902986951122867067192084988416795475773754272754576405003305154701956218615029186401343060769483566592922102366815445217888171331593712425381189629)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6277850113751693741020675396805470036443278919751844937277,112911930079565472112898180127869329837595951808079,296218705562697083891957328,626986454162975978470281844375450245550342102470291766218795335257,6008035104796642098012423616122981924007824170107798208112,162848117824779846104813659146035871346,1137492578816432560517221019945269500319719380283768437,268409573888073338362642051,41966770023465779781155296940533531871539885411167337612678729021301079686,2535569614458574141591336664711,24990117459609284327278731935170185,9220259511146319871212399340643243414464847905330725600906,34830839625847099539086,296217819037996687374892687,108808341820198209905671824,1709659701864208183670405047196437050998421,34536232504494134935191,3179132788434969867679572082328,102820920985,13738652982443028724476921226966256484091510429,1393954771863897634074092755591452001975973,374782205260624452956700326,208709727993247201168622592194142781098,2535530922338083682830466825899,20771614026330811922090381666107053,170161062103702011265764443999799328431,222458880821304818114903729,2535523668783165995058103533234,19878643302903135473665063793966772,309521169727433477203902134,2476109802223597300208262069943,2476167837747515523350016704184,34536232504485276040890,285334240502994577042849468,37044989691937402339005,2535523668782013073550811741887,302259497341677324943638208,296221952477919619175399105,1881891320660634658920253505222,766337297132499328586708431318363595370977890382790367,32616077573839368634080,2535588959632709263450243612385,3109852876785516261938761744098,3486193907448908483625650732772,3050406367014830200567182573285,87787093734,11419342833964778780577848626939819095738859271,46773449806562797548835063150554871227122862669589,9220226579495301303320969247318839510273770689944748736286,403192410755206207710065889862514890515585640780179171546959888295,170161062539568140143231848895463964586,89526699554910041845661851814701927329240327045093,5709682305021291062436871193845254757127471079,733410031243351348551237246826566009578582073390055401,12549966922800914327116410828667069293441633932986037797217288692381331796266474145576423370964978,13738462425646862233313942783684408487379025910,345605891536634770998834279625923895968408169171181264018350203132336342319103]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 19839233546960688505566556373208228611023258969814705816154309154808509175361870056589879744527799458539252228055676043082719366669627639108492238033569531429530431695402141063173079419805857864108366371681267823325932459654874447369822268627866419054926192527794931993421575286307987170356366537418784984070190981839023305503936376489680489412760595267451112684279689719095380267362236554219688835303530045373247308019180182409294575273849196316657649167653081569921974410176699727939468611587852633831178191935971334170773201225655160848149529455950608971318243578385241828625339717612611328533517377256124258654055849246336538921501511553678006915833765326951090204381305225769934940714930387690348035694597260940181415027745358143326347790620216892780565137748505771924719747900536708934279636635869008979196163628630143016175842442057758627077595702956110810013555382683791032759917709300693574604517461961071449126963242431865909647197336266325226188684893828513677922356607606870803518919531262314920607612179975998105766696918887654223034192603397394566863985786487251384547678290242543788054082640613373427045043632190683417689674225078888057281114641808465975053989229737219917035980075570493175797256865642839059544336306746831197687603513687723847451083332241401848781418404729398794007175656387963638297522016643773742825815013733165961604369269412882297374111253689515314141731125151968913991339991186947492498485870075298763496855948136442215016660348350562498026459473412459641491510250298783408345968543038686754363870962916574119763391139385955893376589822675958927519153139339873428330328803375148469231064329719127379527341814665458524850181221534397607280416095973554002841430439873347887491025136716074299023146443212915817547645753327982423786362975644760288833690043757807302592177982837060599241882349677033451184656287220790102220931441983199577651118125574907759112892286450864013577283688082315545397081658936340875324617237661409871154945982822850716326642960186090288383550526965157282072204184412229915565790400810112545919383119751660363169530894981147345653353538528088068061567064269784122300020642964966006387853403487059162213027306381280469031654122778601090880368458499169923788580605571613508120858942074152908093168729421318648320675269297089877258281765542508348263554729413341639462011744715571883752259663753352301556669554378682216899538525449639860478012249992559757378172750733509858311366718446539454731392830408895172048459257283915841174687970635827998068706947524154017700670321266991495173678278319349471570535935544024226211019933342117237194540149187977505495493444545070917755889480878391614501588261982091413109622738184560758795437014885685048047524141131676183722493626638333781246696028418650475544526861799706979998085597558065287018980724329489185796712973085764986986766215769832203142447381475312579836875720785116328083263634549513054633930366146244512124)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4159633293247806316026236190811,85080409565421719069226891874026012793,4090300187237913217646757888165,20771663610435257158502514366955762,1334051781220289463564523554609629834690875,2232379278660716189632448349831473564959038,170161468296723119282757365006951530815,27057973405160223687045749560128601749567077901000066745702844004702863688,27057892512154578617728332601160528348031971690070554215238726324843954511,36157852286441914810785,2198811229289943919139390079409,508512336237757939233561358109162946915366204497059726966427926978,208698693768209177803554084115024888259,733402722753496349854951040149696893442338116762780103,309517479838261557001503176,278652987583280778293743107509871475424432106124421767373433387951810416132565,1043084277312165507096577731107885663549883958846087038419429237138238087617374112360633942498,4495745609116008414932914027300764096229699343178621868384577085376938856887389329810956959374934395216413183]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 250715611992750889354548318969891187092824954915107028949316316841169712867303410333073047774972294217436476030858611954499555020203070790172763143726661829990747160990983575739790686821474708641165689735341956321281987365904030884155808095432670566290546294614768178608285589800122384992571958757010339362891039856790241772613904878201063436533376750216673571646029173948274231268605865840040016018882491577298430031192076474604782170007745605337154983118441801390549451187484618540666792865087624365219409806629469241113979805665226837513134752353259724817052416149155666990305065461252043879600806544964148010042767610011199048029341602857242737189996235504942967339569702921172646137056297745263881164421642114096485614099659871931323206971860210653171745253632412089809888909873713278299024994039257839913588593842766386266410007559452939577888796426075525604332844837817155201747494055756259405996325977351406183230798138525242260603494400910558632287577965249636189260721237832392368753415353907558027610803164148101851260186213756332094740286958397621144983500446845781988275468148530702019667661136796351715531785762839065645603419248048682487403032030665321399444169852119351379266836552581869070609463736941665409518347256048080663619635410481014178652153174860295152880063394638796432146162208107656728359235455647526515014922849774904028338134960686256528628509885620057508639688328681619168670195971426292636215828552508358436808927894278349922156813973626501021106099222937315169752451716139958321720333479640957061178010675659162241799289757060856877965041427524520320844161326273938297354753313699920305961789787553092205912566811116880901719843489475506907531648667908504625576098952896936383173398305324164749785689605901331233700518149986543235213381242189750431422718178942870209026319218436105102260853297530375485964622206820234623095675560253998364850239468360731975174103111275031424036455026583032887530928515120455909265227862587273101391620486989828056846891058587926165170970211760614575230617782932821099300220163222803680272090442747420267979173262175606077335891061132777645230612830720721120294538783169737436159790409573512777250142429671879396229601056303157737610506710159021831515080477808575926419857158693678093053813405960627156268132388423978736054446583955873019277871270058904368237142862356856722599571752378075281108676206700059380228626816224074684503949555953117633543459564217085853654241901982917920793347582430541946606952651814454981270495078038573801755047510072711610630833622722594172481795143200630164900432767486308971140370241264276385673913729943214039589016136173470270840297639414963623827973410324219903880954070849275428403219130760786395190127726792495906960810259860713452028406347722185072076649062470402153592085331991281667211225)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3119763660248158960297195815461,93547033341369546459604166581643225234978840724012,89526699554870159407546122730830639102294043837158,3060342537476944929574579094334,1334051781220289463564523554609628492252005,3765457927076234086,231611788763004697323102002008545612869920625467550581414213901734385712251828,51428025514258250850170168397915474457395283279359361898923007]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 18717365152735697286756294161943635570929184327255848733993492622765401809004396052276278192518007683973755795860077044592637668122529223301822120616914614001317262355001530925288019788414575110893337432157725446320927915114179580300301455694330503064018013700271118032441307037096679554513984657514870894892404154373966332206828521122824931328231175112111498042177758669216844208823736357078613577243061395852575032010821775972697411332324293518452616166305799490330941643994153551923686513435987131305064584088400435092716225299651595039673265012852734148026217353462583382775046357397442743956452904316169710095355547179439793126429360153087309034641724486767726341728052193620612138250178843055463553940117029923123728695517851657232063704364051117375676436302835198505782776147705739940178583707402015512506583841685557080800099567978451863618798467569017275868460880047118767126564594464382927114916616100446992406395340081495810078182465312788405719677535195974678602729448574328282470270227073218200476441470129154495318992760010450688442728071858119370865191064637735844602375526628335646574155835537810951463190233296267025452371671634191033289309176077841743579707726005197576437517811812621382104739035848067968208527893630625806731390925921427877006591875528838542120371151294831445059375372659442780714196299982238695478012409786079284823360166683078521671917479649068429643954571443984977801606387473698413534159041178042485480576355589044983815488643528585345070587538069328465063776212811881613371914637569305671231970837857143643764727177805033845090018704062659115112648330729486593914652557074695092075131136545385142504613829536867927813753178688139877541801070465550876263138270883872600042837789240681557029698955901016748742147806282931112579645846688367627645671210182954560763005447314364261350613237594394679909187081496935704311515321232806020689134395561381316191991318343362312771588473975355792620534848244255610325388491023108000818882157835225435291936087086028642577693989734988226586207899976778060919401594228157446152856951839319702735495723521369173423372057285596314166289737214088513964450852752072690875958279946714837704914748083060871890559391097132127716971292183688460153532601123909494719242063571260351905422531347720616385552255847374021961011037560380999959555786391340407229202733423487597746851194173700363367927311013370345955902949766610668242167170846709279108879726972540234215682496928951900884605725930456740873702301175829479369062102672752513395584460714749305197823258068466757083776564394747787744552950183052210052078465863343433068081816050347632942391399875661731217151598389541124507154086995006963354772278941997256432891279492397041289766761212611459137758271580533543534150103093856902429099952744)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [162848117824742366157778754224808182798,10928552191756611255794298800932898249404498964,89526699554870159407466895777538098889246425367574,15701118582513845447306146016933473199382840346,6008035104796642065340663606781424087692035581949651207196,7847110571956104696160523741344603117601684743701937538083,9574297667064659878285155727262756,9367346148495066307539056899383834864422852155365452858405,93546632004177224145041513880043073560875596596263,696965418741909699177306970215297899217962,3138931043004267146539885868558419523968323892216165483575,6008097970562032827353527668896563573929834442479617360996,2476176293437887186513141908582,25962752021863400093087530717987943,10928552191756611255742308939328724296564917365,89526699554870159813243843285620931921644967380091,25962752060549764298616001279280252,212691976354326668738158339175711458430,30507051718885703715301507660006530,41525220035057160345381894950976992065486994657073122598375237357147735178,162849740546309618359439888502018753675,162849740546309618359782234641466344589,6008050073499266239952027854769584936889461200189018588314,2476167837597725522666743874717,2476109796023329343710872618143,3302952228905153349322263767599303375082434998729477257289068811568338,64484397060996781448219241378723885246751668155215808107562230,285341175325743610146014457,421298384939231833112726089965052100835749469090179099549288547582,25151386377154547522457341328344319,733402722753496349854788780877706925726814927071134977,620406646135546070380648294711164504873400867348404202089939125518,3451276365806184228483052199926261580602047956806632385619742354785560,49217823578502131441074692354216407784910877045626319022277952,5149753005836527266294729239575798853832547932130787163329121263502675,19878207471837239025969093908841814,5149753005836674535524420027574326525592276185713553217437066746348892,2426592194452418553469654222175,2476056591186202187673719686549,6008035104796642098012423534963643832627754780704300287400,733402722753496349855032169777232791060980729635620343,253892933046530587659297551529978938872,296219590646071882986571258,36157798346618735216123,131787672507960654454932988,2426538998912450430376815052287]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 82769409967379001094723510670768365161503412911217094818882576872688415641384954352497844303656727390501667307593930135929947465955310684773840202756350061633018539217877491397081080680934208028408831865814629403277502044239525979971769622781846949067297046817147260553752543695112340851789871048676153089493793041385492434795210050828731528111348342758138050631782270800511749520128724420021695173455712357434431558108832587438456065973174366969269108812960675209283379933977002046800352562188711547707976815649412435528957178923089135471974724666981189642166023868399683840675666702456509766870572796964425823865408990819082644443591621921870169388658733891856453733443989772769163617440144259574176127457930883610885911944496728988990770747363253865366664090544895619491117384085081715392210415755199168387660087849641893124678451829460383838081428535642766491137917577465481012651832827523616009900750533407984796479789793684113493620008284085127490085206634844731822937046594938654646290447017688320381495384043044590979334209376367625561268820057301134606705879027391271405109025630933115211365859873310459432119277049304673712074931401752505948069896578528166044873941477129363737984662919253153024937028270149430025715224208052820420446328366099152609624950527005380010102035238285286305790492762258505448893875142048137365002112339507345626762159092295217086414409560613191839137987790698937929904358809680599611811900908571562195877406074897765265106686870535052012662883861662445049533895017420718365311137888899888629629742122745751546621522095175512208557632907234057533354538336867500397417204184377252602907624948881087045289337212351252624335302761644189650640734947737118265912753875535521405510750177746909848056850949673029069617961477951442651748553174585647489755686568497656629782123170682455236181473667305372043444355783554321269625248675707968234520852555879832967210238527382189316111196479558762185401670407607721160440105255886644157731289233580796512426668481755297755831901318997821278033454961926123707052990598004035525140470598867299476393003734069715369504811600306776690290671592012233762193246534816052876471530745441987325386559123938362451504679464056941026970104930270089732537961852385702588431379506330007929930340373016748228168476920854064822114980517321691944982578002664250385672502316537439345632490831973059312311182628895908007814187341780779542056791244152894509136570766295365933937462099656236868529163620687178542489147546914173151727079847477377817257886972443111490541394437129802207660882303551275111968527494144380611879373983352879789118880390175670102272478824749070375443448662971882332443838266722229046379766288988774848051656004417829046337870405859935714392842831434160041221963229674944743554188379907574246511849863507996938534967141835201877391367366499966204924269342317656089783732318294513)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2357267556681097189959715472896,733402722753496349855032169769978498273530006205351442,6130715566186309136687549975830830710319382264915940787768,733402722753708712638254523022818748062566762384180855,733402722753496348525479605913801889267898251056432764,3070322220855733392577748813437,1334064409535920452017890482556222223828607,1333989300283622904798868892691269325702788,733410396217303772708507458936151056291813546735847103,281703477394408096768476865,42188542668181083389118699388482994046041810327078247616861979676763670220,1676988607523698393455331857067281700603610,3302952228905153349322263812217141949535826406775643442914556995356471,1862038340555198839487970297719,1822460527073231583512345069432,733402722753703254161948349328865266271480570759235510,6008035104798604873941370242488999896172504536358386026448,14006065903569206590508691727107916129110771669,49217823578494092066912329080389175984641939788404743266519022,2476107382894056614918649956336,470652070018194773466502639165618099423650717260054948997795563519]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 344195424601222611123002053874914207930734314001642714044496225853883877145424143387799640837673590991410194209019938357889104173561601849722503111212523182582904177739659090620330922692235403706398557265828888963623299573253974029761399683385371962457114577682895936636155722786316548119073536905220222693815677688607282511908232479694684335185651808077390025293216881530491037078191478726516639866925119684867053315394508457561262191580763147882283451796445828442280231882830428341962270880531262919042819742301025150243489500398980737847903801078127862358570010016553565099031260128891032237949252404498609364776787778793428571718680778426865306845440330776091848057153261215617373502017246460849075477124229797811585243367837210829340291423946004720392189235855330112077619061436010303774997690315245444042593037727946329277901453643805595003666258720876225483020087825143596494034627529882204934933321694036188713302229805005339034293964768970101552552602414742040275602187648878104507360199092336363074606496668950633348003480904207866065773832377799493945620628336895568756994025671898673603961676264681072419392742040869761678405470088420213615102557975545854595933976494654099460692727120459859150238558139327405320788137152296383747615216197329006844974290869089082642956681467688354783777183244529575439528527388842013384008206694581268356878697374566965313381216973453899580302687170057861229235694093062161904567468312772153414227356607718172936501741575927236881530299119316831138313555996227221665976779798269136757431651982507556455747065502875669077419115402772559089717207351949410026392593974569995342181247294460765291298312480484963496048898337971665858102838354060063147026315905116475930642682453900342491239478431751144980456256647272814925930364393178526713706629190178060937282301784903183813509918500880818438946211794053239257336614448310059819788488813933855473268479445876609323417715905200519067123499474574644122199608850883809499452904879737146402117417309176388458937434858245952432632059486782941739155977814266883079794862428286413640325008491972385879338038706665111697256924504185325807070968144146308292115584379151270349472772905084824222229528433160687344929220187541356173643448969680804663379401000173457702191594917352565771180891325461364522504607999645350917512995669450698648878728770131482836716031143950182664463026130471150920140493327740506260365853790713020499514689233589892735534396573937255790691340904920676464023958533777808510368539234966921922882524107040272171235503091706164117615884086672699491639412462382626888186355766742055773126533901428970209150964279465437122722374382897941018324458653756939999099024968688114428250320171467388696551963041218430405553844127046369195433733309166824067939353830140713534305697661339013556596337325622706942991364248175118631641128322911914)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [49217823578494092066912329080389175984640464030844656783607829,296221952585962029766625302,2535603468069250905275100514343,2535603468069250905272952506470,115098963622114290957009255160314224250896265267360,696982703330798934585419080196375429761299,2426584945621308570815901419797,28272856018303744966025948090263984833864020326167240431433078231990454554,4139933847164813947007695341851,10928552191756611255794298653358925868518492446,231611236528933846117854165162982035510387311100462166698452967568543133026598,6008035104796642065340663606622967762663506906762563832104,20771247559810670703081429056571691,3451276369421843867923089366487302836165041543721586966701282403469617,36157798346618735216946,2535603468069250905276174256511,162848117824788308585605130090112797154,691532202230152467729167702220253923625443,2535597422113104177929279916516,7871630500609958694669024674782985675302167085636845750766,84415876716961412427884176114132699631,296221952586017017160747504,6008035104796642065340663606712134508768546091649924614641,10928372480130039672025100739109585309861366269,89525361374045301288639325612613357072982521891327]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1640530364680755899649695064073427630565712040773333537262445937913910653026658765255493710958071486441301698523669806442266402687808599056070969262181059177944929132084439350080977402075255914079993643297014123016460467587399408772290895657001112981399300348998410571868225240521954185971007546145707874072789246316880752978142150477074226782057079487599894211886117653402320708686704038018496852780318546161144311933202480514986459856026371171217068515538704681146617565316410785474524765490079372431137872326273220921495023337320077282210155943061935353318718829922376331147906597430432434597940402258319061020387004877087810297996202920441460246847864880502044162450252073230280998569538550329878917343464306469964418184268492615564957112469760569188433155265747235395681785716130477474330901312011360894380138277368812596590339356497903069319341022786260863230937443566557492532652993226171538715717796219850662919142485284507554102965184360054689873106420729576679258460923289341368405740459126686900495463067490827424474724263034420572750271761651792032360613066024702383506822677806974688374233545928357089983954239432603788580473056120043741523215183166293587177169997408346453481228581240699080959235688215071705984098598656673297077380503406217128107930700451822846288476647948415582147271901084124987185706458415112928086226085404660592874931776033069880790371474372891706356116561392625811649786442344760574439168348638216238881984647727368481085007868898046114439862660790222906178309396795976384840761024952944188955987330590793328602033755501408613139814878953788046679060920589337052004879931973632283379458096399686917181634914752520925432937517033387612911151260428278080472464929414283705032204512752941809207565397189923210630225285744733155292309925302491504811899553082276266576673198278376658444796341532663694113436562949636187382713135490258891525542793243932071636813318818679270161818271646552544448572606991957752251824844487096296822886787050514366645779607291014724722366481912804600640983092989948856614846354361022273357420273856670018771674195875771431288358118001670775041135551318412858773487590927251647015889639893032548522941118230915403132600453620518550847989576311554553538231758912416842483743954631545979930358818615090435020515072064016316227456201054684795248412881913865783436760215200968958016627295283550794327422181606489412938056319886125476845099319622209858046204096545786045487862257423233187176695804041624585282154220677175575193942133235990510723771217392824497919590340296186047151742820873947670584860373348052652789927694038973168393711208539302079865665115968667650814953143536589802233113677149372461580958329378226520791353830329573193177047249356676669223458110754222424091650894327065856755756191217925423708911239923205825403142630439047003501479657481372700720613620180687345019273904)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [25475964284228668315065507451947542,103972638541730896039987772,2426592199175938063399170558525,2426538995223101595840204982848,262364207046274271395105349,166168510199423331008508871530253339217,2426543837419129565144400480852,6008050073499266239952027854304071123904782015337105148556,19878207471841076687423521676544728,19878920632903120868869460995787599,25962752060549764298607204380887893,7871630500609958672878325039045673382954651261183485496157,25962752060549764298613802255960926,733402722753496349854707601698714515544748338455694182,403196026561974198402588981304754729619013083888204607384009952104,1334051781220289467191743897546436558638010,89526699554870159894373463560731842642648635460544,27057784659199855598430771724395164555335834443371943320382598032999730136,6302355066763288481919377926682225897260199477944372874227,1815833474981771607366629096316210880490407363984623567223783506786408235712007157,940778649850571901393417420203841501089116644432271941736827908622145911153644072962206542696053474249727]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 140979337263509548836900405792214121732753401287148453579364609909772546853718743587568409237124623904835699848905867166931385154089315516126866540465446970353830982197222902484150488850202991224961739722653778843434134184333141359618195446115317135870633718241593989256809213797988709301734711572107755590661694787272483587652793010243458650479607372158780867774700281025933884901888868428265956016804663732184958090449531273055209660817056064801554499570011386792142016221237029920447867832363784402663123966645916698561323886677889590782837580165107480215216934115630640687853191530609176272402376289292008255971733052157575654460151989182202904195200796295345632252253597184384310071644488791060287182014435546135865547820797167628009106059688043552226247583584905084190932052757720987465615159609655751993151305702116715776953567263555477229299831247718060158691789689275936020836083319786100176896505753474584503001363062216976625324374266101732235385738732328123962036233530584444258056187764468997743625154813444493217298584407992459173486123133717471620529364537134634805852217984330783796489185935858618258991852745340072102480605509105333973775961062422073383372472209516606637043362741834486723905149915569227522348329242405498903251758490997986185146075297081345778265350359068146050538190618898697939905960473169079380246286417697827209323039853450930277850561880479617028879259727971030015596472394320041683705335472929909411069248194464718666884413833181676001109357368141180709107709245657236448735302215381937985079692963540436904975691267444482974244441104425678514444028890840584212088110286188184690754670317619785518346874172269400924255968184334481875768005103755069166676623839715275833871494414509956906463995506811307020879280968571400105292884383934144681539300888453845001551915687929861727688873313999043349236399979489945540392965779796907247834182760266657247760556139978706610991861074371450513805189702775541132376035492178518537207348435677465697928464861230055897262192426147486873529175440132565402187696529116524221026380458927893946404496608914063294399179214440073044774427837832979295053282907781575020786681692641670888052261541438252326969115666850051517586688087345278389122953208838700532484107330796201399488014380832271574466195739590960029841831726450864284845245795592485038344897963666597632298899922179636749191233578448794648881947291067379149417400368720080583223748922267737910372824898693003171227774276323215113530007100311727792238460360023962204847769807797599033334036080762406899841006287617456555799004028848970085587950453612650148761415904209755294223587685285751267784808614902018458249332081219033730296954901367493501887561068128668126865307309629313677486953551443209760453047282511228764789952853567858198506678430823503747482175395908930158389897972623241)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2476107378171798227235617328289,137392082461296630922431894852881144536911694187682,162848117824742366600554674989433539813,13827796077529150040434070631702324031635836136,139949308749822101061003533833106374730795984702709,1020149643147435606572920229111,282921259560937452513152248,31073919300012798323253779356962041,139584334732136840938578000977190226775805244689661,1709659700647402259153704159668426920414466,3367464096582533139582367190275,3387146614605051960187308068101,75109252228188723651690083224048454924,2476107378171690132048467414286,2476107378171690132049004743951,93547033341369546784122720240069952015933958475025,3724019843740355481460597869842,309517775202462663768591669,10928552191756611315234766008808402320284896687,10928552191756611315234766008808422112031854060,265991427100934502077025773,1239246707223031920645917187036550863073040644107554292,345601253050858962560091311617925654202829852229898856310708628770773669924351]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 28459555824034087855618687799320129159920141860349938320692833326623940288843634807704251797290512786232329545190009521280127232158386539277142481732427057709414467800754136488432828227862379145863774556655090828926356253137052334545683822311250548325325802827288818783080454307080899018527633730051401610841708304735735434909802209249870415278531603709697582269971660563031055593423371148321450210548188789814309240183528359551522713836992398253630554274256526127975689294529001650432118352235634299468674691240640781388608138808485100092563177285166359154646292662928596367504906624386601502895183181085600035621126434732858363372162422523845404178043390422248324882642565756684928174954592202505581487423048564876398583040083837936707281735054215505716671107275387330108858402031497369094810937287140020619000317238298429754936920162902198237330173519410705268009779975360160196719279983021375554395000254455463158405257563859628011707334679677549782489545045447569928488964883375805515721303783437098915168211755683702000368845133252933427187171827712942154234373549176651872652859673462214942222975794465258066056630387529792928867741699931044956137649291420790752207770733405189490207544051680705678227643086061156074366855572362866256925220078417965772300485218973360123535506898281343184054565534973773101378380945601005204648337365521936557006003099830859178329558108312227510460028285558904258550462427330314947226468184841174876575947580174359577828376416897207279077547419850406227142701953503693753933365259199408959015186562026308579532281346998772434171566047376842117991811099021425137116937544885618289793550961014623673552818343388043624974696506346476231160742340515175960524015784088459039299982279949968881199458709414281775482401610173940205500707488111945690739605579398109558851175844091551577689232254099410356949256864001059804933781603548375520943175962487490281604506003893191780350352665204809954722237018486996849852942291592509410944168619145514641597328005821158232961521128845271772142847771744116281613133898009570496028353943923514262559712753621939174236865165583197968553781516459003449468093604632110260714271765807098414900087917316390797823702649009948241988568808075481706275798208654924561309761265994591296483822647281596002148835779822500535202481805950540643258452574760634173004903567177614659784841413685576018797825964990701552143827037068802418601093484474347954170026339607366007137770286732870758769711542128537267882071432187337836677322694930168929674527553395619746635039811233370760630609777561860615474850950286379937607414204567566100264688604448014694526942963928147194888968581117788146169488831935704809291487387947324286823218950140497640331768777784058749652825430963153448502563646659818757227144003403668763859675009996624569973829532505058061428484249029)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1334051781220289463564523554679997235875361,3109852876785516261933929287336,85080896363033853696772495933120106421,3169280050826692272139925966776,19878920632903120922919271847874489,36157852383216118190010,49217946202105989037687012186759376129711442382393698946076604,10928552191756611285520577845670580034072399858,6008035104796642065340663363362798282929141367985056796660,49217823578509438681532621105356253302765346449400875749134334,10928040347923438836112333673688901148136722431]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3081379948321229058385179604005065769411679014084852694241238598137954257219947261165392099953461785669071132107094360327236807559092127686200381226982980287862713627946437519627377876531838170177055875475783195880192871194439987843278853616115231938377762954052926569964035470478410936367178681815888579898894374757608556828487152587672631374506175546530754124231290364978407994239626807282201792987612023178156252556393410241559000358463851944013607602785407677009195035328226663993558515567825545232218342959943554642897648153299969951852451421385883403658702922411105315318919238940309280354545129376109563679429604497286533234090346798101110934257972048044904563246797426009748645157273068890793118152304381703819364734059773345302382363519611173574678615136016180621354168838037288813479673797711745712162783677173046608493886338129042587228497775596373545238742483720903495620367255391904633060255676380952014773114515346165398338985313028239219299519396317720684134227896747965160318160398749509537875187716342256934981303209874695037504764730244626458278206821285102360003549927235924538214251027435074540330272578106591861714275093411036404923105917432730015032916045050058816036287382416234784225094280854655773746075967860101586038604123000115103308953040855542228396808924128964996088405681305289234884011735652440292716007550072377275788674824825890392308791246890953903606147545207232093627904631778126884344862141296451691205809743308627641072765533427154533952066708078370438424746222788805222433156806657222078400035564829666631260295672165566897758922074919599599935972789383596869487990411113265353501450155627394489651778659452206771645906689821028863979924677720803552932860074104179665741560303401785452855377825275622498494246312179928172619364500740385481546491823577791391136041501398862076404572656668721524341454513151916586918202864839609544812457597424712877864106689474706122936390576095380197236533718963914903205779697353695796834738168299309334564295943858060557196218606652644641108509002742486281141410187039180238184803797946210936780539388811646884792096157656767138017902348997215899716616128113886546841822718301226923949893554267586158660442788085694064391634883145081991761628587486697329459251897059087263627420778545402838875646297859686589141549691094583325533496427742088673762297120598985502269672724653832263621604509108126397745306887816699769270463001955885670372770651557866071268958220219980083002839744805071268094820281871622217961142905110932070339232576353076623134614661610667673763968361888048257017643103890891199573805961313687599227961511172571375862786315204036432669020467511177886139611617134843762943382046249658872201558882083990303199266463415765732081100300999640872821635767128107614321762153301266615131807956660217493597)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2238410804028617386659635679244,198285382015435887961591822,10928552191760019265154312328682207020815175731,29856974723800044570458011854950478,309520136673969663410491658,162848117824742366157778767415994143124,35274102256442298290582,35274102256442300125602,6459258180094009558039089135465585826635336000107277540012980122518599502223338369904166702263665382107140535,230923427035490529360433592,212691976354326668738158330378813133241,1742372670294644089650528684929553937387967,212691976354326671099918052357953999296,6302355073705778419655359471909966590665656184052735496697,957879140881468333042281954825793593944447042993410559]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 94007333094936637252433147900959731395069515625491251273786424241682358857187935055506785003545050582041873021871295648426603023283414476143274734811004275660988363196459886959073991348966668860755016325277216828956366302105469713630109741442417011198190783891542596128069008642180148629666940006393475732492238305337201984963406063947757480895437490735965720953673125236008267120594094034110240198734456715597004358791707648067408153085385610249241360995119204105662083838800990931357064362688767783066347770805407217305202671359297142537677377574788241872388780687811683851935040719176824667346955718472495222035997200182912605238456678464055177130687044405748051732872031233535008110098832176308251672952398750664499455921902577799649675000523621046934478701461338182397210509977775014637973364530559241384555454496997849504884149254519859050739494551450445641861602367784485660722786819521040210268302650759631769176375422853880612274948701031711303895727400974220112858843612210729948726104567346871943251593095173766585769027370990288890019332206118712080468869809073965709215790700789283692363353270041746209623201856163499915467218278981462322323331645357705222088075248997015662960006689463943904121758763090594260488830179125456413861892284040955396330177197339119785135079773582694079080698280021998499878449116794775836277961650688992682101974657384226169338514494148781963925662339125548485980646070330772064794770749047863139285002949940748931717583656101396557681734861666748777949714542540515115362877727449409699633418313870345125690911873890401615935953816114587306038515370974234609804346244236375275521116292871151128752181268541878813127477954050485546364813164915675794495117632646103643775294213892646346131280704234451372708347237352251399539747082428150244493254464329496163242257723212640422094135832758583163150263931693152749319509709418530838492846403899861914954937703609354005005932480718735344720418561889713650944296477420240050734988464825757549775643399292558189137456520266272891879629589107598965518214991459946162973752314718548860388627466145646937996050560091011500720380633622486802383921907077048753830014031835045520937667237284558061457272463146691720589031735923177824360559576273772836423688821014130057966616324153175275988345949387038370121825322302792634954416019787793810424907295216092760830878894469581313388186172195036160830963122416481238802459968477848647442988943869613823320899772433075588281022168303012700492710394119294292673508629585386762523009751132354693198580966030965769798472614593024979545507700381779538669959951491304849710673655082761165770550913172763417432261751970313258179736943593649313468772002876112452776980321593568303294289122431347654790998334959121981831986211850036300721269641009933620345080425299962)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [103893619504,296211030564029796724396852,748378365012977192195510431977659772309506657763611647]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 10337204846297692378479171872728249072076625102915009188984631174163854625175239106887894547742914944137056814011967756282579545341301864342009482714845069250733286499148325135461790364962901429762569068225935537437386693101780449710859201375934586290233243939509104635793618600676661891433313082952859428821362817392589325178677906876732586958760560061289731030326836830722819227364730342799189764951460674366096214419368316242789832693951321250619535470547193685044621589500312288609759534065079283781366493023850725205451491181089923825725026083512523108018869812129683910643147618977564280126284687590818785271943398094427371873279812109638458584069042667605051736806120583916221093750267122351391152813884341474372438191938607965448403846911514287256537117475982239014475686322277406855388316997190061002212619629483388043599339619343124237658506826860376170601171330121820706597351959674537548522716216995630832477551480870417956571224060542448559237933628282871666627097858094203273253861932669627317878964537092260635538408097091207000391953970763044881713532922782530451133788900156858940809214297823017577828389882057025490770013455861075801654376361770167220469812475365820980109246862537445234125708124071952771978174254049001252221368341869561080193366667484030804617432822646987112114810049640615997930581963387403563286788768896002362042864433415114231417317167596431425444771077879588405628802893319952815228552361939235040336941614706892701443353496957108345852139906501232316193092259486441765543322496055928605780619314221468734888893303559077521500249776816836809613259798210774900332446261098323502049796614362613102850014008013115492283687766432355977141956326464624940191916122850970654246271848514132182938164483398636317743057050544311999778968871500344388259447311895609672234003226564341943721896487753148712925088080370775158307524502590992482429756903821608632717917713548355154149547866543058435085384980059808239787427039500005130954473897736948310748489125619944052659935138485091230697475644626930157863797766670624488502619574249016018296081608190361283703697199794959418347389584091823971299794656325222810171248829362127463813665413783189871841956604550020406424745224113425892307386330627910956742395424861610628627932503994860648321654343233740429279215333172775913453478270259289115963679665722172127315429305050085197704638240689189985255006416442659256543170438406507742199226610733662308773364788875702008237616727547228622598866497008362339942657894978297234090659344097155687793103302888857260696068431570852963877757213895819129773449631112429330587624411247009071671112187569685620870229154261935267061174241045514715084676805533804279947254992047933398136267740093818901579749)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3109849250450833332205639357497,2426626053821181746688166646982,3070360906481564695563203171528,2426626053821181740074990752969,2426626053821181757683282924746,139218959507960259570216211451914559556382021571836,1862187960557325955570474966252091639289090,302253001853784446200665358,1125515939522942000516805471527069333782630165194134806,733410031243307853556329134462475800295289403586073880,89526699554870159488725271488141210069072119518594,89526699554895416767815956981114514615916561356191,2426630890411056758666661156282,19878900825859687911239924665243068,1399403940896723704127996886338436420523454,16994501893061555123310153888991962921822770633,6008062046120679254705410060210276758011147698800827028946,733402722753735949184502104314241128718372904809453022,176521765134811218502964703,3109852876785516261934466258400,2476109802223597300208262075873,6008035104798515464052280546036134752387792623019932702200,3370396525804585129641366796819897425892498865952987739157404989707775]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1414115673263178880920926858954315829622597403464867000304024350989353896257242354851013596381273565591205187834002730641650596500937098471008393946811660883814778568579053173254753272280187573417084624813606823475613925515098101226660700384468770670146835495874997735576319335891699971739534802812192411579802907587976797299348508027609576144010269382073226996141618714637030913457817975979884886777022648788727947122141333117492024481164256936584413953342309476080891434384793454020234364600584972476203043393460091979988247097630266541255008949218046757487412568291773026769886059895501917017783510483356251560968699999550482772684956556558992334259530321124523471172434313549878222073893240709681914207859008083587804425186434979830324855428591659159507455794004382530998685276673145183098527382811335630058539156269025570366278255376416828199176314907964325781847970001498415477309692060605740169223900343349747207700267860049435240093146706627070480974307006330385021414418077194217625071978448105637875264597252394570741571186257798026888950238331604519586285622001595189933544116001702400696309301905015543917304906794842289169437676018411912505804018132519035989560539401332397648700374858263978109390299394545924686612927882993846643102965086245594155632438743911174546094332931972369825751154048010525977204183056305369916090901210000973627507525111882005203069928347728251508667024771558755955701352196964987183635084802021892169196880217579358538715275963083180578188840413089280051313294570907397079048999034923974923999603903682956624564442075516914705299309303260130423645607034170203302193944072342672286213267832647187582111969425333125848841691873834532975357129050132945380721737322251748829644132168776879960691735860768322551807670895156927007848159901424208629753914140296752030958813554167180773049099407606873092446210983333804660421816572222377359199682609950343579610918641350749465564395658763368739100780622684356684969790610879702287376726807961004931134884654362971477755030593024769535072468689973472205989489179178517390318745539028850456548274188607918626301496057991081345056816183267735773543979457512227963732590932311382147082733539518826543773476535341515418577749042151779207056544991535151662675642370736810956033963645314269253615410349679083120851245201090007122112223355141788179715962049385617413047567915803296377350598432160443822061927743471876851599964163411351476310125510835079007622084792971571649936487983752615981751204769889566933138802068675589794870519633190808094577166085663336870970851248833644930746367093310021427124016291608275789433613874828838904635747433114224095895935202893641072601374931911235744477213010703158862145125270855571086782666086057083288177644667861787170120905995560906822124561536885261540973296040102146701049603235888760673587568)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [733402722753735946526046112744409383559274931566892654,76536432392939210477559886017503471146790035771636659105322622,1399403940896723704127111010204766367045279,89526699554870159813243843280455249086064270169803,9220241552214200349077340453764018996189545159810769442540,166173377680592369817914599116406478580,286549955481165002611775234,1399403940896723751278907756408178085910390,1399403940896723704127111010184975157745575,733402722753496345866617777946321380321617361721284526,403192410755023600019625707654585610835674222155560010908336936887,29045579304450244609292955077007288,1399403940896723704127111010193771250767814,6008035104798604873941369755443706655035641349387049785301,1399403940896723704127111010200368320534493,14875174427324657429241728285900095076294187567100169220143250285340877070952207144959]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 19076928511091675254612313394248668798723914649315399328356565867169465744810620473349014235553866761070851699833641101427082856169098006092501783271504083751677684822912543036813606948555994669111718686619606908811566025825752603624048964918568493085605040752757374540153940644375122893206504072611396757078967040726226407485105995421143789699780037744978058054452250558249747595720951816749499547911029822589938833737027528634040898459225168120302195573653453691742593184135224254584503532967296617971804721483632147342757133727005060688821087065155810769183472553424771011415374519297750004737085822409635616913784571890649525561512813575434852836654879914559939079215171017287129280023875082804196109725849529347335434259526734564812368490342372754511186497096336483637643918864219063396914213067408141633935438439564096075967367176022745479545820485349020120961576233289196685292234485843611046348697882359159153983098423447824945681365567853663749875197679869865908648334188889389132800657101746849111178002123526558848079930787658432827143204612688485862841298848832226778931186585590098872965500730791329420736811529962369210752166837904562552270831333024576463355481095656568000518834326577333838613573749087578264539836322232327094052096198067989032153475113489089751926854069509401496006241429084089253156210190578117921643210532863887075443882666246679935108994127475879510146547384167682404211257186729811084913366358307009299771499028617991136221562558841086660008790626147134358568818882033373155163112826662168957718427870438921441560429205461630727638449746965483376358365087878173601205461044979705217090270145270007653464993972603545170098197884531299551130141144636510333960486254251038417010853225177814434556132065329505577077326110152975968468125043981573779854765496166994517028686128016799604803306276182699182386932341338233128750856689555734902970618151890089942023844359499540770348066582015756900073208059161853210203971393765402680187716016626337564762357911801035664760655045460578059366014639198293801783116122574669843605485555580684098152096130537429143341057482798457541088032976214209089298180819862115549877127790822845844250082671916262338437057307375536743227470048541675672372174822808260985066752976943268434894481341987944228420227955452433429567168747373663297766216743507546683409360942707366302946631412312683407367083532838547810714179219115952229422707600293894334672184885658997831116384672611216972321828130954595631128937817708644436766840029406499024048490900119496648077381291149750465116261894528602311322862184528366880415637354362033632464934710518448124005571536922197250944835262583663742377580036843938098135718666083482813033760526725587670722300496297617545782739074765519781927808832720865164239271312034)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [170825676378994592788953980734932965392,16994501893061555123317408623816724270921996318,2426626053821181740090023139563,19878920632903120922917072824621292,162848117824742365714624509115746670829,128623072637311213413180046278173921262144731502830,16771494441076248891894797444423571596201613551,2069079638997130600223180244043004085197044,19878920632903120814817482259486965,162848117824742365714840699481456302326,162848117824742365714912774680565438711,162848117824742365714624509107155949817,19878920632903120850855076982085882,19878920632903120850855072687118587,19878920632903120850855064097183996,16771494441076248891894797444477621380209891581,162848117824742365714624509117357283582,162848117824742365714552447123662231807,162848117824742365714552433920931977472,162848117824742365714552447115071510785,134469079186634825085994804954213638681830603905282,134469079186634825085994804954213638681837851826435,109623551352009475476532156744994932983266427427076,134469079186634825085994804954213566571460007844101,128623072637311213413180046278173849186958507530502,128623072637311213413180046278173921262151979948295,139584334917292985299767133872562197671160779036937,14273810978840819100042789175548634565255911691,14273810978840819100042789175548627966843967757,14273810978840819100042789175440541575787075855,14273810978840819100042789175548634565256435985,2426626053821181740090023139602,19878920632903120814817477964519699,162848117824742365714840712675595835668,162848117824742365714840712688480999701,162848117824742365714912774682176051478,114738807082667635690254972897180225333725681244439,252573198119766918972538139141899737370,2069079638997130600223180244042999790229789,14006202036458451622344359670707031296583850271,124238567725318504658569014748730111087003577538848,139584334917292985299767133872561819318205955103009,252573198119766918972538163335450515748,252573198119766918972538139131430689063,13738593094076084144645934888376032693708577064,13738593094076084144645937249559274128531708201,6008035104796642065340661334765307559227656688240514488620,17039103383458616369600480061424989255128242478,2069079638997130600223032525889449661225265,1143474871642464135575692360684029523087876159154673973,957899239740735406633373932962565442425485168208304438,1137511580791028558344148633658767317466028657574598969,2069079638997130600223180243974819599538492,114738807082667635690254972897180225333720043346237,9244746505225795089963415885231695040134039803712657873216,2069079638997130600223180244036405136382274,1334051781220715341534404802158723228162371,138853584098627537329427908960598679100932369045828,116931059538663990067550586954976531768343893891398,16949900404658985541667297703459016410699553100,76737299648471583994186784590005957123155468121969154229721421,421299389496146945036387464086465778350404622260877960114802776398,114738807082667636907437233608840848256578417776976,137392082461301288412931878040473004956716686301521,2069079638997130600223180244042995763698003,138853584202078695489098755477989620429848361458008,93547033341369546946619681556826108431289596402009,1334051781220715341534404910258310572595546,63078326272270164957092799297843744627229346060785689310189915,1334051781220715341534404910258310572071260,625353604904797371941138725699523646094427758660035257497824942430,16771494441076248891894797444135310425134389599,733402722753496345866780225437185557579585390350719328,733402722753496345865400516453825002804074303660153186,930960841561452204045125298365118783295866182324115820,116931059538663990067550528925208952628643701905774,1128532114731267490814705233660641060053145294665603464,618773997352378969570724590882315951185342334356298062121454229898,75733233170843026169512731287983948343967670778632466679388555,421298384497825223203497582998810903552569294120460990884384561548,89526699554870159894373470819451938745259834431885,36157798346618735221134,748378365012977189537054440404197706745793132610902415,49217823578494092066901440044810153413247202317749710701123985,76737299648471583994186784590005957123156354160159843101104530,116931059538663990067610017755352444749267974216083,733402722753496345866780195722997837271614905247619476,309521167457480726812547478,2535597420047104874873173006743,2426642978045110821327485950361,10928552191756611315231135688619933159524325789,1334051781220289459936417659956665028368831,10928552191756611315231137902805702548183243250,459633710782963,296214868171555404747856372,296214868171590589119945205,296214867847296231577180662,28042365962454143064567,2047301567514190538561376641145192067029497,2047301567514190538561376641109999105006074,2047301567514190538561376388908419972258300,17039103383458616369600480061424954070756153853,1677074352304209490313223951254560277944830,13738593094076084144645939463114513177320774143]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 24352017469082230719508431852420230330096412064038960100940416307917274077391057678343898727909011635020049922567726054989216674247790070158215922245922923589468620688178013941874444958553256750389819842525661431479336477524237422037335855783373896280748395964886968386858998947606681633518780800712735937566094470270800795169161256981061886909550506231862292112256540757872715382255067555911412757880809458452682420559906570311076708475431196492842327415233079350530608442308799864184792401690025036014641483830796011362724436704402365914162432247593523511895298602454079415403955881559686923111415285966605737840329440515416184761220474618731863511637521020134795608727984197412715875171424458394497816409323037812596675500096689217768289149233187883879896224611982224210086940255215726814012885335236838352008185707240759523488848061834712598171959854762134674241961274430621096948688360461210105666017592292549992161410187503919349047089185135678607880968307126436314814670000141687331027803523576290391234638095414717156554676161446455938626256773470481921885582276185673155428974457967600763621203571844202132747996152533238628841998054826438068073056380821477226818852146744752112857204184021072794934726643231219692406320502000605207179383809718911488370423293948765044683790096103961539809499222635974458414066797911132282612499416902683233006021628551513447362098343329558219926649088330069962232731605564931347267755435500146634140265331860154104659662954958447183277280112543639871016925982704083619659803579912522545341724491960091640587605621001220500042947546948668731332361509367672412552250994087373130030447280586273226652263095332306399772763336244823019543767833549797448871138575045727554841853768026872652142391661719103390100081311873875526226826995089810372993817256901240281819757630846579708774638681972521930532604172331251343196993306211986810892649420247786230507387363740616589691451427456939235431753555346246071488560329257713904232753712453488755293888466100709052433488110985956276945563613560816695115434680418838564526063138547168788242798488116442654855988191740459696529508962862562292960904625005219305744220431088459020665009755510533026852548699035377587873271680151293895422538249595275857510576746895947807356742259420701112565530694460357491519529117999257151767036823590924298282991511739945136955547059002902610330022228578812219367894183673347177919795918167462075820488502860704973799138665896689286715067808580454368691825060485942415811448963603984742810837992326751187874178571803179383454400508169509579064321528550155898032553358574984488676524870939569242289052324864943053959170543441126374688615279007678957931977294533880916049303424957762258902311918938726982427110240382789413534173576497256480524220512338502305680735015211332468925061422473666788856077569348277112262092070055738567033703963913034824415347284064719697773103601856159301253444175342550395581448547842213303117668514693038621696692356895682975467138377351375768197882930447444687243987393602279654963453883262581112606448064238443711132768807100142808808971268619423341201499361419359174941149957999074330844329562670304669633399024593995367116922741)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1677074352304209490313223897204763921111552,1677074352304209490313223951254556519324162,302259497341730125124557315,302259497017435767581792772,2047301567514190538561376551070991906429446,2047301567514190538561376641145183477094919,1677074352304209490313223951254560277420553,17039103383458616369600480061424989263718177290,14006202036458451622344360113500946662603708940,14006202036458451622344360113500946664751192590,14006202036458451622344359670670995905447811600,14006202036458451622344360113500946664751716881,17039103383458616369600480061046636308894243346,16949900402664493877027082895168530564372158997,14006202036458451622344360113500946659113818646,17039103383458616369600480061334796313885661721,2426626053674400432028539443738,229723061964382549497829915,296214868171601584236223004,302253001853784446737996317,186196123170780045966203422,2047301567514190538561376262805431382628895,2047301567514190538561376370922608765098529,2426584943850060851769594829346,21547598636703309781539,309521167709790057816087076,34681896691124915362341,130084574274642116331383744410550121720199195056678,130084574274642116331383744410550121720195167967783,124238567725318504658568985734510404300513323178537,20284836193428271833784209469266474,114738807082667639341326392095508346802435651983916,14006202036458451622344360113500946663409539629,139584334917292985299767132663193566014608835598895,14006202036458451622344360113500946663946508848,374782205314667648484760113,15165840786782044025704221301105902322463988274,10928552191756611315231135689016265320701811253,1334051781220289459935237140415531888073270,19879108809466992093511243250293303,372364058473490014717532728,2476109799566689499320220015161,222460946856641077342788159,16771494444399968552319928420477358976707549761,1334051781220289459929481071695400915098178,14006202036458451622344360113500946659651017283,379620269830417386161756740,14006202036458451622351622375281837229903108678,14006202036458451622344360113500946659114048071,19879118719031935834934354814392904,296208373152019271979588169,137392082542969721087955001729324502999854321687117,162848117884216686092292416333140613710,939940307621213271574974386162145776385746106414193231,13783194589790707045031516128872154909680261712,2535552683002224381966991678033,89526699554870159407516412163689629921535503882835,89526699554870159407565911632259302717221986916950,733404549987703398431644025225915426045546751180397143,3070237592653150582284733635160,19878207477885704938716581363407449,2535552680640950998165506447962,166173377977728207409410618870561987163,1361277694293426917130786150703863811725918,19391231570947150864254851308313183,9367346148495066405540378978262304412693799609711634078304,20284568800800737334238428569459297,733402722753496345866780037258214312970731596446456418,733402722753496349854707621521471179765822916112865896,921981375501691136515600521129687073147307005842283114,1143474871642464148869513781663065779222383098618108524,1393952112677739366869100441164483960560237,625343159807509688506310462543974898848509243053060411655619304048,62074259794648185941596845472309929985350929091437813059476081,162848117824779849499465054018609011315,17039103383458616369600480061046565937733425781,17039103383458616815281863794356162646947355256,10928552191756611255796716504998155126867974782,20771614065030016610928158022589057,114738807082667635690244998049799755077642923989634,68300874916111883352598712305870428805434555768986905478716039,875220383128200,884016476150409,892812569172618,58145434444992562616971,58735730255351268268684,59326026065709973920397,58736342854866250914446,59326638665224956566159,107115240080,107117271697,3951620676003615913322891598483,108191341204,3991254102435333423181805804182,3832797777406804747994717903512,864225266850458,475121130313705348586363548,106041498269,58293620997097221675678,109265083039,4090301396164705704361229638305,4129915477421837873158001613475,4169529558678970041954773588645,296217375883830730801633959,296213982043187147932654249,302259496584879069740292778,36158681197299221748396,37044124912837280225966,10928552191756611315231138050487737131676129968,19878643302902249687673757448755889,89526699554870159894373488953339250983494011050676,10928552191756611315231134212772316467751213751,10928552191756611315231137607657847947171388089,2426538998027349071971978009274,89526699554870159407565880198859701056165156444861,137392573224698303210484306545460384817127896341183,939940307621213271574487182500837246555975236052835010,733402722753730476751301994666370715675214549842844357,63078326272270164957087338164623280198365059427620940950788808,9391866083726034948771732121068567167395062510253378296523,6008035104796642065340662308320968533917487177555661314765,62475994305712933510482355935356680029635727713712623161367248,3451276369421843867923089366487302836083882192327595284609320435243729,10928552191756611255800337673944236865795152621,162848117824742365714624425544272239358,89526699554896081381803945917113369998761068026629,1053680211044853489525815374574045983113221404277791516,1125515939522942039732033391420457192684843937637784387,162848117824742365714624445335481539520,1334051781220289467191300743219946187578321,10928552191756611255780993975278596465663859677,89526699554870159407546115471077561355954081946595,89526699554900069065791300669159894477181060832230,89526699554899404451743879726515007134846398946290,231611236259291590702004743064184999031347742018363925604140897799935835954175]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 71460734084521986552460690194952195904667145041206707273584837938599945643690070339947007731989582029720696154191410179000470437749692143510206609922806049152387894750580099755271939569136833146315774713501252542505933462822839559105515416779783502954350123955154763321585934762895712221289587716070919094709331736634076767241399304232465798516983074578826900952699621535782759607236430568834162749335334564226605659700608048293071977908827738002190712154931522357296497377918683436523746680950472003241929268578098415389458083757295035243507280509541603994688118997915000430604685867105131763242073436908001510203437135340202242235586612147505256033398788933243434889891466335871611581481763149990549267047747962167846494058332520100407981930612979342907900895097148088792956175504560087312845306604722403576394005814110859153575662455201286978059026342083162180351768924282297221178882270934003287606468537853005275985028710503254344054588555697472692309807055231421539175115164042719825319438948297327585046570176865411036945218155040409716233219677394536281065984675803833123976262286770868527640617794228351192437875599717798611258058397333053213076493108807889066454905143798491865367491558317291668084800054522279408043126029305902322875494722378519758841122235224156414553966165405039849626162522731724931222205459712360106691861230803696236048265079117739472445243854943289941788975359477507424836165815302156181561076890810953739292623010169988604154970429882023868582301887456845403276896705127882303878955016260235367489835536924732700515138805405840864258261548113449544015789473927059628625804404158140846218263491268749213625461542276431029396331977933924063227870352506005546589420120450599322917396922583551587425534215280172371188887282815890657662522304412069643067613375407083418538333560066242524188785427156559503177174952708804727136655353783728353389068864234247554538220518356874404349911070454321512256051103360775307251637530880680755798931961004764081638815410411052324140252462380702164831238173837090418305395639950573188474100182171982079608134370193851950695465184671406035367133093356024498661299737095825538594993641521717992178128215066513864193555441532548157075451319933313251529186719630600825053300312879986031480092471576405473018630089770502472811155339935642279931282641733797356168291901783356343314755183180073803711097061404393139725316954684779233162793942115865782671595936639706521948682034979643308448390019085674357911690801663679889936452791905995294808175710024284456889804812267532839746203877583902324943502773085286019906386281675132889760466602682563550004726861755511756098510132524484979882943182022058632602361502037558902430100275050178575908336681171453931422503288954770981310898930227293922818711719894650737385635747399352031087068783788575686296220469049979804009297009807475451701702410000648768749838683185884100092106657637649515027767789693137862002596666252615442975972019792584803864557023517708414670438408335515752600429389656135699221422777661110155557073638648417290552976831163343814094635161334621746209925758650585252553179961898782250437541257230435232675971677844512677577033525627559725659726137903264277896845614190752157578733851524632568330024942815043824221393563889074527215195558494101686246697113151151471664129096)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [19878920632903120814773488908688536,139218959507960259570216211451914559549784951807142,5122906617062743158759891777293380566178957824560181259060725796068577,2069079638997130600223180244001216469327100,9318306291187357755168604632487372978877151283527470243126,138853584098627533840665290243735488801468306873680,62276402086463983031041366879149756045151526962217234367143256,162848117824789517511478787926627376576,1334051781220289467191300743237538373656017,1334051781220289467191300743217747164356084,2069079638997130600223180244010003972152822,2079968674738600631054746101201972843470335]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 10457610700596678983014694467987391609025753834333281443267318628999473567870676880172733358428998461902014244790951241283688277031330193019329441833817009432615869839135899515441408616079459340642046206499423764475067193278589320352346627507730233991907630199058329332600078210431167009555764288844299165164856120926206099533752939660559388755025684331839672776485762130767987185095441712408866189925598322415562261981595188697823903547641798516466100824783766963351470056362064413105778638689157928849888100023687966555451833584845368079725229557967212924896718793261688028308307214969251997710800319000262421745926476681669583313791882534726718678567171142561556084518992980816850307506364784127980060662285839616027346162936727508299312556946207750148560011944754746820668528230099825268412037302266720728476824718103453137640504695243095960848624772656682197954754989085484611328289365805294973171781416806416663391148392756914574952954573957111129767822362246850334633923087797509200518775968556244331689701154834609193214640058363286476175444361267071104252497337581002520009900289109998631561243842732839765978121133581929398013305317241020260173111682048960320235163251664907689682873488941548941210862661401537326706889983667780047413173001265710875642149830576273127840275744930415468358041609080199922751676242260861415118372247518407495641499157379273459633640240686610966823519066955712963677687466261266248297228366793611121811670850393807498804890827475534769818493779255532637759498440360907211633642118560494333232641618779111475475074508389050505241964538316156649272809048783204735650264406812669888162453431358213545983950728367358973605335524505227970645746430328922887584197500162698778748114999181295890681724454402522048286805059263274935939331060768374242276827616668687183536496375743919533689958508884637527605488746667948525390246516602546662101157597541362153726083238213216243377870661488699061415907294327570567356289042897291555062518636630032677729544953720893103302090226412825572170875921070836597760494998049118878519721976523700475047561183548095150255730937457193402639863033945704659632875487919106784820669188494876722889248027868754190812003415736274629203906734751986979498345376312538443194458253380706180811050312901434776963530649591501038564380884111220199669833112685190380962088826957469855259396586303577758559917616110932501359321187583173579412111338462040141641576136185525852956474945529238340154139000248014655547345708040571940468471328415808331120302282287837718911739987856773957774985736893534470455534938220410985420892726402482157418766166603246472132808737661816095463729656412631938491927989718254947533897587956150680043647809472561236934640485484595070655921692260525677323023016659505671910341932927383401834189254389001518964977635437056793753807007987151863541607788489)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [19878920632903120922912668335660703,9220421164555250642199806183702368075985646689655154794147,76536432392939210477352981046135097397032900899769348204715695,6008035104796642065326702493668529803838758172517462925047,9318306291187357755164616543000417648860652583102956134139,63079871108593478168812347923048489589729949649818874513612545,10323623365995380846247692354792956420143633466919951949601,27057784659191016213116082411977136582746111214948628657897078975730966307,1197918894003954265049026947736579106299689,1125515939522942039732033391420457192684872524940107633,1334051781220675727453148354561263636504483,10928552191759775559296191320565865112975892439,9220241552214200349077340453764018996336380515462608281562,10928552191759775559296191320565865113513025518,706005226054849261792700354046432175303595058344009991808535748607]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 21860592207448817721424162192021612118423159412070105323506618874121339812838974667164996042742856042481323209660280080321771571872870078813434577946142429631564667690729697774107808708870687236267446832549618274261128224185708773038439806058842938550284560921162782475337372771976973583080176826725810282424177898045752984841733857063052679012405988304785309826811290230925076203577519476191338118950061098092281187496387861680021637460090617956770188397741183568319279425937253774510173369127446551889651688630269676171621589995066577223719363621219992532123644550128445446453153643812297709270621660627132505261180165263277492075411392730379715752586826676134500037972268377579701756913552443851005576031321276798736158331820556667639296608445855108499848534605263339939783436517602991365605037791084232782572265009081746528189778125045290169349176959643992562860410412046042026493199291406849679860868378294954191913068220489038998121218079271269191161877492000937762619146090075678758493145936107877611974827933862977391181870286578752691289235232768363298118564456018307934452828083264463148161486767954904445066619822867291589917909130609959442441654054636692445287417277014662203900652485206027568227946442651062439088913779891262008546866643138835874704847013269324716055598808222748037294043350034212234771696006601289383155934850385351637598626240184181347660536993997100255660403716299030108879928882342331437118723066594504392231707111220908006110834630989547206491033161690845548027996818692163596413167100880121502789570240808841280596340428144165413947831717457300579235996697118339761621091899011890527986943928855718240763259026992719643156313536952528652493966104700771021967560902280782232684355287285532490320543851831527359016352475000893681960242418861237567375261073298156666618604974090226741781262287464455356808840025578709025930284969504360957633045834574914673475588012334456016023128662898191015859795491455504603716803995146362938938077133284850233919742282742553787702796881067310839731491423510046841307857274518858239481345196893050744850112510057796514399276022849772000403969336527639842294457386185775825308607696464364821027894601991097216780466142671523955703268866791887850160322032084924118891481431673149455812902899312745780230586907338238415365564444933056835577510270311211615775548837146391823406077895886189675958818103050132858895871771548958670233568390327692089581445030445035003294809554561289952527782588778730329747505372257392454891400352225445999447971869860237490848246152090744577998334326206327138383828101545840527337770233312707306196462305702837949804803730367253491389766552016760758167988949065788394877288781522691075349578664094780481749747743937635170886281618281525013675738726176393978790945848539782495874094125846925109018538374362)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [9342826219841211976901673570597065670287024061928942526549,51428025511265095496916471247283515664163112990935416980562081,19878920632903120814773491862266181,139218959507960259570156761310643958078667465613651,16771494441076248891894797444135306027087880561,137392082461296630922402155268863124557561569698162,162848117824742365714624434340365787545,1260207930419358013457970050152913209568672271876186531,10928552191759775559296191320962170885067727275,19064558185023738272131056817231745745986711673712947330424005049075712503356947358169,1334051781220675727453148354556864784687599,3302952228906085163481427359872449572629853442785611821955625947914747,516737648822437191328459594026646253575011985187688719861951652351]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 40365915037248056488330083281135731027713566334607828021188391211987437919308175082382079053866213563015602219108306679782372221480823171830720007320976357210811319420795500886520338406261734503594219937523290353144019605190317372474361383637109913181485233437098650997669384605265278144911312506792558049896101041414543101088858089548727318119836537081016933644728413814822509417147944928849325765411028210555059308508997720123196575521891466946153834678413560269386594650300466753343573492779351751681067412444951137492235609613198671518962476901477985331935840156516637885494907025160225539532738805629940508184193679245189528948760866278178940632951318262303379410628483801579614437634597309362125946417529488443466487462653019106639221496341865651770331667947068035219550383649287508312176765199187595941127506822937654944076328427528430766605686249139917903006145821558501383992517949924827428563159564036694306265075866820674837938909583400472102199258417649656684799469479023690448312710102695932497953327541860516834586088187653728158359688299797362249445070134840804795284889103277775401239996584053693794255372441230333572618575518601406134617447899700015238862167356268339821583180205196545417372852962567771634123264933810545376546320391378324508523251510534012662349854898740895539329644189082018614892082754703001714909875996770251823365047353298265744593812711294056165742557591991310944708113772903741620875389292611366997070363096685781072837203866843561525389276313064926138790330043998769039421448942560216338403571264479990071935181040893757612359685405697097570091634568730200666972631608868215754904822453646944295526526626884229144239793681500299435065233809424858505121524118431253361453145000449734086166950341011704401148622354403499359003981769598640063509654332390780557546210406373583542786752609049904959352734067788778982746363289064450754359107111949716053809775829291785033369878300596930029099934545903411713434243562669599802844067381119498747496786743507378254641022373264654190600494173367600973111582579010965075951911011509724708121038798964194933767250050836462396905058591238037372707511294197630355990594655218015366608411819668320266002216587743658137043905201191193990989423019218559402737270298629452730009638221942504801942670653361960506385833745763961418114082221158211604512505105951733257582587598217989747570083084631493868006582906201488722024685093239921408162454909810899925251184452493117337663311334354283683334056888500701830665326820382006624728042824915091361596234983140817552409613968457896615001627728109935535048844085117927089033594983282586390996357756804801792047424625113900731577547082292964578532167865267622416054703208977093576050131970029441961583535265406996958778828451409255394554261880381209284031740927799046758871433341872048)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [733402722753496345862479819756711441991090808460599867,89526699554870159407040993622645439691778420040254,625354811653166889497057101720383369934506393825513670147227181633,296213982043239922074608195,2426626053821181740084654433104,766337297132499328584761319997621961694641886493369173,89526699554899407859574971539273327593809276986200,49217823578494092022294503134575329915713564515005401555985249,1393954771863937306192054685680561054311267,626986454162958018808972555738836962029828963060635157683624403825,10928552191756611305327613455695358905490858868,89526699554899404451793408210632912593703777821559,27057784669076900091372091254678680584126154350667226690454626467557892989,89526699554870159407031086474668091942970577576849,6008035104796642098009762157750447993537881782259683353506,1260207930419358043367628483547302435229940856607400874,11419315593428899337932270130789797779417523123,1334051781220289467191301031549279191884724,296214868171546583958512565,9342826219841211976898350257228591657099002499109076526024,1140481716289210446399211204175397707680361846338905059,3138931044100571791392677080442928015234247689172998349811,16949900402664493877034337778684192186317595641,1694985030325401143574203210964092572363321801173708342624632686028093684287476117700447331327]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1676660926198159183601987130663072298074224474190512131208433722324544070101650013431925673498269372909717729778604652509400259305562746719086687456976671060742904610336858462417844193086140429074781424364327293398356152001404716695156073546865750840076924270145507179262271168225939080715317249011147253154650113234593474091929692381923304242962947891964102356445384953722466982253538751193976098488580005368090797315547121503166819339086290245001626709522113336840749602931584236278956741751638040516960455994829732534584352377192901441839310830454599843489098715097504093255333821767588138837299891863427944514856861573044000075066101759054952706440858664826996841814112227013136984866932322065590683968312321382851098048463283359095511585951206299695198169038189685951968792726121286913738625512297120157180409602497728137202817002712493190060320689113669606768657686907273212953604632816022728929592043517210411817194842494025694920179703920472340064931495869986055169501967326531922566035291447748441306920575588947691126503889715876066161441306031497438605589875982464408929769000951030185347834635941598592121191995292448780847122284729232716530883517893339243784597952577407299285564591035694360047760843125234268293460483342347215024717936255740912771639111432580461863537702800511310748070647503413280915740092620580664667074468767557416790067358292770707302390551210485221032110777855932491158899097253042669000619918135746975968455192164480546887746226542132243250711301894879240138024464867832096913076362440342312803990377799645833969117818717881317545927801080238255323304958325731196158640311410451949584391967733539317113936419398244650517522005462857677601532843436095881689019484545420971670018607463063129885274469733502031741581701284967549744692057367968240636718520233955340614672672605541980601617155683017070897980116755422783001747652116612692330468918438598023508677125462924580813778933030444104641530149717581624093880611090765761545536372358778135059537822397141192495706756417176339137718589956902393786111608120312669963186584666619231119533569354016560151452801892017651641788270592057550891827639688429818293696112085962720154174706454816715582691844688376215526625124423404887608792525194034769986958012728679612901710408542140296045442794039525820931961210104415001043673057057791397567871900099104054401824996426372408204550677530166317297390938808081272619849983687087691177740424759772802562385091328644892820635908764867926371753804112070652155258674129597918466830929399073370114111847542945712432034037799080809891946633481084387261809237075682955399497172781012404757909615960158283343959434186004995808757913056141562188362752061132677668558326498966485983253944554295464492462930237000322669661992395827686964912660624140181481372029418138815489654814014776612307993322613)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1140481716289210446399211204175397264940489678800217182,9342826219841211976902338184604861648095019135489394238584,18421749585767515004375694594329187668499031161,296213982043090388493231226,628631958720279202195265123730440260052439893775125991743655666816,9342826219841211976902338185129751851972219088102222619793,14006202036458451622344360113500946663946183827,14006202036458451622344360113500946659650692245,7626431214071416455537001424560968542232651290686773978270,626986454162957996153065553058149894203388439212409998516272686249,6008035104796642065305434683446980132495813921545040880811,1143474871642464135575286702584807479548200449088349357,89526699587579803956161349861845912955766097011892,11419315593428899912413823301262725479485072568,733402722753496349190093564176459286215607237286487229,9220226576571940868233005808781594263132135991779007587538,1125515939522942000516724341893489544773534571687765213,2047301567514259940578518480590801982907617,2535567194835038740928753788130,41525220035057160737724705965744146379089744258476187253523276001676289256,155295477518600191670397307767378777347514319398121,1361292315801578669967377922022446833788141,10928552191761723056885660826095139823067784432,296213982043103582632764673,296221064962414111569995089,10928552191756611315231137902859734748595414510,921134988644287470510956701167,75532365915310652385069996661401272402669843484329335548732918,42188542668181083389145640712520183410788669483365661479016082745086109175,280461023906284351807698615328982571966771503402481671259102163107354871326207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 85523270244112153333431870910632477902139854420888289180604137045124444335883137595823967697258167561999735487256081410461066420604046812806576690875505333555666595258902419661450388773721355431275934643759147496142842280297425125480470682567964037524029337138711194557537522651456481186202676110504939393975684362020244414483652326055387951731466298023534880201334056452557667071421831403970109444513649922352318351567935486905563742230238685041573188042326682743706327133219188373061904867985794892812824038986660611213959061131399829517361716263297328391304575578573190047389642160276416266545800360183540209263977590785987645898393235798732074396318272811508852589296350814535027261288832548596529049106516950813026803754714072129094017752344167737835343943395959924304782197879084161941258951970189532374751083900199282173898726904941180661764961028514131646356510553803931708180338838672275101023001389674304827031442421047658488588355076020010487863232526699327329199579717168770847436551177629957961147048911473805856142287689242680931803349217002444432567196718430005775131886131933225778421977807508562608419065825633900818390200801508523473111595138570010107500352193601802909852133668252498856317148673215816999897030169261954443486576685917371399958523490392101652835814573684736404512360066829200214823638727758808436410897361240297331591888764094361652823477280345367160300091330947006468336705339415032168971048021420323499577365661702920608126567361157140070460049048958425261150944140979756436496317024980827544572653912337854906639966065636455267812628410630985390042506848357106194541294440580157739156137826526696809654469613287941315961924379585591407980746811021513311165322639404261091342869827627803348306637657598845262459422457944575379706318655451313101166439855171462357744530746582810915903239207877007268362061039049752644337459262473719383232933275846517104109706121267569107215609551989434484375548792101465450486507255186697377154893737305124629366434902867484390168741524827275521512531772512107716573495306976100145929026660770070489611113945366326453404049333166569625059507525284294437013691921623790084920099677586286854881427105404919603271677662261149126377925873620380034944836134320329898774614539828711144889331647946935368875353584498041050024829084186994127760858946831376189148058357597031864203515711129611346050826522415476049974513655029693047790109732182803704243954127834769409304037658075263451655965637021237274483465756322285480024144427721814066939811852204966568294482150959855094413585987749717248003489343743990109639682970134562879516403370797644450471033691017486885901968069197478020364055554464642073607851657965644273350026624670175177641383893563767433793825913084434469019891778659882748387573854800052745952638942691138507828486126047787230687212792453349517038908)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10323623365995380846247692354951416372835064701537723246197,691161131898485031797153952667620147149252754783596959996323456638,5122906617062743158759891777293380566178957824560181259060726601836159,2178967920002462595029283006185,1334051781220289465982375320045232477366000,51428025505272207676218300925420115025988640452041624493156083,16816095931473310138177866223772944806891415420,162848117824742365714894740479572371451,1334051781220289459934793661933234251294718,2337443590205576576094140524543]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 26637013755660448875623759229965610837683750086427442917565047497866957685918221200427331345141391889417252047523251278732741307059361413619059135334560113490911435588195136322668858934052740878192850342236869453092751170158450841650454023596822443235931240495052585826697111247214936304813501207113875931526693472175548053369747621340756456973733349725677664494217795852829683578007277804393705673288022514018144604275694080801282770197997772709794437285001663912102632134688482822772768122523836796126367170618018414590979965196764180208829034327942160772934733822464539698386175605634959457950739310381182283161429246135723813975546433089470779825390760952493712608396353067389513525921711300053466844240031586361273659035401628741853366081327722457308635514096458197542674643157519643508622690377983233359047178095255637739614951149516662281263214026325625846090946988028500892721594996960298689942115689865573670127198682617947034254658956730029956982803191373552459052857702710956537361253352778309322355025987097363299253692483516000293354272111669646916766772589072563468646167513010920304187037329953705429219953623531735154259197743206938559087521987336029288838369069085642093005265163553915058934973517805898514695264054232353947076031504563995180459900119412213627740276234690137715680045978939817603349499332194652142040242568496169324732788146712740395554897236958916961769466872273799132129191807581806426859808687005372344155237789685525194309460670207273659712248134285693566552242384725717358883199716084860519629555572624374704170673475640806042360111623815478736659111803921513824897890568463019356382692855563103196482959990288577093920155156630378124807505819616255946930495349738516944613754302245651229268970044306948208503868455165958058586294894534160019192889957752618612168491364224909905421174969454653506839928560094625305080230098724025188744930521029013266642047731433687668079966918519021495270134714753656096317506011306971895387768645732256588762859609141277173792547231959602040565858808947198103001428068266534910977343483210118353375769600435044155790061233329621472878711333730203773287585540032674574751211856564047640609970438659046388268732628078775193725160746873445630135672298271589022416251558603022452431826988104566527152724926533694281172931576658359957450353867795332771703475730283098911004733302934869241325663660847184878300445022551296775072685839530671181830570656735933275486958534318327634152898964570486583811432349342545979205523899764500086891326356262220056976506073373416805798362113877955442711340882864380860648042917624395670888483250379028066936273217565079781792807294535148730798308957192510274736131692529400166366615555108250223596561998507326789674162821473213444373361578686445143044646471636533723354725869874119913852787543877628363557)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [75532365915310652384895752148359159837906354773691993003812877,93547033341369546459762622906671753910165928110184,9367346148495066198632748667574751335530593770828532541677,19878920632903120814806475868924349,19878643302902249687728731687971264,112546554626671281312939516744924638823663049206225,628631958769343030325780309824005634140367262416562558820796787161,625340950047061381608834452860714242052207216424609056777324653025,9367346148495066438232743076114864936052060541170581432805,340167534990605007111166450544200257386552311818867237299124569667390213384703]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 34459136243047971399380007183629773853865606073377300514040744483261911659712016079930659608378570289280861206907919386361201117571091766410083705785452123660510291800516238675337320582037384897636406726823379843415615336346363878649993112403208079598962867253217443604898734292077332429415536750980903071582901304145399914173005044508008694122698804297786286739065023011032035849116292052172019916482547921965600350826888089455995157306913511308489950988132946424676505920765016021453294728160347023138349080766346120032027089333148149211761124494469483014752309360627039398061071541168286738362628050962008274345976523666250074344230153399812037866789848766712875792189682486787324568788702705705030274277936976142291477250520058893167260885825666866133810286701394138492529089600785309685239354526134747999775307991356554876197349600628985597345175527503401760909166096308797274327928872784154542237501718556107040500902402307640211029784493195236060008011590246294760178662975352288319638221060728031263717300874620718595633581011578147191610639064085199236313777597811052190519676297653197606263257806947395964166299880301460812847445119631659780851732222572349206829209399892605891892594342134642791900610125244609332515124232697415411391801869383974731542892657846415463156884021961828686019928216932036640935013506788211797063854641270003113250132223818316835494890893253868437388669852978415894796142253394935523713738876861475096929811106743096105966969675866107596807807624904999977468974445701752543522145454611280008552709118080828305748415880132392546770029646579717964369139453204418631047991187244610311708470861150754030723105679344818857868511192929349162241274172704879686527851384458099463880629522479234902412662635572217360239379215098321846209408717967952477224269959257671424525271553208527513845436865326507631028901530530142104110879173360316009762575201497288134128975763926503243226822017535419509272655572911172813451362017607523173269904032655247775831875297498942487982743285523102959865692481797741914172557692645749449546910868749735683006532089672923499010814775453871366312263067702783622189781630002780889874432537469826462919029116615808847690046268789559868653368686036831864170345650256665239312491670906108672404655692699028705714088956533747385460593137427696852033966592776716633566108023597973467994149650853092007841275093120249248673199875714278321537364781026815773964755474138811539403400498983853031459197893768387880698741601216767311919257093269489019046072921358623558623055327886808301885589725900511921386902584196639237649119878650927587664350242759103000386072391964274811556845509221498808539336684462642697171932067003990700243141758928330690402784371294104301965178198538624061315904450528532798336166234282075883312)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [162848117824742366600500611993300560764,10928552191756611305327617587928172004038306721,89526699554870159407565940651644097850952818289650,11419342833961208363337415661130369384630512629,1361292308336770407660850209542894947888120,49217823578494091799238038525056289978446927079712443252534271]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 35704034682445562347701005451173121011581761584720194204363103422920509656453021563189349462885909287088583042760648776894329634579657387458997089575039426797560911492266022027754582924976752235029046861553086144508975499375554478136044430109643786903775938317500749311791636618219665994787585849817460459708180077695667885090605188096268740759887662424441896189001972409227956589190941062586907060281684102039786351970670946532114779010208332113342534462342194730033684446591596703924346447553152009199854720864541623460553351324267968566688732860041712816755621450961243321296155955689842991149816211760583326190933074647314528261588014030031083816685004107301750973212235325370387404265090104125197622027340893990489366487795566233039326938757114696355615191010609592472507497803441754228943527752168017821213068641153513700171461488369950910975559774145329961879618643133628091824738052673387141889377053711066156623196992261232729323270326074624668623651588350378952582887082985519331501751505161137758497027652494882335474307148434415120287240043715914546644832242092914424817471740207555424902076081351147568599023093976519962458067206990059933468986757374146081416860741027372335755652674041877581924221114270052392718543414383996344772838389752919951411594615159177873720440653539517013322746261836668357367784864856158208578775611881555135796453241300739057453392061112212437365640647288889471467146571118006397393437431065026424213870549220502261931102489374188677740615143040938607298924092551601026865391034160458809356972271927839015495409085040055258924505893564549360155986030587040785407666397775660923985965073717285471680160876559691621170758081807680399499983178165126800411268428469063452125653953381542700611762986735938368189412352589070655164297281581806238995202062506505894155621788924967667039673824877159799455971050390307676593965539536916488059463463667701168374071883598592611172139294914315732716292035860441054636177605944516851453495571588815679674654933759197411283027354805512175729433334585609367691084929335946727145216674688127932526570152385231196099686754895077561339671147004502188204700838234901400692746388213827667826854526326769135367656842052443170548620223085462776695687745570569887437616474699440670952022968570327390416145284776279054237185743476506139540674054055214435072550614142946800813975424251779696646673187313521461144924463355130085742472042764893956772865228555027339155265438063420783481113091026633841929321649009188648957619832789100349392312245332068051632409635186875900664780015688394216968622970002523758120192978293163467870787871078402183724799858539676106297075569839128895962257845138938206667351326205781648445614553436037184611361915498811711589890390540514030935143337707575010220)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [162848117824742366452926674810208709732,19878920632903120814806476674231469,19878920632903120922912672362196416,27057784659199854862773046809272527790560976374834267625348794856783670783]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1480927133962444637494899958395540707315253143027638569534470488311258208283360228875157034066739630997560181738860439247223649844887400938901931665500499424797598150216106405178589933008441993312630045145641666618799203854395943117732486400093445982088894537694758749744284527565462058628882387341924948229725720472718877413301308048965856091878668354197560559809228067580957978658328975620565010946470668634371240479255341055219549291545219682252751381658447102861197409323014252539954738884394780377462316499021280214723366964574299635418366825415373215157701194048024876973925998067619034964155457316494321729054540665965780011268847001133915825113143091962067219571397108502448876202991297049709679638140622649793406609711991113413757007266987405711522012143651025615716683777101490957995119901717000363005609658789565925647721879563949820026076454456469488045650837629301337704978766900934159562607245140373001317432730585150048506663267608499959462484700386967659154105930930853145599504038675840481084114799885950103639697042724947817426989047215403492196171380267755927265631482793465898841094969274295460370743194370698771944368993260909177081731569050073838197293064670432971011345810474786782882612389238371796915339675709399475683417378123730697339271690886667084145551501075850612679437020162190729319158486381522561224581121266254773657781164188172326321401800295498614538484758351327862202148470158807304838640651356691726348875532239385210521315765557317926553209311952661810870013737337928393177884099368625835798932568474128142531701291145584928728937367549421275850326285780851219111048836577864670386898345176383380087542240258622696452833092274977017512061618762733446606432513998792410377330696104220411605974222972283183090719014974962429046498514150674072747174251399942577740492909517832920183693070059500337239046293283388902543565243489038524827906566722698968566500355211427429786356098246428738891855102187823690449764237594065140297220449889206853419139399408084136842558644012615221046667395037790274705631575127905513145993086741724427606174796675066597903968191694044303173684738194239027412162471182063760286922890894360943930007109976258488108486409852482613033810212762302141385458257542886706336265114331077081812809370817503705731738880399061284707112170502761333224220764157673027828089414778766853684841804395445186596453580885370223968203160949389703128498327029443271124284223676287761662796570592631552211915334645640954869769379951136052547318515521728371136072775170026002921607303470731485817211443975920013083327575774768329687221122039419458737161204807757454429607846569743772586925926867657519281201188399652002236880363530767044023678758912760711973116413591594721809051378612013173880500825845064230173362420100507649860551552322873076)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2426626053821181740088680967720,2426626053821181753285236420364,19878920632903120814780088932036530,19878920632903120814700921678917582,19878920632903120814700921141817319,1334051781220725245055458071880770600497151]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 60212084586439828828207799086842926520815339592406787502663514497068708451073058120333849199071801074853911737335126025590977645498064541379411214837335767253211611095894823499868791284828445662208465586055937001639609397777658666381104792579270371609368103946493596043794364809209706345752308653034185370752350321358126155722372134912708715450611103564418885114169616613818060450321604254086610797542732804773712719643057055367977569538221626586593680476497891378551128946303361623569674796006920055390516883692843659508334565646600277338093465548562781961997234623473064491092792685868038667721597221605323571739984377095429051884145439566334340389739354782740984683424480318660162802491082606000398451097012265316821179468227220513551262917459047143659043181507365269178734395032194939912943753755164760696985083789015494844628267582361027286967918870084108421373073581174400808257675299699717069268984998799142577837585911242037601030590233579009363345283973465895826261549704216449003538855813561079157809510247500560026593629382269679281169112050722132332960386244870599295826494817696183508283059277676177785666648270655286508842131414305718166884791715861614436610673062134022672447292270486225579630880193153747591551097401879800695011831025601752233823820294898654859620402357492603216013785986788427974712938354092192481962753204966866472369159967216736340672303141359776088858677411315329355110076688217885632807160005375419255325805375860848938118359561761360807733720732536145271195389284827616581438582232689476681093205560558050377026248208974792328087023541979074433545183221383254934264257618384079204534956170389538087788366180308613134230798585869148392173239787924169632664935518278535861955157435494474198756520376726868876358992024709471434659939919416331662987383514664257258448773541211283149922491046779138567297460261259644200430915127882662695732211822731813065359937073362638010761366122378803025622873111787132853873173096393049374357755257980585336424402213657412976706472852301896021002417931881396192750622256878996416179056774001546387124171536139930242555118134697473904798189767289576746299874674829752333212183271392910624873899862421481413096880536255746763120923522051566929951983334179117343936985450323634592823373441287715802607293041510770887268880007458027943892311094391068383801498446453445886291123351185414396464176784509014364776267570130857144204355824381185690469602661328852109721459808053953314176183061424051898093259506400100049252951415597276073957663507279764155720402272664390323543732705840297707823523645710000061391758364155581721375083701749703940372017902235897537005181433579930173245528266503774016596086745218087899546824086668783916431435068650745763663303165968174111451109780436244140420290107889464104309185917326178441707599341559472219496849322384)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [296219000710593474130014576]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 369 s48 28672 (Replay.Compact.unpack 369 28672 1228897978796284212420222911486505015361775352863290935633367976462509425063058533401899286721433354719129807871310172064781787924071781549214119474609164318557444692657121466385274530062588840131902351694062597885121744329242549743992913699156300890996222284623323599482427501626265490866105886557762062011059168944726149271747808011137683991891204009315956660296455964350507560618844719328385991281797854181829679572229520519000932005981296074717227063840528425437626542003812297417407842852874947275710688468187590314935724456634751144110624436984115301670579602822070796412365227776203458759166035183483720260591316981420898802390158789844335738943086567668765482858664295197788241476779532866352438253772116021039498173223995319134212267486293739138828787241644508366580374679456280211780435415123073324192274366471780954597188092242814304728139532661788752253773707157407954476433960118572248813226155212267835845149858288947199604032320354129919733397806537446710126681112021793364568652165114599996448690788453937045913020693047249120340325806782889587410005025466498910347480937111278550034097260568790012292878266672014845523441281424875915869594278601509352427734485125572724132501614911179829460795231082741229669153646749514893012100112487231318896636170196800245696917414784839187150126607457445099141798792202345565603655238555496175666557500639708801349719868392884579246517644127342988427635394724414979964355599310830887653895311382269553671983830039300224132251466798473873085237832521767285526877205754456974882851697645559809785132839612613084964532807368916365256705500813371350234451358843291693544505995588064365009499002658267783016940627941842839810547801005646571722264523007956603604047982215868715416875707922075394112069297636302214343507861210399408060592258791887654159241915731468625052635074524598317586089480942110061298915650527040177431036307331576826722473922813701782534568746070141134339897014584950481846741202903546223053036837720756)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 56539106495802969778215472857689675407171142964718898746628638087795703808 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 29040
  rw [show get s49 29040 = 56539106495802969778215472857689675407171142964718898746628638087795703808 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit3 : assign z 122 = true := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (56539106495802969778215472857689675407171142964718898746628638087795703808 : Nat).testBit i → i=53 ∨ i=121 ∨ i=146 ∨ i=210 ∨ i=218 ∨ i=245 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (56539106495802969778215472857689675407171142964718898746628638087795703808 : Nat) < 2^k := lt_of_lt_of_le (show (56539106495802969778215472857689675407171142964718898746628638087795703808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (56539106495802969778215472857689675407171142964718898746628638087795703808 : Nat).testBit i.val → i.val=53 ∨ i.val=121 ∨ i.val=146 ∨ i.val=210 ∨ i.val=218 ∨ i.val=245 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
