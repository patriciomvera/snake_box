import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
def a0 : List Nat := [11006676994,41075380228,45370347525,45370609670,53960544263,53961068552,72572331331594,107756703354891,178125447532556,107760998453261,178129742630926,178134037598223,318896762949648,354081671974929,389266044063762,459634788241427,354081671909396,389266043998229,459634788175894,389270339096599,459639083274264,459643378241561,50583172648986,59379265671195,182524567982108,59379802542109,182525104853022,182526178594847,54981756096544,72574479077409,125351037210658,195719781388323,125351037145124,195719781322789,125353184759846,195721928937511,195728371388456,336491096739881,354083819720746,477229122031659,406860377788460,477229121966125,406862525403182,477231269580847,477237712031792,85771840229425,94567933251634,94568470122547,217713772433460,376077810765877,499223113076790,90170423676983,125355332702264,230908448968761,107763146592314,125355332636731,230908448903228,125357480251453,230912744001598,406864673345599,512417789612096,406866820894785,512419937161282,512422084644931,178140481818692,195732667863109,178140481753158,230917039886407,195734815412296,230919187501129,230921334984778,442057099481163,477242008506444,512426380595277,459649822396494,477242008440911,512426380529744,477244156055633,512428528144466,512430675628115,24430153812,28725579861,55572861014,58794086487,63089053784,58794152025,239718501879898,239714204815451,521223547293788,450852653797469,521227842523230,521223545458783,208928955142240,178142090596449,208928418009186,244112790098019,244117085327460,208928416174181,459651433074790,490437758652519,525622130741352,525626425970793,525622128906346,208932176760939,204533593116780,204533591281773,208931639627886,208931637792879,200133397287024,490441517404273,552014168559730,552014705430643,490440978436212,244120844341365,239722258862198,244120305373303,552018464051320,552019000922233,525629646016634,31947657339,33021399164,31410196605,31409672318,31408623743,33021464704,31946543233,31945494658,33020809347,33019236484,26577834117,26576785542,22281818247,3664450022650534889795930886280,67385397385,66311000202,67384742027,67383169164,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312835670164,257312834621589,257308539654294,279308438048919,266113761120408,266113760596121,266113759547546,279307900653723,279307900129436,279307899080861,261711419117726,261711418069151,261707123101856,543220759761058,543220758712483,279309511921828,274910926442661,279308974526630,279308974002343,279308972953768,560818852565161,556420268658858,556420268134571,556420267085996,560818315169965,560818314645678,560818313597103,552017925607600,552013630640305,398071263989943,3723878398533908750322635641017,402469310501055,3224898423075147971,4089534573802983624,5122896731179576151309774553199792575519740050678284413877978744295630,411265403523284,25151356602514042871755059865260245,3723878398533872721526152499415,2416692306525116194137069195480,2287973139692965937119448600799,2535602259293131206188419682528,24989840239634093041704590017990886,31583672463447323906279,25475914766627096899847910121705704,25476618070120846589228300695998702,113022570735,35568925878272918294771,421299991999875730985894114056278372704679270280566720515528003839,34388334222364423721219,245927382807899233248558364260268839178,75975725324,225978171193104351222588035008044044567,3070233960267881539989504987418,103893209371,71143887132,301051014280030654671950111,567357127332131,43491332391,38960820608334628917545,3603249178610241835,39551188449896945848621,39551188485081317937455,3675280382221521201,3675315566593610035,3675315569814835509,39846372388271364215095,39846372423455736303929,3711313577287061819,3711348761659150653,333675922930111125498958142,31288488529470415245631,336089347386791491111817536,336094069753274360757031233,336094070185619924984598850,26861305980577678692675,31583672463447323906372,31584104809011551473989,340930363327552033328271686,340930363831959589640278343,353014013965727887468335432,353021097515452191936155977,353021097659567380012011850,355432160788891122726408523,355439244338615427194229068,355439244482730615270084941,33945288085635041661262,33945288098829449793871,360275537912893099765469520,360275538129065881879253329,34535655966783267246418,120960507810132,129756600832341,116561923903830,116561923379543,129757137703256,120959970414937,120959969890650,129756063437147,129756062912860,47815762246051203027294,3819501138447864160,4107731514599575906,48110657954049469682020,48110946184425621393766,3855534333513404776,4143764709665116522,48701314078768254816621,191337842970990,200133935993199,186939257491824,191337304002929,408630210234900743977505138,226526510551411,235322603573620,222127925072245,235323140444534,226525971583351,427975384820241810414702968,508035851194745,503637265715578,508035312226683,4305826106662457725,3070233959382329738058779529599,113023684992,101212262785,3644649027093734715112788857220,295012141214655439283818885,114095001990,88860627335,128159419940173982030434697,3477198968454582666,106041807244,80270692749,128152926073697919178445199,128152926073697920520622480,104429883793,398962198239209832510427539,102821106069,691532202960220174630412454347890863542682,91546620316,664306290536714091588688754921885205434788,110876397989,113021522342,36749967911727208599976,102822351273,696982703330798934589699265315005591982507,19311171596153290128352630305919406,110339461551,102823268784,3793203041324257920268678074801,691536856232048342935885582100866900300212,35569376273417611514294,87048562582899218348249528,3070233959825051595829419381177,4341894499788001722,30992779772593399954107639445524923,115170054588,3793190947490656690368984846782,27747505066844585657975383476113855,58441194949686898069952,25151356648453666738968737533628865,46408119009614821452725243974273801693513428996562,309518217906306064357265876,3080135061992547499192058253783,273243506459279984385659352,110874169817,84567298522,33207904797208590684636,287752387290192794472387037,111947911646,107115024863,29045579300823467150449069700649440,4269913877743047137,374188999774176999474284675531371280894844624387871214,29045668442177702254745893687464431,82361852543539118446003226416039828318505995145984012345840124,30830530399284500837764649860338173,28883389355890008650011863533654527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 205030294938592537833819599654530995786841555202286298769571426836008075992379218912894685981995764071484714747839095416243173041665502034051096461664190742941979219685506401759276072579261315260859179304956812551461740140813729412950502165436021023681378905550822337702456663824686575416824616486791083632511889853816681509825105408547968858871032353748157502612629588272748466332536573124629959169675951007513410451780155466893591006966983040084335138313460575990899037513056008901760855507945943773120464821546543360794115376406369797836692908290870190326579892966510563396437521302206203413604406177754554071638092741573689119841180614554797551370163971129779871305587704242277745613270019014414511082769362642411963941683131902808615886699417722164014570708628496697215612541721701254643599885300993504497464939254118963307774934948998978021780771446867856120853605208432866497031660474446697567611805051663858264118901729622176963297964045054644522280033640908191632946143273107713518093903371026235087664156779425604561530637430986227457812115972629008072084481510862282241972666915048876614021095861326931655403472197365083196537693079615122075213388501377460728484620688445739144131008826741278065625934531522091394364943701930328266233611260268110097796906958898274090899416210552590518384027249215355169163032649605223978701695860389896265840322098392759034452174621513606526138763251053086020884669224219849021062095786170139214434096730876848102473876006470138110082418045154504183165585720339730605246152851713542204306033586315957623116727943327089479513510111557988868553346580288113286606829312380738261533688817683130557267176542849521292435919292126220247469687858136893514221480344451671508660245109596471689078528159460957684284921276970998094457970296028981944916094896897596170897344667413106965954111104030260126858871963066093253456838986700369150140350280305164718481565866791405778801227845091872327252448573590264519226170003873341925142894943518034147721494985578369617177898314601713151785447926666150599247888189970647836572345511757643364185498268853216649467916286371935790137478584757114296757039596314254974492882171843831340478798527321846329547397756334352200498335678949271247744956660117090772553920957829229026960921891600445913696502728394010136400714834195458320401873140766408478175159258174145949049830324679063887681806878471744246021846030860524034052103278623954922484014988509730447157482485619353667022719079709105458477620995731294730689075021004296915002042964413573875584788572488305947097304813322529889999890299435518918216595978607072819910448426240788148211172425443591343996580470120703617037786864163967884530396641645613353928440707325491949041126489827708748122742626132366822976288463522434546577309905294100650320118272360417404528419106237964213462492349782492855005934855680661705645800968084442978066769946120954371312415241638945254875847019560101086274778674011352735168807897785770462184926643311437498758060069266914861686347947529568643493974197634582420786221705888690485002827387001747955771347255174553373345871473367906355791856702826997744907202624959635117193031983555606997206119652318603173440674274137996668542941620079437138913623971815667852189674116883325746238644951284677070703233636070080766496074939866695423303636947886552930592868138714630548151964051609839359457934121405143062422005892544141704486075075806584945289266292479766991239697451676693935537914427769970175316642941302397712616635814597372870989430365709145275235707484745617616161403136875052631046633076793483920654198549605461194175729234229268479037066529103425702409358313978443737230408396992062182261066236761064016961827407198212895479583957022314051481560217850768277282220516218663698079962475672946496783892047750671703456155551477278346647384706962188962980494218826982145799404205129184168375542833030120789443051712769634354756445853721887986348255164907671195378940260065210502364818275550872933304996643230332487405083199848388655182072207063089818245839266001190914)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [150546087677538899263795344071179902791598500123149,82361852543539118446030449005393503395583065096555356515897893,124233304204928747009070997891654028650909222736451,149815024779071211435846041416216009612302814351948,170161711170590016205490883751681823314,27585225980556892053241351174525523,27585315141253940271372244104417876,112487010901,102822548054,37930991825216450237018,642530209001119204771914347996292357755483,4630248025539220060,102823137886,3793203040733890052310565655135,84415795587345972134682132478004564582,111950074479,102286004848,295012731618618159744029297,30506011840789780536677430304969330,2535573241236033231813224665715,102286266997,3773396000105323967912179667574,1350384668839728596578599640523438330647167,188766035016331081294621411345426944643,696982703330828670541331043375582245819015,287752387290192760381084297,4139814153767620153341457404554,4169524714710469279939036385931,3724022260706406862396331922066,81092076481532481588218929402447565459,295005647204097173703234197,1010230405321830141081739137690,114739163867353604158510205809103111799520512774817,227301668694507496554762914,3477185746129523363,3477185747471667877,3070233965875637697401241178790,85080734143412216745472401551610253996,24989077542822864908519858592715437,110873252526,10750260563047781441628968149718595423750820536,691532202473600847616202951691865775641274,110874038971,113021457085,20771574470294229302011635870470846,25475914766626949073676149126501056,2416724952245134696143978631874,10102976935376448183220028320195903705259300510370287227602,85080896392781895029846871741784101595,696982703249669319146011483929693956575965,3525793483219698923553518916318,3763604910925408868345193042655,3477198972749943520,30830530399284500837703066202313441,28883389355890008686047255474606818,2535573237251032055952574419689,3369077396250104554,2535592586410600569467410289388,3477185776999666413,3783443398825456104031044735726,295005647204097169408266991,112486945520,3724005335744968292979558847218,3837508939079095027,3109856503267827205040684045047,84567364345,2416716485631858346873209131770,30830530399284500837764638853993211,30830530399284500837729454481380092,25475914766627096899847914417197821,3477198975970775806,85080409585238428742427960376222749441,3070237594866759871129879515906,3545602941995052142389607207683,25475914766626949163754738743677701,60064508428173338612487,38223563444901229499144,4100212171067032228439365915401,25151406184192814905302504451314443,2614665982214546984629847986956,3070233965875691740596769231630,36601673306234560221968,19311131982071885530319834742985491,3119751561396466806824578519828,3477194560209851160,18554916987880809282425836801972385876824101661,3733781919733707576651456385822,696982703330828670541331331641142769619744,18555559510109817453162122857941545811464327981,10972658171874111911096998339177421021108933470,2436553755751270367225032512352,49419009533249379966798503210097353311787741033892050097476462,628658273262639974229857517856315390018942109853587057083682657148,11419206705730752361392077793995639194311725953,183036686430264762706573551820328333289607432520347945401796727183678587461769144513926042,49418004174263453527333737962768741132578645028171579013370808,1823238740054989305284630663588514391777592749155711078691526337346181811625956302,7009505214299671369997767756527176754957020199296445542465688298658634792478567941379175581698530007059436522,204912716627097976200243628930722382137286176391669346052149610006872024959476705736430591]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 439028681142239077700292144369456255019060103780344959421096837213785920011611369368293940313430290067522294325972503215264046932407984256379864800655059511426855108169840099115889712847874287015277735542445444765014908627524153449312658812375338814488887852658528411046989028105953160137668864317903402609480053835846709893184689888253766929207956301101427581945600054957364794266412604148717127710929481251072623799068979663465385350365833177729262183635384673397975742778069012729537187339190824079092810747172086800916192970643780544076334580830135758635478009220844926506108469843522436817357079296501438045458609261991300264986950214265770998649874950573562556471305120225690545013558455128639988350603245683274662662343536912929126239973677894359944165923765281344817633998271980305178834309873253677673776173779296710057379448295947385166381198581652423904054358364288680754507014811452084573184591953876130522532340676127137402308760366624677668055108949991326042147435196109786048515384568612483666554107740749093156142232803914010173504964689656469027402729034927406318211372947579478529973634143270203927420736907201278083091739464478898422483396956504826611636551856961579371501371807755740535377472869923618794128552189933898615193783388754049959796978620971103731224360513236523738038237167957601961398872883288926312055567289120457299622382183890892294186537011104729578505149520271054943167208659090778539687514762532789993994069407529186401471935480184848981197308668329577282993792255932498757350339591638542169473782485507531657029518317066715231091721070442349935953316968306265388977092412697987557479616510554730384144499227515281288203189934238672494098654584494381845443028526547937916752702009738161790752536677503148915781182770210606775588999735282379031135491814007492949733812995513224954280441314510298659172998315900755153033905598125442574074497937283672632552891841137677587238069752160227561032018653162515460310129795542073110559880013745662875571181278194975594117962621602654469403718145018970588787477426828104839212220866056654098328868535351181374191029923629988995305016366590468754403667546494437182530035380138880566503461090518749168032548120153696146199661022629715060005360908185351004144414143641884113878203562668251768992188350382356693088079382148637023273483706462344718179620483372612958845593061854950526282305628812199918781816930657261157099803725187667824754768463114556846755741900260127649793007023756150606444438219106469220122288796637534915993254583770720945415908089744731032845730933193001605896898894735608524940017706947077804129078483541079220691240230479518817204852661051405110911930721098031412311573592550830680488539294853081897731943467242752857833436923174928439408442666170579761224479170887177703244471537773450313519932868354511834600347883484070259261385984023354196847093639927422702370364424593653565167549241558369164456104288328270162152042727455950578103148775752262888817479386197943460438498495357246327385761881413640199907653960036663897354144851234014704565656213473029887099389)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [163513867845643280026636387312245511234,696982703330828670541331277584759812527429,4035504567581644102,168831915732862107413519435670656062794,57850538824968112936267,757360024484833009729158002197803578915186499994948941,30506011840789780536587258002904398,454574852247070194982982994,2238414431691880475979376301395,401540879591662911221191516567735014998540029770304189330571564414,15361049175139050155217818799064593363742883107963808311509603884004397105428414502301,268409573888082166668006814,4035695889584264607,1339490980800223727187166859861700653061562,757360024484833009729563858385566681033818156419159547,253892933046530587658666920029402666492,10054110712133239144682833643429840593269489586763335702015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 667380679967220371700517561306834298739836845584344389951494860035732656310615731366636859521264496101388321636735136060930326031894210959104968386641440714089257831010295021999457737533731976202956083608542909528713314075059998762635042010026902739738649591965770685424562290670499795739872083242597624380446722148797236897424518118212597756781756029229977618171533180875483428600680329373526477291678289925579030940455195185940714619146195226201347944947132680966440576007057310536214150668623785686388467679490272333556038116445667118763421989196450422708869075857840679577538805745780414072139329839882297526207843882551483918090338437893567918085384017586569887794164605059453047230063824637364035597551932991277654376643931924805165353345948141254993258281125967966855835146532706522889856177611414307547416412653303183217130559947982519892207091783268917349281541177482469307959010247761774318597142126492476882027486667862011021021151595981672083457886144883953283614715990464658882746954551354554977182731749518475685314412445170962548319241657115474386999287734860612539857271706335911673573049911528541624111721379942412834371518680092942893842140329020869192937854927621539798417621459758113196567361117105967040126025174151134867943098676987842999819185325208671405923061605787176103901904301638113849317265993276730190039886063789162307606618269223578583194317026424963544109356553288319950562036014005771421975326058577815170199146165206292615924914109054722458444393616001302903655428763826908782772361818141700077698302706524148497662958579903820290308433753420978249230321748852515430176686948848979869806055168968151413496711051300577236180831005932625121506246697409386880551035746813507404434717983291735158982894714930640574178675604085667968210528762208496874548837617900721528449204889422111474513715336707672619854522959513126211279019279147627523589235807154424329708641009225026621241629692615515623656893053499360420835087463794733277614409059796938413281493153824482450256055275167701157948651156637346259315437570899112599017987120668164358362954155515886090820443772957372357262178227683772021929900326443284451086888823844141946060324601233935437004004815792671106710481099194874590949724211920429981140241694000259349011199062048831919729056994928066757393737810353438590418517818263621437989743911116086518194483787502513136902787310828022324389444224042499980363601105059452311432311267532586670070943023652154261333239648991250448684631094756861728272909790364317570179444221532399316804063506826945022835612316353861675569849814470492872058465793149517334013242491208654316447120848739910062816369695308612464753195826300005563628013994038479917613057602753731253323261248976940767606860225364685499655295395527278088959954972)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5082371246750018094610379423494387005933845391920688167125771537585698,92451174863871217007953857690161569691795226793629,939964052963605136430976316860694142766222832213169827,30992789678531565876414271964288677,91720111649648079427928234857829978582990057805516,751371154633917066674480704264239991305895248152401641,11240942316230277449076103301617974602284275499,4161710929593571116,9318150636877451458326004807813109496064341855944027051828,153541006548290077878288619167313860406,10973224405721326509803093583754330665767049021,25401028503726087133738350727051595647469809310579444064631380469700007756,125340695192807886644001200621350443384747211146640481567485231044356828116676847993264127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5492618697743618505525914214522540630072675087037442868599661969469176964249686841726017508347225422469979301328839384628056191176338846944000296913148959667729657036036924403367947676285906870907623211742318840990502374598166753004883818860184856105849440226891154826656466681902373855069684897269144296911248494863298174947305740887818115849386826349715428937928739128456957117748911870884366565351753578196419085547496094495012335183650326508966768153842609306816530911594707051927230629927544931583216794227291648065082034994047332244448362445586910255409366194100261864911463388258982339435041095229473947218676808109201628800167227823652330580158904062032469293434071797347140849676472562844201506274872181062347738128321491453502078033965027531888738600052493814496696618511171866234783630715545845880194660703781987863902039833488740838030842301515310772141283620528203343357389379433332644966696558241957856542900450521411588667104004083719237920681678374481635614541231455478785250968544664740325427420838904971571190141571592136654567143412412040895297660301785185183186012460640651750944222240198444615165838444162616945865985319544386056134210857008304044029271074636847203670107549843777973639287719039741925054962275797000978881846510788852477291836966051006171998955136946130750535379778535859343316270197183337152002341729364698981125929332616637440529725303532324427895055266706963923936914372703148887663266157803991233277604733727253948225919206117971305536334854441900422346521907526900837072692681050528964318489483300194433788306945098653607489773298926110753565426739955852827426650197932826400434738457235330989342402263545527290539616095760584792479273497334134022071619697651289634171838649786831479085528639281656350121282422187648381675387137286536312458064667580827768542530668674171798723151358363616424634903372621825294058151957723178673380266046695444536907589125173806437391092043352347300088464251829522436650988557635338032069105999314413787140146307969797932529415847611833037438684827786308941211419779447602548693923202313638331996653200227400792127801560085349404314200697226456121228254674680075184619617533364025078214682524396206160728725699919050811185199875024834380520388833334397064257083448753851510143245529777832878854737418182344640250010162704670332008398736195722213137859773524017694053616114428469303631356639202408159079334827109690268178012256523553412696708664388227944291953820781345114963709645790873608401475538311571447632709352444944733000706926909316970629247438119245692051586676689295308929322161638559721840657642389001803593935559165708268137664937915469086520256877053522833451502164830445953319420049358182543354073336552242948722137167543555294069773664955635818744695307395288014684)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1383074377240433097830759264988183766702101,304684728561435145441515542,1372185341336703790170422766253609283885081,11196302691607431570792020856668698557493450873,114741705684033830130734413679283952974391093237882,7700185565362701071477117840137249236778696047355537823873,4522025275713296582,37044430935482940430536,3405128177592965321,109264279793,104432244978,110337497352,102821304585,85080896363065286210804340662056950031,2991065041759606170366187477281,36601799413621734381859,115708041508,3179184781248341435964895009062,4161728521779616039,11196302691607188181876777036623611190478018865,3070233959825105641224507431218,284086704983006175605200390763858452074259665361449026567344740140536925362508,11196302691606782325689013934504979535664421275,751371884537209387336262330113417605050678881696618927,25151356629110853625134670737807803,11196302691606782434649500860384710253522360824,1227285414945662205118893599407842338491451094980794879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 69863709426962713634223546510654997365186235727837445550280453094523413864948120573358093778827860293299832540284464441362900387995175513643967035397844930286916939220746434760212124224314452495854101633499031326320720907296050046587517722896800762507628849040270047715517634686554808226949657482631541433493384527161494216551927920999172495214387633322350347978344133225098915570357274842940157745594940057196676416649296884391823299693893726846785226235456876894623381673997412666509011733075654184873327245778265830269751904874590558727660591538132001909278634486095808223010399686332461047302766543571924044346256327008181581749758876091226316262238576453643154315848428964482580195783856407041313903165404927290948416279681265909574712187213368205801433395327094031767084826240165212257265983525172895932217244176063736433479598965040622731631852650337289716333456766484902226741893972266705822298135805360920708647748146352372932589388624546134459979963581977414333664537387257991904096820908331490985571064242907771963985968792940322022016475724432292892465765269395630720763725016453639042479472872698462110982466362773380322669929426018109576141871494770281244878465524764361089410555735590671824001710975917631335179363597437244809418118043002640734809457844877243058140100929735111581784096732268006304210877155835960567475281931574699977445721197677245842759864053728886792387866778584176048345311518822789299901995113648096960471971817650162714890402922566265157855023707290420346165532672138983488553283536821420868705279936346640229094947773763629287155965615944156791354681726683012339654202573678577751586678850783853581904742044826931909477813535331682949903029506469241494535703677881212096252500458592642543487221255456848384138900831182612186638587318976708810674401026626770420739758614502985066144302414156247418697273419791998906132765255612508280864986970855442927475341959327616005236039047020627544608911568445792719874407759715711094732860397355630029690621827131352765257406434514398510883690750742457170178644705426252445424735472110285222299465199951459149510213186138301253576718123598626279013142442726848953764378934813283686332041083662391797701223936789292173597000031258052514384756396063235283694950383268090753018408475749650232586738236391001170665150440873729809256059743819041521622533199246636298021674061716244639647660495742996908976298449943042949151228999374826494906776105798816699746586845560258769657817250550487727963890746701824998500660911561116365130786153162605483561685729524057051169841740260979191825970444028541025699943819489656603282052719654715410538105076245012055560949314024919879047185817530996684828186298969012642885893335595607437336830508010770194053572373104146456549111276699463703891713965740298611821846322800514506978052502733364)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1366736168409031045616334708801877384272400,2436495720376259463445486311954,297423793991242609477622291,297423793991225009503934996,1137490752073266630546230018446531274249560418306923037,2436545287220325404174139759134,3819169040028047903,848832104045092,1881896164924643589893055715883,866424290089674,4161710929593572043,297422907862856752688896718,11196302691605078424995971060933989748660673266,10304672454430535894237585413511924,2436545287220325404173333502709,11285516550138532476207384301512152533943360250,63079919992796474721823203810170675734704615344048158765652751,45278866881270556217480929056358590156785152813302579214560177046712392516,19797493857449671113258779257772871,295005647204103770776083307,295005647204066382545820524,2416692306524809878979703642990,116242881391,413071063215974894624563197613470179825932895633388275660925934468,2232337407897719323949993558984027379047307,718444254030882932948745075926472785101810319791692687,27168563129420716227740551680647713902127661863401861886159125204933450686,50621687325201198080533710013118995420897662645118853300263883,153192071360104890857959719864985013797713831498123397910490337383247802893080911496518607,228898022112936488779444008847356610571514876943653586088937889409692715097073,5651747312485411372025987453776356668389023823812448493007079659081185518989095256058939068926182780195740671]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1183930360012765746950636159530766021832416558237351838631594295447756658134918797729301695462520493743784352283989847768559211802282781868427199397310037718063612292432857078900418506458507293645717345655973260063086506259864441495461560729062679995299130626747738547253243057468996234667867776324966523443606973379301089296887081046148838377639768298819674376685915947023437280891271433642002223080576859156421695211617121128642152082465365153397560236599257429642626866184634245287905559483056039658661894775385932372645996148054102083740269696919295882298297084838357723657596616537405350484030012650616375288717545644351195544015714655464349333319116366986869130000385124305997562902497976786163109732538989030347632115586070959431437708795292577592936521397428483988743764010754673034573833909263354822141498976857272849472391340492545792853741543642184845026436778473232348697035045764257451478652432193839778981477933425595014469907574133921278601584350249989120502092344638549601194055564602161505794732312051595059276755901140120940790758664399477230381325051176200992760331829208591021378639826740745538607249885112011196224027008341423168901483073696055389975560184274418397721027771220209200402372953029305707183170766633282361288138578306401912895534526854276473276559075093321803105477426066036070706388100579294801704791228550170580549147044047599963540886229910868143851061252807680665567044980970289210789800669589856830736041399842239609986124301510629851152914297754053844205870234113723465018104601590984152442679055214212576343333535832478593037490770197457549495596211099012034133001757907788491727375589108572162690924027039310738913500233375708305159994814455848149214693049502542813310002752242963565413021857803083415909899699499194555248145521048245346882298631909255612241041443732634537886844200985156642481072767839931168611360326634275141605338776222525625054319334685494267306740801564387983705905257899272867440389547441606022588658662160918588523331839109708854518863510800389005960963448105946259037001322419728263421963611056093484802642519073503521115863479508161857541584202243584283812714458281980716490558556523147211610229960391236146871636701586965971791538613296072001985024393225088909736378097734305874761295148968569163187798195378111067656917924633062973602912161631338365804724158298283486415046872491249058227726645289690870249689622135442359400293458702425267636987489758761599214627230876841888016990872015786301541138476844073604789405751123306128098507068014953257026829537603103714753367585941451931156144912486826465118305961143242842645572914213142598606912892841073301457337971979846964193538582669038797845525648394512003239140958052451015828376394904830056125209618674573153770236243156066061166260159209481125380176744045645702301427984352)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3109852876785516261938224766164,4558137662456601908,25962752079892577412450068075027863,1366736168408823049926265998649166791089560,376077810212286,2505894116200840255796309630400,1128511288377678573311281719404778079365409584639811027,91720201037767738515572198891531070348189517651429,27167835118709635563561122794470857126801459011522765678478235989871861239,1227283586819773772485719560018506548488665627746311679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2176678046619139754699248809666113757639723014247892806260142769047702758000333959313688029818683131698972973288655592149289781525141502461101191593103347653631794417509303753926981769311506422029910325907932258521315607780290224271954536186747262128648720214028836968745813295260380006818856191589447820204794306892320857927704311178916128902366861187379273739422673145791134251526695005321015623114309364009834004875804374991666032754218404314730129615811451571631480400987991712540252167265465172760043604499609542608505647830911400950961681305645767023783858261358202134066132308062633908885891737774644898748783980267273997992643575196446511722621490340941253141336827024246210461125713311543866947282092452990736240323533675770623744669198103440863103871929515701125062830756802584900610747529550021178241256255327343711561001496556300015142865122717602491992419044653340375123248032250099460060447175150316461805378131656119873004009949401708651241159660874266680488909976292491469572347095420491138328041477386259822337740132483189868349593003118465076171852731225018697693695582878207668955719819313990350261847872397579624614161895205502134472880463669898531290308343436580642924819292783164939291526241188163217812661692853103746934447426295250976641469340045424210602256325054348037383645343995346276410402013324919954999169229884073661127255475771496236296285783147883333067334047529394342212770916132150118763164472955260330530340784721236899617649128517761821882570493778871402140812591254838222641495432736967532860885049901187366763250480984929306987141184209799728227395185776489995988295833525819157132354793133109932552278516122658948908971086214059697763890574841276216539766741771410062635391508770124029372611627949647254479897186056304952331867231881704896656202977430442682913325863178651458297194551880441385402739985491079563086222916350177796698126051324335885794714373863263970142230302765770604255180907278399195611475092796085610207257674473267401748112956114328687953549687297453647314290789521474557370190436284855304276428353384462731669373348874756695670969443371415719230300896776119906778891225221286769018643959192551879642448367238560722172153222617928715749024964443845610568064929006311005906913574944799156355352597295783091705177318376210436986005603422607133544248306605901359537745214496815910332115388113643561760573243885459072783574277720977894331591334592018732217317281199397444604899084211329213795122453245953435885311384785764127595542834045858097454233744566137181980506931309534666507255364320994627834098810545086951738308854347926512829631085562296832698414387366308109155264400366500523429585797884847621760497187876813239793579198954173604160140738385076511301054902921481801325519937437886983201110126857468658396)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [79197150770,299846663739398845755039354,313124479180596406437617277,62271742871950299058108189781223083846737282875797347672596096,4053725705950600833,7601558056544010830042012874763937397582885580304596672131,2535573237251032055952305593998,33208048929988852326066,309517775130387494726541119,3441152579250167673,13827670832345931437733634192648360555548188575,228897469204771529823324677535341952269141587677992343894380711970303082667952,166837911182717657461702392413228015606,19960178992908758046963369266323449,295010370147111160102133754,3179184781248341435960600043516,19960248367123705899054587876417535]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 31618891268258028815207883010708920493475734445738850048923140017166573708119945734967842953425633486147879538969929405020818167803484969167147593104457815755267404344332782657783670947635199446123242554502354182120174500004030425024157795089561280973202856036327182738555062425866835294958794751378389012859698019545298917886570720716527693043780076027368786380116260651521902657809809092874290526077915813574775946336658970825804978252516815958644802623263580338285554630962669210473841336273128091571082114143790755821229468148683851607214885307633055189811703680058819964462253974067130632803086416733754614751434606334391914150848771568384692927025021184646054110272575433240741509037497438722806493960983823417945534036629350348236208938781962216795907215652628006004012723655752084021651253422961958831535521948828997404370871593090861220251063943995052430545263775174592442474601716145319167060131758937951334224884717615400137007730227857462442823714152993888019847529624146950535824676313246595549235629397797136794881259958828601991079870597091184350012931882402162340925149222955687059505414133992721342384554409559964484277852651072208637036999977256874055234597237039082397461967235384542777247173239192629204501255705829228305038889076491850854884139225372374947540664494950122508323204890715007667318096788063792308779301999381659092277085650560073421609763894150760245851703809485317724771139669566661329449504983062523596175563586674123937352691001882155848904763219105209281052866098757302427238246863498777843976246961195074361609818614950338187630333985943499376440727071848210275219816289357235279134651862801800812482050633722494478542873965740974299501611224115089657818251620922292904818377361409155890193617501746999393801674013150595767349652279638629929924979595267741303530811944482746280338882398218153779203353650647660733943082487158286781938153286694002274667513140631102534385243547409142340650402855341906061186507893523439631484499385528941045599220720967960970914233829004215947176424349519808841485292330246580539582259939164146821207756371368234749491192845518036495801199662472368259426723839186282460994953135408170015310621453928697049765978033549447984763051534723622239419385701486464632115751244609432504765252549129283510463101780500508728602426447862153519238286576621121375137517836894684029809144266527386898964774931155424034213618929116210590607158975086253863596874988801088508000910385068065611784938550478250436593701637360438421879246394492484566073941629313485886136730545487382008311972994303959825112272846460515102100303462611041797921461136472445913506169228191849867447694499670421452832470086079012612683231300288285839200931709960699767540136471465329826870664892067318351769193839827548930954175482024335622094532750960175518198645942949636795404316)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [19960248367123705682864207402868737,25475914766627096899854511486967812,3545602941995052142376185438213,4594091676042731526,319173093982479522598756360,30507269711186178832010646824689680,374784861645812063100149777,4594091650541494291,2436545287663155348335030247447,57112416776864827711513,2535573237251068084749592993818,297422907862720413247053852,88860827677,19797810808792142836257160755453982,86178111521,25962752021863400147132925538181158,102284238887,5709671416650001301268791019521783254786416681,508035311673386,166837911271904953534625465333857034284,102284435501,4594091650541363247,25152713539559085437913798896754741,393664356032566,116243079223,25476934987603656580894705579696187,47856994942630209412315454837912674365,108189163582,25477232093217512236695176133124164,114097168453,18287661981031208285202238852541077901396058192,2466273989134865252411707170903,3783414369257986177419018444888,3783433726238289540885537300569,149812393067934484545755346517851862398563823558766,3783299521305122776650426032240,2535602259293131190792034721915,19959772941322316947979109538439295,1897364678282740450290322348504621671736256426641763249340186288775926958605639828,939944328311675563910648229450047211933729727422832792,466224338870425,3783299521305122741461758976155,3050387024349290319090063155356,18287661981695822283105577121369513093571715237,128285998612079783929757094664918704309,139584825702491341021781845503197473859386382164153,25476618072538994457226647624917190,3477198938120855751,2535602259293131100600671019209,28272909954657346972271771731161574899646124705563890484390209238146130137,4486009690011672794,33588789527185871495945218524881122,33589928442902789144187557320761571,27720729803698070764131353451573418110026652573003466908147404940542124263,162183016791570212783332246561816649960,42188219043496532716003475033504537404226901556419330208394812355620086003,297430878405752606573142260,505809443987701,2436525944407211570102243238141,309513495017335260598804736,295012731510465797989474561,1393962082699073473411617487997906635923714,421299992245116934854814935049461237437239411822399619953862287808,20771653708129330714904572409160132,421299590388000231392481694221402506286492187017581044939066089931,301051014280030657087873485,36749823792141086237135,19959772941316856369428932966687184,27586543309564863304951944952029652,1851306237437082236717974362591412412654042,30993433484724132335358417040024032,4486097662754628065,301056916103073189237760483,30993433484731068329155527873438186,3477198975971041771,128285998612079783930423636205862560251,42188434890920371219572770549385455846185891125766229526521983475796484607]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 233798265835688040104289002672329710894112770697442568804560972178476710971704655508756201932954012511023207548096812560481704630038824234236784087512402812150213137757816858026597952084312387978290016509773178068758565093492385926256807245638780578947557382812972389402823617896010537169935072239870052727099536697380593096523222956317673657112235513890027436162718034317945748294193225579903470280848789213162596337529433516035086952000155079985956844142491890705600368581286564781358776326889365344031880626533596521642401234943937792357452893747566111525133020875564862405103762087220823804748732001921693035518799334129584091851282578635736267364397225932361950186520550509577762969841379782960736334345686361826602054941488546278981605916398367821810573139468638236210729636926873643131726741607560757513758690062692168998334589869534947608589142678476100407922944214530407790053964738945339819071704737623285027322131271641901281090884077795272468193304556842993065172858986903982364192108701924526186284330054838838639687406346299581109723281661385956036225130202309749934975685700667103651124859923015484871504245872784578741313478235816223141256165723827993373084163105359971521402580899655170534668748891635434443264771212390094516773226676281626884430581211776639339082875743304175992990474727216167280822089033522657069069542345190021193974425842089352271371157394751444910225587200686259140753235491867267872047595505664610988449671508838776927085094729539425343378214960922599855760606591436739224030100693864806089778266423497045788674716713577543570703328803047227228039652200840136690989248568189385519606442009280674731831499844851689971173486746001391491680509656724183484474941928335273400442114098921049703465403380934447850953820526738539211409572166384256214086354228890787276713645961787122131475060660353881142333985787224906431811778786747899656711098310001024719461752947418453081899748239599036169012485348880588131662513606292524639458191784074571601818289659413879346983777017671952685701059175164271446934614197166215424745531257838008936354226993311745875796070855751809021650184017878316247500076420482290065042008697493949349514317444769121408792061727090165411092704858079396214101255279764426323231293212531496544710767958171563260843118209484140539912476846216349806584485768475684667523744883315481358202893924818578371702649145940604032746960824844043897449070209115630728731817164763974224801216289895185763619074632813832535825441078102903674955239504922650082865287199646337543203980381204891284870368260871457433764211941113571444574436283401070095130978260385240149796336037244609523524380258286834399337861822994265739078749730132924064028940233719905964573056364680533124249392202113642836419372742635729970746837777922055267461253127158319701850583358171270829498160013830901850418896635870176038297504231866958767580268708025318198342264906933333604854102224626799053995091668656951348361708567588943287010243465530240868424462471050933051064489913370084)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [6277853107273582091815496895026210984715590046094416323394,13827670832346499355112106696472461363037938499,1881891328335380997083059921734,229723062540940069832467273,1881891329073827317545064670027,585861495627245971991447001351942434140548108839459719449299297108,57273615195715970145935379074811159823669277368194008269089288954833671657814911275471958562952352448046458381311]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38156209634945506675340075971673252440889381184127881149343185497479238030943332201382928376876004872267706992885918633615218038947246872842911376279042167608386172241409116465471857798987467236192873299119424213710727887214732580294917941237773506387022896235504633167760074848800333766615434936286372471129457247598124387682634469352794676639777258637128824419764153896644524653765717209231183130761147022477965051038950454592271450733666858742905045504510358198363599616833736300577596550047944258850451407885990821223406565694179313583382116842925766750542805796825204167116024470906052553757873731539065912257764929019155369705826898686722385283876992131028072990785968036934464070816337382356019052762984881771230719018779757745875791302922641226314503282098476877680966403546810217442300274855894402648467706155447155778295395318818608034205731042461004695471953297817322667140503698051664893330713793879919210916043517805093083762514935865910888713240232912340507667716569213482422717979851414170271596154400144801213471788540736750522835018184295890894861406307521873173051075316384242261988958360046805238886991691284767333291856043938569099145744395741077852957707030906855566961964233278153636044766188919556015047128050579667126678014938880218564288829640569443107467091220195617077265271823047451891741394446264728847088972214257432511692253425464295415367570715397430502710854059005499995894092051879363211848212581842725012431162272009362965180836201042603596805255010387859027994828606647064410976391257136945115321414133811981663091565483256871657142174113099175522856953606247715854207055415584776098247257902115859094353633721935251306306967353781475576517632512559707378151149311937462560254464744137461165950514753036770912917522481864823046074570476566842661430521433074430883088385475878216813367312379670207664864843503318971575173555646231839455310758086340940327181932517731564359866000847805497843684525879855700137034333453964723924691423488195678160528143425249233556142880538834620476739213363173061944709493060308619511923880378348749066704974814361781340170223194069851434571607681836781660556980308602824340890435758742968534123075518000907893728185127653918503247401640594347765180597568280019223945911528655558241371981705899211025736425420981342496003434306699255390998232318930264170988888894373184559579625379635383550008380472844423777509308014451255761725982380083130670736093256409358829257023942729475184167554640274823201245727771416633132356192832378597238118049197109772489236022306834233680829649232561792850613705667868391746597283869764902622051541152397548388156633737944319647072406544120140365183572009718633068291770620740637037080345589711651359819956)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19797929669163011701876833786176530,559533422906281074343697044854603511355219476821824226552963834905,92816550284115577464521375151833908123367101605090,2535573237251068093537361274119,4521748180527129884,142242811982918921434752784390647948577,37340731898506879149347,3060328028448395935792596395302,6155232507165842799730588033727774011979778879483851220278,421299590388000233585135656190128566204108155069161506416279070115,9367379084530902144898506117572581316456088786032421447087,29856974723800339285940660092446129,139584825397561117332766095938199712906860937815479,9024255683240382517058891347349312962761341824216674837956,2535602259293131100622416815564,2846554266492970445,20771653708129330138457019615290831,4697649649855998079411711109957746657537835316163639301079513309052877600873702647293152908721739172635125239,6228798281996230486693386878165828507673244915344136185343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 31483919624946027982485187347710681024472011494133180521631919166914172404881869771659403642949764926866946006175178886367418114566461033208232610878244975069245646751342844514789923296715965641618397516585198555674781720006067808395663522040281829461565844505870409930415907674626697542186140069729488439052356977095688940205287128974562986881883898840317975084422307035444987375272188937350424795979390725195443234001261514463436789470718925336617590803755601881042103445167922019591836783062647368780688161045640570872130280155077553400865552755215869314482002405927484873334723171921253656752065491102937043651601223816581334815363677760401122543108933931410762331064974452797732373250877011386720655682976167001481389863285369503896061581193902904428059447459373148951981482158337052660811233244706022329808138013992175989259961532652196876407907065890071771005481212507901220161198945681805120259063314172905024993736800823043030375566197869649080010012535589544596164911663773756367172952442675197604536569313405373443519329883491673433123994495414532546032925277508362289364091407415532090447030642762937468136300942674469835239651849627732987573414415764342038882353782860726496474860123261296965768151483607932405931200688224454544336479192946778519180583176929420488011584482755076371573948641059341157705273651249987747480544462225456703150213147453973562152066171302932845052674297319079486305212520489989667707792446444415964911996345974923219832623298133350576447335045629718735496045051218822965423846694488024688974145291343108341962436434540160354452815590210394678385126629790376992038491658203984240970231716179469648745301997652676296346106951199833656899372301139227030319045785297884480707913935011111609535376358332601819702360696560870510445442688690113621419414064562533310913887446927203099729312792454156002469300604721184114437464104611108192013033562732663161289031881596490346963458484001049487861544466071645155104968452629098440708000546759137984319508104590582717535317814951039207332885239001006119016537088660682720358969913986706048556316860183289001102193127315018018072552562643135768930192676053109619043778473589624749558255332461211448902608921865037608728424480044900263123465933262471949831240283592868853259967757141710612182026655325617078593917122280698120036083369530306354449597472931944903510150418941956569051253759667156944542462308040965479121684664651230051872955747548234309923961992249719217339449122671450576455059883266119486128859129229962263433955849005538930306117130580631308292563952693782628741559148070353745971917567114143063123037482325280756960466055214876178877560810680876076863460732110462978696472677558633435972283574267553024599795033017284834110613082497058998217644618003498858270627344538242423193724)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1372185341336703790164223543057432074954388,241813648722548677512275605,17039108809365186159481515733266382246112175773,516750702839858258483864378904565744916475013093547974044685084321,345594737020418134105165521911799651151182207977001357262502665744001441113893,92816550284115577464521375151981482075956778018632,84413118002228051727808036518541371214,6228813249965873681021119919792018224421426183820176435191,7761356311791987652208357748317771480429930492,128617853691191256988787804426526228029441691199487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 550183479738926914707330711582556154152858887092431999445753447761029850986054126965470527121934637674391193485329308484892755750842653438868884422323473049462750757365767738971459093879381406303724757406723240462858229029939165928859089044949924786810384237831123344335688127799291486668640793591766089490455713029951408153475849100281779354331914957167539487254642892755190617644537067641034000975665900542441877005372309695953631691608259920487802042762494405150866130789460442829302143884245283720810432173524665517093318277558154576812948368804077375102407464711187902863167258666874770144923707002253163388965296681572340843833944562503322768671512115632260001273679240063496947604512793552716943979989902746730262314227681265467681517987347220908587415508245459519154937955534145181664855425571653751851741579926990448651283031446216753871819699790790511587100913109111669782867078930847758954943892505906794749309870425789264816471287022301673674580042719285506927997508901057264195498302647884339627108695105139539705774698137321695153841790321466765804441886379649015973001908209639153773844858713880292415590180493512702519587993020688216209989466694918669615937528063838576915042654227092442337454558134071588578531109547125308228517189757801053578749562316976423156537168188083981090720352174304083957584997289972479626111492137401007943705777098409040667757645042347043623664615535221237074219163787926712375718964739047772647885275130904737535364468589060637901745371553936411557859652715518388457616886960117530838213808771428427606360547233067521304645380369761389888960557529607994265874244873217868229137192335377610870894304988683905388628649424470099378687712939958747755618664146248647050302713081823299497827452715850354996720441753066153330505131856700179869912467540205469146766989712194180523672973552874832361744118542936401857297053568688521720989032520351740341539439964208367196280212965593660891880008767770143936969331662863113935827859522752954218594085108103899270714391061181292042831546195926127385569780612146341146944394674460190694816552761296012900111184905000994043190777650712257382347295051948365416425945099439894908792064292337354615290118679629988006674451993664855560927204863817014529160822371130602041670986512909778754850526118699150230397645557776201433662452603314427093750258256751119703609504165294626771623160498996897924084484159496810014122229899258111079489910069776514437693137511181952152996839512303822666898207458282016125664907000804304381625381147754666518803156794270510366762370238328591312631970660590487417964178595548201150024240911562991134989119983463021039911515462153315402572716379956596419533632135608087112455527213288143400149307230185420948300403849554907494584217330812198653)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [605597105266858608697524811727680950918486768162269164183584418019,11330145298353952327212081927263700558699473234,8544983082802686662890174277213336136993746212875477353428024343000755111999552253682532830587256,84415876667405124492317482042158131604,90989093347262162948707849973649791823838400686491,297430878405763610013018524,297430878405763593099422109,19959772940112653781089461259184544,5581130259690570437731849778783204371918668906131325050590753582918064,127330170322959325554265794536097048601313879652708064122185584737785338584193577390614999,76740315620651385342243788478946318288611262728510966678956508,19960188887965410424516129058171362,7552904364146983457522066698006055738119214441270349310446,5581130259690570437731849511152483918068251146041049803934783688321522,5581130259690570437731849511152483918068251146041049857984577091840499,1306842482686674560739834924410255950457334,10053916131461853840027474870562191957135102186735114496508,1208810588607232444230182602038893687908863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 51161792624146859080107165280691377110910156483394629837197995251623270425197665959216558444411739995149231082570230864505516591571984477102848180865960026875468312480153825945792648940760711633151460421714444584945591653317036006539230854272507343469879860489770720296668827003425393194725696495557030328854713702059021477445572613300708133905593824129293906399858682412546451895807340398585869889179735834662811570141552099109592066519369242328219781059357358075227070469762453748182055287764908480547535332463171315274818086025255692096127318604772241506076840575809183382728662829575710956604319476310028877927234718416439537567465669908084309485468010017501309353750767701341803282222072671331357561633061164266123863830912337357377597964437124096907563677263477540071252947279177632516892174597408146469684367754109041737901942260659127462786339135811175996352821793577219856428751490610643655302769486285910911554007611213781785842705778930649545068259790604055935280489266417979880766933646130964872230793755553891943083472008795505715326608791837272379753851253969019983282948868600918166307205735216754868226700161945743946485752234650678998834981338504213270380189691261809966780470731499754731506155102545979675956157119413441579054560291501936920089411993022605728923946901385014459836691212667358942375813535591786421716762512303258852286950480140607947830361421901382263234820442380319108067691699400943783885058542857975629243390206873721937441970843209738091373510398904565322235267204211609708774778011595181360470761393459855557870404259263102000266685227946651084298782315104081102220572540960672992818674631464390642649919981444743184005570648886069037823470970674200636483533029844137547366021829249343730416407649422412958924359623148573028857326408680696290774958791659669090441478976201328091981499180844384451811513891515060528677437301075663779043789622149227885696053267712561446924547532210822005281748225380393334038501167906641824276329369125341660681279868190045054871792498350798062188453262075710491058607141012482256301593770306671564037614267364239927997823691402174562782588427093365110867383355575266206316901796484652750791285865611066940361816053739289188248151833775638006381519609230593623115522260725297360410305405066964355283868247212909159013669076852085172556231346190507288098750906740312420622540866531468317021306856957160831964222879791961366654106993957950139163403072531273147134303847415817599579117819110804529032099518356838642780573856228951462178794119527783853999875046611606481899478340004405867796887667768505805998719538865846472689599655111899816879348212983239330036556745347594330116437477491651352202801928094410156988336063481108235465072046973660323020772333539179909532602683367136)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [30830530399284500783604893213960748,13827801532682143024047942046662374452480256766,3179184782133857195900167727958,92816550284115577464521371524466153469120871836583,149817298970519370089840163769600815548550406908868,7596923102555318667406026764130428233820387057081610590509487634860677493791144144286472106327899755687357439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1936093794158550966124226591178349503989550455451883713116135494104371166625149135893008608827658261957343544825634459587038965132726084154021608057317302688161616194160258079076429217275287072749138341459372343422552312131108253102177014422130056437720316714324055367408366858433917597332422809504780188117247435137569001047270670689775394860715360049890641877320427762870280304235761325694754627566580728345039213780379597406062014276214079071608397220460150584268841466862599858927318583438165138305701572895606377987887090189077702931542092611985587832538437009500827135992531804252000600332876752731805125790596024759101887192161150146940191369853070446242690045467869752685551706134260813337925103362844143251331792814846241283389535875494551671538324965115761233744458939083623871182160686527571707649881460731971440965771802096024513754018387362268223520386557455369098109372589930761929222383344430761707985282387521165469651725434069854218814173580162812568842588899792999761620831386361144790823753235434938474470157850466816709676891600658474830592733098518063825648203373376287457034960812180922660153933018798404297589917289740725761658823163159292669403205777861021499503568841126177862704216253135596731161785360368555760217028447689670599247860354865627642907745487329954300938880113013664700359829300591900287638620509450508623903494031975771401984859794206700467523963498266770338852683465535492840883491039041678309216046839575480947619331829057505420887897862682780567204161197480406076118744895513283943660845115879683771595715127946547111497828225188256332074778995006437229564684186901068507624074506737551045970782181503965789041277298743007166201986740544023400160602287382361816284465241590489026672052583563574147896710248844693391811068792690497196998492206800806777576502797673138624386720010347079032009588654991518803958038179942944947387917172167052638521954422740103305829840063656846048750949893630250863813096419836919568986784801636387741348970758072567144316580170453326375616477835485505282314607385298144260326975404133011826608895804723921909707999539777699753893240240794031963482523760761741121745797685384200686795634487499484548737058257374553017232024686262889271873248071977820676016519257958231581275541881855984811772039903139725877578390345562557748874045269049848209647770394752014485926121449925932843935635117787934991526217683998986899098445268855324362014878626386846263767007196733563018442225721494132889744681428461699227198714020168706779118927596459637441270492415050440058691988305426041197003456668607617721619941949647214731209845938651484158045398374212438877045864398002741034174090177633044609253245146009708408692410909779663581548159793402647942925760)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3070293205454462146271476526110,253892933046530586921427729203942370337,8600633083084024581014113005087815,11330145298353952327212080746672079841288170575,297422907862856753225903191,10304583255039891482117840882281708,1022713420286344544942115380949782990003140077852520124488885523993502309445440539149608955172,3179184782133857213492353772837,696982703330798934585419080196373282270504,6228819238103546541489735196267822155909103118404954795396,393664356101509,28042365962455753665927,50021979260426796354915021662965329788984474164400538967322002,92085487140647908685834245978039489192729081458069,2416716485041508486718147177878,2416681425749963730719315996055,2416681425749963730699718372760,139944491445850604175865709458556928783376467897760,63581030906201957013452676970327085801409141452203,38182532481025285613370894341022900421043547891978975782227976886601506232295841055822040043835064854125489860026,8478221263227562476235505547947693139021462636502483385225439372750582038836316876975530432703984,119372026983582435978569354561623989652040778787680121087609744703035211357925236098379263]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7269428914152673104493037904060912421221468579297014624593161403566348700099989431910722795852770434564213731903341193292561076932835093176127636025314881773932605845802894433568905821620209882713205308360037269451878146159513453170376438463137797546572180042078634030128997056909417191621439333217861173011608968426585765710102278876631196669061347689772686149135901471650698392698831949770842589709620052276839895925465335443450764534085837792777196787792403676079471369931573058658110034616387358625344656239449648810525880146209636713703929998298335765536274171165179070251831866708767324287024761798475092359945070078647496035799325291784676912941570639984638446684225334483109708855853121183532651058196848263711650465613583822935750884933144427448866103641290355714633805614448543168168386407037030878249576145328081350020492892964561229631570962712080132732420904519046056482979239575600507208589582021856876438045083954940113000407474841330127503436234537167692882105634021589334840108534174103674299765983956720394570573911061677800967420288644952971972902266426003091787330399959939427468696778069766947807443519964934908732882088666256965912326227296349326233764050930238017729469149431427135022167366365510610023689288830801624243411970828143138335334644430378611457773524773712398848917673316429825533792098794015316579564560270777418991416651794238157175197376397590415371202400020280927298901431312036629091568926086684380205330156925699712414459038534850938242250768802033694194413113255217429915242811190578781084000313331685161076950437419459057418852958109408735754488678422320300443400624393481888677665948291575622811016278270632691103346103203814382913538785309572069392171099996068354235677883681947938897647451701006418194897085168161334391324333626963492697226633234312132724855590988596767834021520449142146661625459357829048067099946613923610564535397867644224281130193519688919472157668979664212113843885861775962122230505402092611948734299184109581041821433393676490506860276539385348635753621482440386809575309668379005930849998467985924169073396505318295432117499537569721161720235335385510134996299517295500254386016290100423238300668455542433520770447331372775232986051767184087383277998083040636696705929331556172632665144774145912885850531469393578532502042159437970988471544044887542109771831693794669784362097488303682846941129734887851025321227628985534582585414241395545018576148739149521319803213714633892597732525507721131246306941996168205722579008525916723572327151579302254661418286379531321752191950681332537948014894642453723207168467052959176781188872094617841952038960441387970094336424768048430530917222006415813993761644991461815390488038649731720659737530062761070345791458877652217863134325271348448486104432967762840061)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [92816550284115577464521371524613727421710548250216,25151356629110853607109273890434843,3138925056693471419845859107974511107034830766371102961440,760353179927474810589359035902256214124982860120502226,229802094942389501735447503973989105722692442882595404313681719755737881030651,14006125786620131890633581822594465313372844031]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17154131980352990469823784104124737275168598971514933085525238258361336374122201896181111253518286535791495409393653227748394617846689167228123842341275425949980271571396069482571880933267761336648572939038264563521769249926779602218812905906169484155128560462440977185685551059296463355494256009839875933552583407682095011962608567857776362022725414337156581801526565313194582394847018366590378839668168224287963762870931534328286151442441851895146028960814597911434501250905072588360853189300313092133087606612123015360300707459035408156176740961249818722584174590314890929684424043002994360243922047406837907730634635685089524620505596129876641575457734390763131089962123490828575843308727920724287281813589833129972740274139524781626927059189120090749079271635897758417230389295740242646333396333801342367807929419775102413186555379529907755066031584410144027248644720485451005441518295828292436919815763673842039144878050148142091926818641288163971583854823698826121830753488268267589349184425536043450265150108984907723030221694447190784203136671634651054888200440345636600692817230894303648727282345571521202064705477677146777074234054163236931110513657867431341601513565112474654952805842416771015041808313173743372111167455405275763208935375563846555733176298104981982904531760018997662839453919571487498434759171270771303550057869552847338485558511691977965194491147072665883281797890357322823333583888364716239997942620122392128219757896060409415282006946747515372242987715280155514251834626582624135991294548099668553114328977089124749657640888952813858186161951182517694378282566987862333111764252527811917401266336322733940356928739548183816802921808125644621733698288184571507513477192202806743774589185442697807059799782448598454881961299030836536472352650140999359670225473232697835022043141618199655368849169029328909775776367846483068600698787257108480660168580910384627421098317309099037477825587965344353353237708558022829350760393046415375505901434323407952282330460277617614287642717783863893721170402227295176044342913029033056221865668683733912804286857505402103708212864254935228228675460747404173308759949925893421357863401451557765115441794611843158321805556345833342559820370192585257432744598603958607793639488489289985722809012510896162326067841005474670053831592560354785370150971826194939571944272644396446592902480729614077788762000981036105653482772124672504212484560073879458962147039754433303510508303470855334092433931270434592969099234896615932563452768919435576847388429006997388477451306779703451144225415813694815859810779112481238897823938743000378682775251970523883927851639285652347111628884982004494129191111146220585805266893390234628519965206434928955900484)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696982703330719706422904815858779738321314,233964330687434276836663131419840524797,1383074377240472696192880572179534142943742,112484332031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2195828900188665944602345065259818418160490682910406700709998303566768495946517575530613449220111852483482052380196586058889750556397187504790578095914271516910636600738454284628452952595718580684569193667825586138561713222197189720655452194776705666979004252170657303829521132091454409580558606917098908964276697968547403391253948376503907110161233567951613722208697162607475648376189400164445893957506196738985760967885961639297926638659365927600471356715047051383208362664780790137694350121604894776245069762940455212087904301294786521394538225994960880487921776420880583088446463195532073303206434299125164931661618980124563353491984012750804952242066585003504046113198576414102269123923203169578664784802917711285331087473991508303356410521706828230006314941193042802529662114483896916279178537394274551294385484166067378483424628756088331503368470081463360970371215250078465450406966769846739102570595561261823466669307568896503958406527409991470261655935048863494926274875898016354098114765414134626306943190510229964281792016990510449624693454051547704495020972188310428939744955318092994317650084062657934537151626489966308046400275627214953401303775073157596257340705121921277959506214496052939563481831734674304439759378646525017753798828621277145249989487903272476445926768545327899336669519695406185102410218753696548527212679605624207036013765427351033338656904121742867839734688326638511387217340993241600642985034315121418659183046572485978743151301511061314620525418899944519160165421967950586771364022837822581891954397781836493309840749533228040394288467681356452604950374565239304101130839160396200556905897840531720652991095334333707781382418714235260818982847094757729208513909684542968953747916487328384340876781338775025185211907172081677703070320432241425330773893511338781520884356215528782376837628056404614965541485787046570464856060423911539686621131399627970087257535824059162754433058280904411684806015920280425653174883111402432517862028853336521284146634076721151289486261071585181074899980990054685667255852947959947023898077627308436014885790215465701604775829281530992695730262103666033356247156448332382187354014903929281333190685014772092642531254178096451863165030223381157663259970726864363804574285122525378888410570697959719996884481967069728935701727970963840581416401035845630699498657446178448438309488971507704127225031931239509777282569957325155827412021844389566455955930136567111768421402518754311392180335410234237540836311323312535770124499555758779546504321315799766395732321697925404427223925137776791660543449127571637899416597073048851760732188025320759294575634381794930360192866436682621828897218880808994769426700459230424998458076294728268408721648581312780535083628271345606492)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [265991427100934532141822467,3070196483124643542324197962244,20771653682738346421855246325658117,102284046854,115170390535,106041291272,108808341820198209905570314,459410703171527897864090124,459410703171552091414868494,459410703171527889273860624,3050406367162404153156858982930,71786506460144258936858119873542566420,20771653708129330138457019615293975,90988513440776709225038431227483903580208463786532,113023103525,225988962712706653615750856540246946350,12668217197626220155342313316212396410123203119,135204155827133928973630319557056680825087407501873,102285619765,2535573237251068091348810641975,2535602259293131190784246821432,20771653708129329976184471011897914,188757839922462660630694733586241303099,115168162365,3119720129029576518541408612927,3109854085711353904159242662464,696981372966661357008612306674601079779908,3387117599499919468162947461701,4594091680337703494,85080734004733911041550745017210810952,664302963572076130396118206641637491356233,41764725707538480771659,2436495720376259463444412576332,111947723341,567391755514446,108189102671,20365955965808710148269707974062672,2535602259293131225981238653521,14005918903577455218296457596034950816995390061,1388480343035991466508737271181790590448297,4575940928966800075,227993396415769957810919508089671267413569358808818266381203507978925329265358,16771489008522972374471191223388688261844841168,413070660868465624127908487094740393157847175526667128849707446997,110338683606,20771653708129331003238309365986007,3763624253295746788246847107800,3525934928721257513478408778457,29518267666326742807318,37045007536990451446552,170161387176995479577843656787973714806,3383874853834470392860942563341577470423137099033863096287972689851304,41525058270441247008957051916304947445534666939509489929567746725528908727,855679834516616199197017389700220516747269746412504094379213059845660721987212490031954334422208355415039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 28215368817480663054540627139149668284573512611644915434160598139097654973088640827982167468076164462287447208902125427875122746248130461926339110246990245919751494581485639473394593958134343205759406045485681783767504600139492556758718951212562822694371835077059028511993319062087182026530130461317305465136565442088828354855888166985468523781404720820561138347310071924088355162558917275698348976199039468069163404901480465440238416759463581205819473102512121564148956473241997024330989926958452555873047247787414808118737701846440510239157822073211515942995339775388220037771657687623185695640916083619156384422798398965067755476257852520028882657627340553657073480521288898811744339483845808335507651517945493288685867944349571524159522391245742303592353801257866378582359212548340433396503933999225532292521037502088614128701353666892286630084356205376050132903622984031407923158070756149774429846213753146767496207864287119310111781746083460350017853613808447161450389038407826402699139953610848051712806055677115122945689412449277359043867434764548050025191764872413330600924963067485354495242092481592560472538442331077997025740253766163520381873845104664135739144902892986449515203762440136105181814509192948699821271395021524294434193712604778422068499272062356787479698639358123152703280704815299886084613098570731510165569712647855133426822192557702733718066727764325214579396108596142221568387713501980441580171182898914217047175007302383499694496101565287945093251524932613684527374300590480000079073650442268031503341678548303348202709880829758681176375694181996468797963548987295692056351495471595044149645157368278229331260416228076782999278130158353114966189949973117605715693757853022535146609437365804880077095734014412981780019379975489892257108899116345916654364028634074595595450147123016730431632341256188925049483927969059023187323717467515507144737131435019519269714936072980990180974161484155226435786161130343414926013775159814415975062632776184320871031951151750748882544402183505280143555701153104540471482191118066497784940679131695519533287118696950560234587710791207725802937063102336277973802931795344644609392321590600188062662690722045094606109819199877705380815112744039431943027746554923810502821640581390734932471962932880685542594964630566069653691121508853078760970875799242638693619737125527174957563084648160134724977058760653328077900192135660698156545709557515199071427001844511166262044995446671107183704071666588223395429807430069784373405948842940266284994140013602456249516262286714162457103909167731137597523603907820962014822613920277002185066748246980996183917285713453751237390371876217359875598776353373361135112585113028533112838993092725299809021917467553392555383438627956945108932117428507722838227089436164507451814967519386884479183599665469419936480615233071130750367490518778637808715843291041311199675338108920162346619304480837053170359971858514942758106055749155670441079596546388422270648250925405)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6155232502050185552203045514864669036034739174182403617920,19064335873262304204212595888883614664558970461957683944445198983532929097690533246096,25476618036262660111165412687459473,413071665817768446953148986561137132187251418639906205187812799827,370924256541090925283150199999937068759127220839689815089516988166195366507870,2525695109101813856376252478816,20771653708129330138457019615196513,28272936919540528432450202766458577890445573898204665439480805551814653317,4053716906638194054,14050798091643780062464313153227076346393998748,20771574454575684727680251181413789,127329988175514074909218509239462262788860450477456624104768520024605089726747638567974374,28272963882779209647101075549012197482065195021627285123294589744978671093,687903668473815831016209760535965311302405382724844809949816468991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 331213517829077866946610337739516156712353569270469213596410433590664955419546816999897169489596697706825275413223503227258629034442403260462251390002021025018782270227971022596823137671745576853610079332713727520018288708906823189602852058412141825846499798368146410215761582124355567851785529992268617316967583294962364792698949910361280912709974643219263529367181814018810209642626107473316973677558614670269416615203960579978917511790964475286349481932088180414032470511144108167213618900922157027540817464004961923375244742719034147315568404995042068427257355196745753786020050724281527522453630499998235396792276120891015607272083293196288346505692935543168381440350184174914083012226513494775931339728712492940367595556723269053534922994379693096987280892896251761184591529606928365548384127339712959571343218183414728087778289232155592123724869871302260935569367900009769817117785631581484964800968068263988186389599132496948821014603819421396736036254586048512726722984291399817013419528746651462054880315451246096761109690044584984941590520800119651088911213858997191873670861738186706656312191453326437240076461719514451921571737640163406491328819813656563758697476149218159103773221962429323069852276379397218763863738224851035100241327182469198792550609704221576140378965036673245628287195310966347555359247720298940415813047807117095678488620211622854494990523699912049896739416308930704435592683492249541396993302367274014844882121461487038225931380610000040043027938442341548277915071853870452696934979145890117505411296486697869082155361557482930730431531928026557475296593418350239340363811244138301070447156788662119282695509900056611681452276932279326116714725266904351224484602523429956535443019993874937223522601910955335656944365897853278878644723609429790817162457815540677020032181848444963291522349343371548228100756269282260522888974532467738858958018564743364975834221437516209562390293433558874990621018535911416212907426348437878085387501486353535074418255562999276914220126854197316348560507716368069867191538574776111447190560521433424520332673640961343115075443339163719826169136356587051009858741017948000976494562407873267643669416562266439391096968956571342511732438721651078555422529154024478726609844546793474768951510773188423126309402306737707343342856817854229958693696946372251189126136126364567076868367756576184268907496146149307879997396808890556753603437492524430155951481167001316028804049591125484754041126573336518332242730765747640944563667558298624469886602964842897869450403078324055498374298243135954804595358558278288351718312738812066421803364644258596142109664845292550127246111158117832405343926782468872623339000826954488881056988426848106561411612264725764266493847420076657351693476591675392556)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1252323525821113308850080198654436314691218,84413118002231678505266880406065493733,28272936919540930780028338126814541335122909506546561737462532673862285056,33207742636835680073539,91720111698660036998606854748041038614115531536202,27585315141253940307407638193157963,2275978631354413439120265872666259140556620,3545741969645007531852361316173,3545749223199817133236352661330,11196302697590336834933163867342966349159118699,25962752021863695222973909487761261,3440877671008909170,85080896402660028639841881043818788725,25962752060549764298605005357627255,46773628239753619989043458146156486531266333030286,25962752060549764298616001279211407,57850286539813209782160,3179184781838709303914417502097,696981374102832854185859927442766586460052,3477194576313595797,3763571070005335471021156775837,3080149569840360739476366964640,16815791017862862224125478219018875915023857588,309520579395704286870812598,4558164037853525968,3188933404174858193,2416716485631804297076852832210,125627218636741555763764883692453640148,30830530399284500837729454212954069,295010370147111142920206294,4323734948028856279,3763571070004524796694849009624,3114405127674331008090423922700724794130872431336231974873,63664781582404998485151747566590603105669473013184995057039901266715928035838301171496959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 513612981683236795717323561446424424076692138420294266491041247269723047431985738096411968600901809940239182418850341347194952338130944201568841266803084367279464972211420720139729065635083181527142419895355877016377104652013264529527552766151282408105623547316515132895298462375756762537826850518542235038764980346218621880514675052980173129412260624179060722073306926114901124851845256836594937645211366421951146419136397874605365610786461559877558727727459238465481405629419586032166103847987834655296714938540811796636146701149511000111532413398178359783757746432233011815519968613051549080808354955522605510527619412681623515799202093371822951005713770747752365399392839304556473495691045112514207192889493892907794757913480247859930033230338952995074618058061786099838291180884110341740294839423216055469868785420417867836335266721061915942080618711598823079392109760402585487437463373272385204185501868012526881857886799680848243800434725389677615218449050750110405187266906815805531725165442858152332338483222321826782785712698693985632131285528304337580837946413262477467517252635576438897880282179418500053925440082823279332434406990106560307209858569035554611851062290928395557985227279424477081293193883769878993603792814313555547026536573632332773983900056448734426573493067427397845379795354337700085007732882489592483173985094783875863761372437967954726204879844478689555641793467180172665050045289678120983206057792002013492739543903934739668524560957197869516799781939398570362937208398763778414933450169982408694433432999711649008404928800432996804169541027507238747037597356793075441880720255794048213994903027366206457109458603616427455443805722420539759423872471335796471053320333077866093763819459930258399822719783420241576043430413299293257106545919463017322660138559927957689209688601375132872016328122534062567105914091213391743318206560970323063490678033429422786870854748828009054104561882679438456595079981552570779065416215868861596176947799748902448001028643380713321592438815706847790779274140698221141670020828169679813304950976158509884065937125697874660581260132286017316143368359891408241561571727816266648368352181608048775793016311054983360616917208670217984598935768145580408033588039184468916972322932813477500561258177454718759975983839625820312652324823929279094941440835199512102453262486328452877799610736955842192846954718317712983889830967803984346676243601006620359716978526896305158701960214635763283720197670369934500052445870903113953380704732337064359346772574699111174248216052024463328304521566852549893345241574815428312534845163495090532386023409089492396965273510622493656437334462401915739781096532394294889732882367916905615316626955485090570204655113100772036854896102728490075866951994576697648773945226108197825227505743447754282185577871042536636370202120502245971152784536882644291975711776294532041132625648576514177373181)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [42185199317174211061980800560624610937387169163604707438668506826762237959,2080011867345974157466462842796447872038923,85080896432399607639446655659763578893,8430699894967299388165083233594256495692462098,3387146614605051960194824255509,16950243347468194115653557255138048141103118360,19797810808792143845237226969118745,1099346371967148564908167903260,114741705656808581752764157055650083207239662286878,152007945772857442984475133914417482723233639610408,56965455423790133950505,9087004830548429895833728833828909,3783299521305176830842949810222,25962752021863695313052503131994159,3070273862641348312204681230384,25475964287855740921818967542937651,158196387578636864997517566537238755384,20771574470293639006201277164828729,30019224103154753232419264168441915,3109852876785534289526578067517,113023039551,696982703574168051256404607313320021735491,5709671416650163590299706490205537757142366281,237952014833262274298182202184164390988,25962752079892577412450065658689613,113022515278,3152887019799787599,16994077184107133940060226876098524341631662172,696982703574227486887171118535298458204254,696982703574187865551030903098822479788128,16815458861065705349108223685051515636670183533,19554471412359263558652876796737652,19554580369218378979874963997866101,696982703574168051256699809261694903007350,2535592580064073812629827598456,1366736169626312397146006229702076461922429,3070233963514508496958359451774,3763492480381408725488492263551,33207742581858219571329,1137515968105344382965258112406519603320772107127142530,25151356648454109460826506562877571,1099418915043443793822948604036,9006469462597277129992961671116935,2416720115655295435849331292297,25962128096456822802563098969946251,25475964356764069755843485191026828,35569520432581857261710,120899075936034176599931024,120899075990083970003450001,4594091676043065490,2535592586705838553247386482840,76533269004828565546979141405424748666883824349890957539817638,139584602390105143936909038490342911011485915232429,101554786866472840134736054,11463949768215664423838174825542092861820746007,16771527125465546796061804630503492087062477083,2416724951358573955940830984476,166835558225157411559621539869459724578,254557546984997085940683361704951363882,11196302712212574955285159174666144882188269942,11196302678314664825231826420737751321067567487,3333066162691520897,27304478138911654066563,3369077396246772100,30992789678531565876379086517942662,3369068598006266263,2232423153164523028374497887265485508819377,303475507503836738975021491,618761342420936514775911334808737343023908895611913795328875968952,102809362410457096800695833636070974459910468276149516567122616756667288353804145672421259446267427312,1047161334904340236557271107764849573922050951444713900584291523732947114357594457285015419391]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 11952054959564059851427853435711650696624721941890300392118543506585007064660765515089743311794792061188888380152976651255503318225896510587193536861000647868561794553292529583756061599686001145099720249857465816037442904374522229535571169383286189511263380888495355050622916720629297871952741616151612544211053693579961440028569060831746336289701988161935156868471472229826433844285738826748914255821981658061523029683020339644680378435157277500574799142912004578787138719167193951458636802427694528371102030909610303887253572517902028753208122460405701242267711230528221292797024051325210359693033474727213478517442148006446923636510146149629023066606034290706372239295700373193803843166935051395419959537429753719102349236543801433778155753429989339779402180182506004858001427546818753595165597448929284429685067700972133537787630980696944844341677095258546682791476345084423376381987701032585011876381785050905421968534465505942626136135846087187039549466750011194269674170085942102462369761600757666848339226755464606943052309075575462237662436009400881021555430362477798250105645368394615661668176484806181234544369969743538320653437635247916415575825935831685561456727411940396663923701825051151505124935511405010291780879992180117191367942605595499108987961830349882741709505289014305958210051283844615621576219294220871187523529364434092151622405012014027802533055063520742797886508539364573198992934348656712015190124778624682828829293064042540783907967422292037156260952272717865367461009939739919965804279756054241673819068586475082218271258883962068196262522540482850341669275140354313941057381597080735016061796547469806918109880355817749951981919525469714216132573737614592304166883794926788855697511021552521893718741096781750279840527221212231986002409926533147149918156439497808964893104148043530834649917385567586507674107815883478947299639282273694083742488621165321159038881177541911373524158376330144179890264280166717953829942824798639760358759698365757857365641983070463764461570219284980413892694104550762695948573449723643718065312737803446850948809234609756740450487657448064775472235682148227796500566636040072019631268938523286200342695416592302923549714145141692621092164263969388556650120911629480502444567541981812535457728900983952153856478295379494619506691225959368787086931156861129673189756645718996990591976504279558773783391416539828979621280782178393948472151026338281231253596997280193328478614048817944098689362107317926240618365335847577265139648179763154023363179578925510842205788116153391904047899330264858503605061209549130291310202669265732775861309947016401940688460967320423980745063297939837571612140805813837821050403431318735302300763482997418999745740844810761927425018214897337025049453740943647467678933456329605955649375956617751810270966604944367404703259770399486553179294048001700576493877294515070627813741785517629307523766133587727710120118991214140725352103728218643194007863277282992456578284750289695398775944605418931743059375293108)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [295005647204097173703244363,229802647783136496085103668837848567342608053302449521523400642371210133256875,463037332984372599205935831,2387020432536822460557791509212,2525669716936785051348640905950,229723062631012060769270497,2525689059749898885415436729059,2387020432536786422964679523044,10304702164988674333778257990630123,559785095598262838849893139228559049096801204408138487,166837911271904956338854878689682701082,303472260570588820533885723,309522055369566926027897628,303477131033490219975064349,309522055369540537748831006,309522645701392889223789343,303473146032329755440921376,309522055369566930323913505,309522055369566930322864930,303475507503836755081247523,303474622042095815880817444,303475507503836755082296101,303473146014304358592363302,303475507485811353939295015,303473146032329755439348520,303467536960929898562435881,303467536960793559120591658,168832321381054180446927914615681792811,2486071357322685578220997491500,20771673518796736163385305525402413,2535604677587492277819413379886,20771673518796736163385305525304111,170161549465982869734056174963562986288,303467536960929899099437873,20690543880382130346481811587906357,2486084656983738143638153182025,1355845140690974540594698501302446861040460,17038738568856073429723649620943569412069210963,1911606726310196729210108197716,1763032157536780691038927043416,303474621951891858582092634,309517775202462680950520667,309517479982376745077554012,3675253993133489003,85080896392779479539679114294409542508,6277823170601760645209607330547088672778678560923004681081,170161387127454905169625099045520030586,4341982467162585984,930964861716930720564104907504117656496488217524845448,6155232510088846074385749434146089777394814196244646116319,70000401261406309579159645003271468187554486843603120981506213459000635851631044856243522986336402431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2705279087267321174287067585671236577555204447651044240490869696416449912369254424477067935971457633032325079931154736657550171934803831648980632266010262560055605600950563554298938509660467099787137374128155264283977302090900017064964610589241299658290060051697831427245127343294110720365987044120467745134701320531032981573699948549266404165957864134820511407709335434737848966184871732460835851984824882879357212540850679698149078398073424427091071957930281922717879583026286336025713540464699116315641132860107140705019847485811574578572221268297503475969402120366316648449316805866928900476693984047747548941753857519295832029279497203675139090627702830552712921831303909541486820499901782580748267186101390178749458164668219118602554589377917562154391117550185095651196183192573636667586539154083382723293531104953620069719817012473229747351213413559949455459679931925574041947864978731371457202626309082805956187141118226743872715981120960947726672366411941720082764123979218297763355814920397928210928060920640741879324253453498262689807730179914141656707213131459664479890925303701455751495175359341899374487709623673359356954854081960845488077056557120902462554412507235138973076808600503423186587990162463694261721015917634685325605203303232508833698767971206376720207943705191049345024014408624193038511826387864051933665053577386370973951776924197806529314534386656889851870995891044531813317039958796608657019088301107247230058129079109651500890042056077231724210682205104140072017233592298499301852588096411027746330523877239533108995595325929067283761704165723095604195477297933944894150414789814949914694065547612652931234024695176937772911942240528901354482985926447812655953308374200627160164035657704741101279368444848503532370056776032905068404449422562864540960540815304285494623545843139288033952322618687052086528467653907760067408948448523883715079681923247266032419974367660314122111807277024149026932480847027823596206546300774798404341400537522363127789675724825234512701611063762980545289103934304432355715171862751256520359825026936043222080759598640464376590200159134342271759443852398269860757252506466404090895559716903882043285648556635033795507297599362913951588772324694850811773666195260490159961795818862905498870457863004597005799948580211995347954052627821640065650917125613872697513782056345736045740902965911308709323065019750716144888339542008810397351241922244417206380314565723207074672804248664499551698006006265105349996679704595392314139570620134121011625634135381288100392419908880204785628600087385767724003606334072697769862675890316871940674479012788935547753452592343742726911527112644836001894873027747336011393921016157867716884643030063394070329719549037338995958351518637212603714578379720074157553839119128709063888554211332282135828947836612256653101933482570394006379881802476449619805830962414284440875630860542727071537786172944226918437572890692670186424800514733974743720453228)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309520579431865049446628397,3723874771756449871246980299823,50423762709560739877744635079054975602062726716562341185010922,303475507485811354744601894,4161768112786193705,19798018802064361204399836962635056,113277127121055538793767369857340445254305074101559,295005647204103770776091960,2486084657426514046808982568249,303475507503825743856745786,2486064103029898140691167952188,33264419554140552963861178661977405,303475507503693801656106302,309518217924302857793486143,2416716485631858346867571637568,139584602651430037057456675275127313090682428538183,3783299521305122776637540646218,139582015476439524382179868482713238517459620773197,190087473903212539452397769756466953554,20365955965808710148269711195815258,1911606726310358863199840779611,3832778430461115785481084747101,1393963413225331649518575125519427051634017,1383074377483822015492135801371010528427362,303468423089304753520983396,303468423089304757815950694,303467537537476436126547304,2535604676849406111160065473900,3909388382436474222,3909566512446979440,3909388385120828787,3909460959330712949,2416681425306989451440641424760,3981663689977249146,3909566506004528507,3909460952888262013,3909557724138585470,3332927624226422145,3333000207026240899,3333035391398329733,3404862071351426440,3404848875600493963,3332927621542067598,2535604676849406111148790136211,3332804476239756692,3333035376365944214,3333035373681589656,227305210901750399536610713,3333000191993855387,3333000189309500829,2756530640375397791,295005647095979992025808288,295005056800169633320156577,303472260480490426820410786,309522055279433352237301155,303476392947519296515095972,309522055063260570123517349,2535567196016494986795332615592,310712679785004512639499693,37928667783088624909743,149813597041370567638409088542665610436594525355440,3981597725988634033,3405049010607504818,22433925260088940871092,2684330109825858999,3441027209422126521,4629977526081437116,4017487967631130047,4305718348078333378,4305718350764522949,4017487970315484616,4629977526082485707,309513052259448694551625164,309513052259448690256657869,309513052187373504032685518,393664356236751,3441027207812300242,3441027209423044051,551988661927381,3440890868369669592,3440890868370193882,3440877673156918749,3080783218087509471,229723652836803212342017504,285334240503047353600982497,2337477442784965238618590199270,39192739303,499217473879529,3080783218087443947,3080783214866218478,4233759721897999856,3008725622975839730,3008725635861003765,3008725635860741623,22433961288877906836985,22433961288886496771579,5122896731179576142326654471469619529235295820411656973975712995819005,295010370147111172987043326,309522055171360156930751999]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 12774998458144421937081441157792989940364700762686991832965420917328942947980280320874237480542050965737342971272380996524194056313562413827038287783297447947884099020441490688157477283217036059064408369133234602559586758782213687575290637131951372372358629665881292063992050754920767055423496221952222645078379953503132570597028902929117802634860437629187351802196401543765455363337563541413174242760359449490516487085800176210705980550200631844780318654494247164460869881020914255483465971013691380183355120338099493427197618133272635901100966034504471659993445549637492146254230643656439383940175583505932071028221717691778377395510416302522375505484415424864060496386559534843243666223178723276292899192423756443916045993711567073379954507622120622985756582729128834413043542673663823573432316657288154573861032409764712541737369470900655481625089493956299353528869425343138764441878220530885309187840749472161859560843211856096516827747068771897921901599295335279025360974556502910641811770869347013249477263580885533593112652857083155608932260596810056892101250591576205913719260378740573420335274529911256788691818861005869475737862941305101260806864243921295856074675631969512143014349909266613069782478334630320677198014374558623898436389331743259304497225720172543574207141026619330614262872316803245410957078073966903987131934585003897126093112018438533729490456936759206646474595522046771135640246729232791189522542821102691109255629979268378406488769664920761495260487617392663853782035839026754420295753662261092182782951352695330056332693529236710095241626741985371109662001632987940038230446234647365449886743164085102767738988379414293747048529362044233729925123023707718908679323522461117231019095824204208147008049271067699765876747978334512846874312997204241891851077134959104178079171093514937414580586257028592680797163548322216916626086526922324839724709623227289492050941030030361357224829511615150366582218772722336733039933483407540101107956730177624039024798206829372667534043312448161292683688568569118536363939319796695043037628434645440365490654637416720908461907450005256051793247005124520485149610122124659891027052257711240493197398856663922555826849722824539295886162379020800162768641002846880899145826915409569559902713946122179523503070579467354007323808340426643169978724074642911403203650561207946972569332297730809950173581341513636245312026104875388035697184998677183946328921360250145724057038083554586530428777514198238573496547882453315313159035395044881088986478537407613171072184612988786393927041562161050605633816563652992646040024841004432463794471679022954414563949953331704544977143718308998896592900371501819769186603996791983129196925133361395714465578063546973742514477635650228778300889064554051653076244806215082133848919805034535276330093988391880537076632464062842161811063998898832528038153476712283775981783539512723219701336584449773231724364248812138115314571768034295400025161688033842211784555005590400785735564447097810477043707907266135865802236328304537090130951383185429389487662385867326963034112864718063388741476279105005397132885975987406660820380181546831211748527552)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [303473146032318757099748864,268409573888082164520533505,268414002115584923433713154,309522055279468545199324675,309522055279468536609390084,4629964325499452935,4629964329795468810,3909460959331106316,3909566512447372814,2900529283440000529,3909388385120894484,3441027206738296342,3441027204590288409,3440890865148444188,3080589700819729950,3188689286016155169,3188794839132421668,3441027209422650919,3729294964137344553,3188794843964325420,4305718350762688045,287752387290181791840157230,287750321146750349220462127,287752387290181798282608176,229721881805248148834565681,287752387290172995747135026,4630226047117835827,4305687561752755766,4305958041613188664,309517332408529725697310265,288967806904016967266975292,309517775202445088764476989,309520136601859309996359230,309517479982482315373723199,24795432666130881691202,30845982844473566051908,223676071791196132978900551,281709233787411594732617290,303474621951962242090221131,194659490793035636012990030,3405128180814593615,3405110588628549200,2900654627765567058,2900637035579522644,3405075401034055253,3441165773926579798,2900458905568951897,3333052994590621274,2900529283439935069,2900529274313129568,2900659048629026401,2900637044170571363,2900654636356615781,3441156977833557606,3441156982128524903,3441165778221547112,3188794843964259946,3188920188289826412,3188867411731693166,3188867424616595056,3188920201175383666,3188867424617250420,3441139388331277941,4630221632965197430,4630212836872175223,3188867424616660600,29517979400753062624890,2792359320372526717,2900659047018479230,2900659049165962879,230923574609438721526709892,230923574609438719379226249,4197796888599215755,4197796888599608973,3909566506004594319,3909566512447045265,3621327334833536658,3693393751002726035,4197796886451732117,3693384928871464599,303473145924205964878888600,228505427822304281140051613,19311171596151813776082063695724192,34535385497884392079011,286549955228785302863789734,3711282790689390247,285334240503034159461449384,285334240394947768404557481,285334240503047360043433642,2535586532924921348221964861102,309520136673969680592420527,309520136673916904034287280,309519841453954130643533489,287759176700890805498822322,295012731618552189046374067,3675247370293919413,3675253993134014134,3675377153470545591,229720405633275511835410106,303468422981191974185025212,303473146032318744214847165,227304030166014491901705918,228505427822304283288059587,3441165780369030852,3404862069740027591,3404862071350640330,3404862067592543949,3404848875601018576,3404835679313477331,3404862069740551893,3404862071351164632,3404848873453010651,3332927624226488029,3333000207026634463,223676071791196135663320802,3333035391398723300,27303361114261061025512,4197832090420264681,4630177654647832298,3675377153470021355,262366420385347147490115310,262366420385347147490049777,3909460959330778867,3909335605878341366,3909460952888327928,310712679784986916157439741,4629964329794420479,4269685155697147649,4197618765568098052,4197618765568032519,4629946733313408778,4629977523935002381,4197618762883677968,265991427100947728428842769,3440890867295928083,230923574609438721527234328,3440890867296452379,3441027209422913308,3440868874915888927,230923574501343532229312292,3440890868370456358,3440877673156394793,4630120480041353002,3441156975148875563,3441156979443842860,3441027206737772334,551988664090416,552013628587825,551988125056819,552017921392436,552013626425141,552013628653366,552017923620663,3332804477581901624,2900637044169391930,2756530648965332796,3981454775249944382,3693261768534933312,3945494137751355202,3981393199377563460,3981454772028718919,4269828108046450504,3333000207026306890,3333035391398395724,3008628865952595791,3333000191993921361,3333035376366010194,499217473945427,3621331733416984404,499205662719830,4197601170697633625,4197796886451797850,4197796883767377756,4017421996933463903,4017692479478251361,4017564948745895778,4017692476793896804,4017692487533477734,4017666088514830184,4017630919443562345,4630212839019921258,310712679785004508343484271,4630212847609855856,4629973128036499315,2756535038958845813,2756535047548780407,2756535047549566841,4630212845462110074,3765460118317055868,30846685441210545356669,4197726519855038335,4197726519855431553,4197726517707620227,4197726517707554693,3044800624179494791,4630221647997583240,309512757039468324679860105,309513052259431098070613898,229723652944902799149252491,3711405951026446220,3711405951025921933,2720363305428270992,4017648513778925457,4305878894226128786,4269658764196855701,2612397857966014359,2612402256549461913,4269863273359622043,4269863276582682525,499223112531870,3333031001673383839,2486013321947007974538349068195,30506952683683298844723240940552101,25476301080086993326602535302840230,32026574447594496016296,19310735835213356224248912769662891,166837100104285914661407504112643719087,2486071347729567994364770336688,273242325795597270055010226,20771673512744137981787112181088180,139584825713379045344428935286294320668380351119287,2535604676848541420031610339258,552013628653499,303467536960769365300428736,30993413601521029469472809687662530,2535530924108700968303055028164,11196302697590336547681500823735469548745703367,32026574447600938794953,20771673512743252177695643003797452,32026574447600938467278,552013628653519,3451286244056493665287268780054348221722209710609560872873135319728082,25476598182064921902456563477430228,17039136031954539468106580362345307714554118102,30993413601521029469508000234356695,27586226269962689858565979924742105,233961733657476848923948129604219092955,413070660868465618281322020378693378711038749737715969943649009628,14050798091641102467433205600918076169614082013,22433925260088940871647,2535604676848541420035905896419,2535530923517522382047029379047,20365421133389889777907877992415209,2486013321947007939353976455149,2486013321947584587047953448943,29517817290944800505841,170161549416346775574411043364452319222,2486037495445525577917107159035,295005647204097173703245820,295005647204097173703245821,2525698738978848183781508792319]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 77252408180462799429234199136869672670868857699293760600903666934116959263763207621328715425063633788417385132757614198671437550700519012889859037984161538548229288043349928869608926771354489853413990640664941075487684539480379280679849772346200964393034162586172405692320701887575007771526114375626436634506124835511652342033154106338889725664647726752967284706824106415864177792786854311972860208464502094767743423941154034525863879935632199484846089803624927766451379923904205986386928299031487398083588950759944924239653207403954632371333154140712385066858462607405931341356241379883216947008287026895983030037398204887185803161697731262920969400475075500751236513143371826545537996027887401959426074925069536042748537962576646257721960842620267786085623012190842554367430165983022895192070708243058700348793865707556889289117216234582879573144055945638934066354735550609312118904218007295357794416539990074065277350152834434140004646198310754189310236904516798632210508280050338659179983307883456002659893955769155216322085784124232841915301768027017084385857212852702322712258195968638736562184725171048991371326924943415005522477448715349861297482790480651786283795627881899306070324929930213769227388263770299561749342410187064045838127655912568158210423358409579912268862892262937865112661707991864116931724735985199906635463945429451139445847804490840865328590740654825776398312405023247325574854153774167604522432459244180449656012643844519542825820344970296877539115270794137911397095050766650647197035213065145022797585596445524574737136652307789222685580655573649833596293110099996677972822103846388696858555302847408982272195896234618029341323598306627367062146757832389462515221348262415616350094110245926317231559594991214997832737370088690846236186158611510083412823154888757052214519705801935440348035658764626136549790783020089375552829026105744141672786425441759664493317322459692210894825839395452027880381351692843336465500217556867167239689283554281884726556180076162654139752518209270397362963017871671382032519647035679954570886924047588538595978081037681355069726739208757651586485386581573446759033589990341208704441834462489335064662359034338698252641848290462523737557791203905630500429045816179987679504736592786242194446803250953298032817641719529032855055177930121407898370127327801276267724253471780045643234775076444404815514578433667134800193567475044332253811006414611391030220437054116223323932005168117218153186309930240387889942473254560631946736829877030130186625127726041288996430742841611386739983309480986235108739174368530092052385523738940949837411094287364316230808920795980190435052884946824077913181852740430326866458089700124040972572354443248027894714834840259939335654100146568863348647215290853354503305387526384314239507468717849672539641917014422469611789484940354310132351521224135067350702317998209964451492306457243853028924744130138886634016840694022086807057714938313833111648024046013434827770445503697358350684067650537247571187332428023150324538301798244589434064511096958563363550909791831367286014167132452940395131539877332733580341157010097120809574239366465333661005464711633599687861538492184878287260678162551230679448986054337521385078899506950026783184329661404833259494614492099650974497410101497146581134904984180556856222236852856356343433034308405722688677939359322923562568733953841901142497691145066552479940153932211060356414067016465604487280541516342463743765846022986756792609640056451320111806150781513184491016609803395392396460459369163346949993097083244448174166686977656790467913636975758299811537364344299139117363784664702635607485254911558422933162594331603626725072900856667382011467493544696693729130563494969712387820210051087227847984295268493395623076172798)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2486078603940906916141583187972,1881896163742899047671037575176,1862084287411054504755952762892,303476392082713809184768014,2535523666421118062492677783570,303475507503693797092704275,19148892524370049631392208384966678,166833529924755367306990489536221102104,2486078608663273399011228401695,8430378667747825216819646632867127416550309920,18376625373795758843743072913312354685219160115,17607013427296508956954656413597751,139584602341079223306055699405809390397184492126265,2232423153164523018694530329587454086955067,3763566225299019015635474989116,1366736169139445433759970476241432874500158,29517817290953390506048,34387469458657462337602,237950715709142713034498805983782060100,81122975822927058014492321048814760254728399896653,2535588959633159713592530452558,229723061964424339798048847,1881896164923742905151954239571,20365955986356759048299343802220631,2486071347730018369722549223515,1862048015208382713494249029727,1763032157536474446264265850976,6277796211742201540322300211310819128395495582853535613025,170158952515266893959070879408716464229,930964861493596565605001497168629137781083881967730790,303475507395684377218465895,309520136673901510871498856,19797929663123696977594531801907307,113276769737390194680819037449463203127264531693677,295005647204066382545829998,29517817290953391620208,137392573159365415312520490496597586887562333536373,2416686261895387410302692638840,139584602243077901632775903117860538937358172504186,139581792447172245314398615415157402949422311948415,1393963412819089168845396097331715559669894,1366729523566551878294842190438590854709387,111949758604,138853851849133367565897740608724147403335067156622,13827828744636374450526563115664630884045766800,2416732204175910064960669368466,2416674169685243793875706200211,526612886515434710437598868329045621225538194465526058317272498326,30992789678531565786320299386192025,285330698169505725337714844,25151841972933319627368716083609760,25962752079892577376419072032882849,3723985993964872083059496468645,25237776137969133469863,4089589551531868329,2052664329748755115206653801986368585318578,138853851849133367565897740608724147403335871676597,19797256127016600017739258957021369,5575828793952338749215623386406777285230936250,115168231611,303473145924100395388059836,37045007536989914579133,4522095646605099198,25475320552990240451914939197472960,206049730578229280672846980363557880002,751371155035423023092587354095952188308820037868110019,267190907484909716280066244,309520136601788924071297221,3723878398533872699535383085255,2416686261895711805834903863497,343358694969481071651864781,19797493848987190646359270996197583,1682522858508058076506496829571085213810913,303472260480384858940195042,9342844179138974865776935504847621302645243100143654879467,91720111698660036998606852339192473346737549525272,710908392427417807889465508068899710422034690594632643423727403293,1822403708002953971267475030305,1822441183670110169463532765474,751371155035423036386327952544844056979451399042449701,27720702802613387945941354016491882043224601107498567971776045470813471071,166837911271904955453411163135249170785,91720111698664028414735860493966192300710419677541,2535530922338083682834225447270,37045007532575222907239,1137492578816432560517221019945269500319719380283769194,295009779742957107436765554,76335712334804088273648373861729452208999794291115525827608952,1897364678061547554693840169990370225609530436969653533888276342596348685809828225,4522095628886196610,229721881805127176785478020,75733110568206966920461715483081438370490632348462645608137112,166837911271904953534625465318288048539,16771554352705819510022149261730290090680205724,285334240286608463634809247,115104450242506195144701594560206117530590174167465,2337458097315412057202722488746,303471373955684462423130539,1709659701864208183670405047196437050999231,7626449182503698382214227394444196210669615062267959656957,1268657079595656860088049807540332743082495]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 974960973248142667087463404003055727616420527472801756490793709151783851824920579030222292812982736435091868619339543280066535415126826084169716751563793416632959399516289170736430725675613998617518374324982532968144729562614335136055566050807565261295808105607350670270624443017483218843168632266296057767875032595875191279150834710665111407624890768657933465720666786972293223370856860569114879448238173555657629979477179297671667242242492950550685513489215266035676038824076795131601735703233947449703034803097685611898252187817713038904322919667570690338176374018460482800047974578646104147569119796878563537058246769244269786771850690169574965777133735765176979864145654490570105957661713695939626336175565008820867949156752742349148138623419754817225250823217620272677540515679131839294371544533312082733964188801221256392258849586329759033470824485922945267295172158997460894276594783309782492655054138889697778857776914893396475040949540424017668687335878328016152244083247128816191252253168823429085465331055544015108762631367756038470969797039617967742108731846984038081688557078998784560267501519704876394036615325354051611218563331321319435464961554908550715229947509249240862850882742229204971552944821605344003006899026622978956595019992638727073630788786701564113206523459479011617777647143844520187874165513568035238551161939773124172877883617974541434720166448198882226049930809223901573490074969078503015745713792457656532650184320549566058067084841462416771979795445670374690653271493367973232537694889068094594763933518176006425866528188173723776739325730852305583004852580195118180793475283420126083980340042997076899762264404036678083354544085437978401523210618131009776695392326483367999664199900537387119640114668615991010836810710661869595408230318971518078890626342701581055938191298093445398423718151903841739962482019407255966335111559105950784990449212762730132384391285961782174938432233318105935682746253624547994648736329145350934374343175420023872961337218570235184570135966630779165052585690008887751937990486815039825263623035281520806651017473066023853577111300515368300868118444464041701842425791570920860914250953433815522546226452757213122262058569556843338533678110963711999722614993117415832782127800513045900773434303488958950677528403571678638027010436554613566682367998191529026331103449557556127022363545873296920288063668031086180431929001125038383752774920865087372480702937878605710119222367397285007464330114631486028638196663573181758073020209952016578901193869908505095790341099523387253788825421218981473890920615171594754254836310717053516330548137114314576485042966064912923126605024681235003911992703545453073148294879668041603644262566336861374237170280875143079863646270341174352156049971024637472388450112938230389425620344048755062461608541008289695305056345562072041316734767691558792104748382740507615153894434794452244618553630795480464438467539028766856045653296151087114451163286859826339838629734133937122560282158128083692384640883224664814082551261312903644640578481800580489682221698431836732798158684063305248490459138439615377719844)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [154865366161579200798224777933210763776,66293820720945572205376545300005212735207312677667513261998609,16994534560829661567854279957301630048675283573,91720111698660036998606841448676305116292321329854,262367748839148635733115583,2535486183817751905401205375687,34387469458659610215113,51428172648776948320934900284813860063971439455701463167910606,374782205260624452956701391,37045007536989913793234,11419348277816655977073655408141682718521836246,20771673512743251889465266852610775,208709727993247201168622592194142782171,2535530922338083682830466827057,170161549416451961566027065755656274827,50423664656795118839270983225918138253635687361610879824774043,20771673447452697620343576824071069,170161548881532498905854618733830194079,11196302697590336547681500824852509606461588406,1366736169139247337968013184641357725057990,170161548822162159136136310184453620682,11196302697590336547681500824834466607764685815,680641836205902341567658362895533547111417,1860304874364906333134654457207115137289772950767833732613670379616343833701172223]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 70183045920947800142827063745418804861849870892955602436947889500929933166220087723939987018724030874153719387177774560159769421648691211140625858898846822615685062164859869932035013539045000416546506635149811649525290711942399201088889963898219832439164131454566890753335508297879953574306815739457140104876340926560129139891182455437312519349334653771430751944945711541413742469560318428063148778460111330130049181083094492378124314406131081297414791748534115774659481785977557919854912003736371641662083685127037406655619596779032755601367699147463915142191572165059914889628025256425224209861267392075649486210740441037192059487175904196927680190777336736319827335030078876990181908611418200246943253677218335585449880119247981151363201956053605231482671913637987334969263672816026968286811433554010446547956873528763574856724394594237921080175839796687490060644576172563937430067882754469203437260148756592304834656433663701189895246114543686125430258962419663585976301990485168357565377402048351783368641258763822859312259729607747927318848762832001537115739462902226650578324794005133215212103364762972742503753748549531893719900570880062949164627653878182440817535529885394816390474372093651611403399790796882919684459113404482894785392509003753942008653105804005509999923944207103445109369081588549079224540552360144738742070640608002506571224600960365500377027155637731461545825178579412481814142091918337057572781766053783952639056664185311023909995034897542922172008111258341758800333195070424341217661512601197132981660197221196122857378999867996039719530232478879060123199842844013812863514281782068904456933822257761958879817958075773455307170417503056238794326154407129857248707266060674696542563960318932636693990576893271051610125098054360422055614117770455574910783473985696430282750094432922515319411883915302187317621579831492745948531865473809724687114962819543612707294331958464166766724615388758978393150911317168004531703350846803273230340012923869006379035859670751196916573757723971602018519833624634959058821266858233359627673615366450894987833103949430232901909547774677432685848872303462006565499645082368646004718521619718706821715704590190093960980785985131419442185826332630935196453786379289740730671225992261082972260205803922190201403642906425951126171133650198415858293489249417886136505307976188281402138334248117241490509910394852973917296495996360888601169158555503364869776843626807292951446505476633731657623007895874631437957661548602706110084012161205107077183164581032627504048466996823918600319988292365531920868211105494481442801643833618109135406554313615253201170683938239965290397049134552940621142947125255533497525051247143853154292363777741535116042102213759544472329543911849045866133349571120744004764694824624600386239073196561529530827166729388025995248380905585693)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [29046718226213709979128291342664758,2486078603940798812155117847612,222458880821304818114905150,2535523668783165995058103534848,20771673512743251745297300070614399,6155232502050185405174475280473201382724351127300839753091,237951202477067261623241014717791847813,170160494612290982733039075445945353608,20365955965808710148269712271656330,262363025607921848188028300,2535523668782013073550811743630,2535604676849118058911240439183,50423664656795118839189301500070077546088288563678759149585809,1881891320660634658920253506966,766339490544643089218281867404778855213218037667087818,170160980974133722031366653490329437645,2535586537648440792181858518478,32616077573839368635855,3109852876785516261938761745872,3050406367014830200567182575057,4278475537019274897607071057362,15543211442682074870018212373282614294339471155376421033252044352266026305630913349119]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1298295144274781791668979810626993975196589715980934106842042594410776379152294743588647432621034436044196690598934888535986314757760918010815840044157810334710955731212258748972102147548850681971590935560945139022089788469321880311648819354261030202962967219092723837061091357067393458474336123939020560864565591468613758784284028780083878837526509093367929569162280998435053793718548289678515171056461060919462075347191435207575493609422589378709234087551138396467808372680384447453448331453194663236520589608698154675524091098163005242546916218023321165769249956725198317216926109877312266010310657110964219141433424452564229634450996285639091393713113922842995933255540756801453640430610597895153636185757212433797187658678675575782485544975616903204539945703221960242349539484389929555236739091831442886334051848139958537212720980287497895906335535888453942576533613146476014474218614749019784446347219787658302635829580597918341156048325952755422535119020688072239167222766888852413417770452051231319589727383606748505986642910234533774800562531932614850701328151474063996632765996708629622624604806087566263389387430634750955920387417740386510562723830046080544659165993235615578448904876495707680361467211175692807902922977455517774740939646520145374256932984960523772860733936761827291285565115040810517844615324220628413332741924457125281889750085570530380153625438387821998938180412992166354487356623272159704927493452570745644372668330943199776944958614639188291446194920002967856749075840988190222166559828745346199107386345898622954138945497922795553608589819510005198737139086522429828717127601222774560500835669661948726249091492033888421674042781020662462813560716269333294798322555471147907994455670421705834516643499260131707468243305300053150877676685635181869325532381102504653189873251120628715142650884816996258020925954862387348384496975606454392390095520199750160519178417530892911753973963687587002839293442081329276802392965870134780973182850411952252878341385341677039176833322423946608484781453366622130232680532006105172101887575791844337696600204895998826003693422488272174655616994400096200526975418084785392841416266746684923657274457742076032025608532810788908813466069813567310241593607019765800028934223582572513794815914143030393966073060230964013232666491291978455811117575528224138909620030734964920180555598875324088790831088925748030355043341075888873029129694132460048960211245082072324389066589182803910587620137691275573928182135477444410181029807945774705506890424155929024147031837812274023467832527887001361606983872570060032188852886492859490822043277829263030877317815233163973771609858801839075518745720913969538870048799248742956581626309945367014918803744179101642123654758741201306467031284796042557093398438723168953671271127594102773441251558321853523692199990218635901313998466785542900)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3451286244056567225073231502570661864823680341381365365883308583863811,20771366469761225126838818269316612,17606993620247615961272864394331655,34125685224776603932302506213440333387669809058188893243462058615261021720,3119763660248158960297195816473,93547301091875377101781602966192532358989318931994,295012731618481803659200027,2535530923518963712050282317340,11196166519503931976681334472111108174923187742,295005647204066382545831455,19797493857449671113346736429647392,84415876716961412427884176111985215009,2812779912781391136855169582626,93547301091884010349360308985478109189415057212966,144231542195280531001880487384172185129,295005647204066382545831466,18778594189345294986897780652042072866608989741,14006555869632711227569907245027196160460473902,139584602531650642522023060756451514634302511859247,1747775317402302949560148850773945526765114,25962752021863400093087530717988411,30507051718885703715301507660006974,2416686261010267953937804838463,27720702802611980747104196967336611469933308867692162058360915121685841522,44215152809978762990677700075650505004337710253691,295012731618481815470360188,528257386564763934650584296903739378694323527902257886665062663840,2486078594495921704838399411874,1366719546324699771987531230500284291368612,309517479838261557001701029,620406646282743467631426369356303542469513088035005200845918717617,3451286244056150377306650723752601172212408613058469976070233114232507,20364985302324879116143827939706577,76737446771038855884762173683076304870772437493041585208641239,2486013316338116806664812185306,6155232502050185405174475443098949569701123738784324601698,413070660868465613530638768782267145215931237322777779710521690006,91720111802111861800754276066799371642734776371096,281708791065553825703380889,1328619228268290530752143922775737203050394,20365678656358101854734426852771741,91720111698660036998656392909763733139137990969247,20365847023458475323665484946032545,751371155035423023092587334357826382677447592276608989,253892933046530587659297551529978939358,50423664656795118839189302829866594874991606172601318047172600,2416724952245134482810535299065,751336440312332528902603692503362826343291724315183103]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1953058076763099768910804657372922254389331775280468556191522216927839489110858786696325558603311480369217716220072915454473402703504385787715338723230765620430736039081266013472540670521797755531861769721592766336168674756443793409548545398090610971434180452277055035566933190232378879551056199375586303337128258960516811339753752026964010081589811129610759401271729829115408306569563556308191241832727629069262596506418874670782355209586708939070406101623047812710747550484936444900796920161047755473849753643418992044400731327547267651631119114621176657890004989828857693004300666381057699577625769821517178358698439239478240667572742593421442521405237684440319846243803121430684537383451996903304812253632923359783608815044830915126708969722345190951580221983934447902596989300844321377285759426576582415798598485582050180254043265353731809636928238398361273440690265663223665369553838015627468844097133655441983618823140442245686272537616017061911258047490526788427051438715210136368854610674044437916390809158311451203791777779730733652505013306797029065956959370034059261548147168609072185869036280659665703088739010228170970312874445444895736224626344029057790827923581982748606950870153149554566298195702097672325103010326379492673089550593392537069681504645768946653535346817176355995364349712271721464882801806497002038030385221972940640690251831945129495678137995456996300476475117295964599890471486181078448707359241726870171262553787592728503467237557945302726558130711551624437986733043877132529737961206040898360342233622699326519518386900558431129122386287546008046316385789366700634354555357978399092372701467118397165276570617509697800321880735204241088626686798315328118582492963360704622400207919871918130517522409812523379046351450168713865262824542482925616094917622110418418727726247730532154777361423321894257865027578292384926581442699037258414141109343863623294582622254914198686398770819216901540033211153337602036610753125769736685635614023457046615477297232820844618126820531995537050008067330472522240923571301062181211583278739534980002543746320321112171199730665188058224370985876145243149643376841069147911683933051631964354450508119896824011156291955340805373823595552629012783898826571982847944088705087843034379383476731041708473457626366824568570300112120157786135653846304362023937690180544653645262917573490751561145886548528591855264218507324337842863404559537268229823472715756829478858247137414289752828923437268569709712151842793239351122902212810122646151710405867309079385240367275018728561533338748885651846353026248011992259554436678851788629043677668549491059666336604339090635559018339084315261877583749034472783684834951669539103547159096464626034429680308425602014061251447570874947279387146771628602997518469510764656284570311329885371663570776875083139212861105843388559578248095282969518736530103092700584128399147165890205844102016319682053)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [413070660868465613530638768782267145215921565473859312676741531667,91720111698660036998606845082390550476595861080118,131787672507960654454933559,2485960120798148683571973015610,4305881101839353915,942935656386610750628559766131849252124685932414191681,2060145019929569766572106336322,25962752021863695313032711385401411,2486078595233881566167607953495,281703477394408096768477273,76737446845875045172725949172593427796095831209361084528445534,751371155035423023092587344187595727809266774694611057,2416681423240629856012000446578,139590178213457899526969403532192228722569809414265,1676988607523698393455331857067281700604030,139581613736316991288566940601683959505286310283393,11196302697590336745773670283933404791697197186,238183181626622272690866307,14006065903569206590508691727107916129110771848,303475507503649804814862473,3038616033486354434186538199712820328258281227921156200133609059416310775408445609,115098963622114290957009255160314224250896265267380,2486006067507006824011059382456,850145280131568377443076365597656458134371478436497594,2060125674902756505697456703678,295005647204066382545832127,89162127059518079595422930888229362955247265204422,51428172624844496087580788810765809783418768910798918178851019,11196166519503931976661991658997274108128413901,20771247559810670703081429056571600,6277853103618712901316014259126685764577486439303287359702,124239058521404564703290234869743010130531000961240,295005646843743227984103641,1328619227699977012679094658399087904934108,170161549416373376665385631989655161064,84415876716961412427884176114132699369,16552308322073739513548983977789676,25475964284228668315065507451947245,229718043531108428878301424,2486064103028925308180773685490,103972638541730896039987443,2485960117108799849035362945271,2486037495445417489327027013880,1393963412819624049620658398002213385554170,20364985302328716777598255707408638,25962752060549764298607204380887295,117296702562383614493851095759538481700577274185991,25962752060549764298613802255960328,19797810801525452917984199697123594,2337458098200855847505961044235,19148615211293549466819569906534668,2337458098200855847502739818765,10054314227337850185168724829917209952968344617568637274382,2416686258943908358509164382479,2416686261010268033105864050960,2485960120798761175321392564498,1146464737278738658523258679984160833040060928686115128,303475507503649804814600505,17039136059865244275065483318564621231781792060,295012731618481815470360893,198285382051460286934042945,413070660108210133537303390911523873862823669860652550453535852896,2416686258943908437674539239777,20365361666326018488728017339631970,139584602341079223306055699405809498556143316453733,1709659700647402259153704159668426920413546,3387146614605051960187308067180,57454190135155918414050031648475184956838252426073270188493172,75109252228188723651690083224048454011,166833042770542746706322928008757692820,93547301091875377101821217047449664527783942900118,10884048713318455284774451438615715183865874841,51428172648789739002878655117592005788429851746339000259955100,85080896363007256885965077524765395359,11196302698254950941660364800046248641367361958,2416686258943908437677223594408,287752387182086579725748654,3109852876785516261933929286064,1624353849765598712555223009713,162184964318824298441115677722242337202,85080896363065286210822361660052195764,1257216964106806548954146539709330510457168763915520460,10304305952843871322184807883917773,2535604676849406111160065542606,85080896363033853696772495933120104914,309516889542451198296050131,3169280050826692272139925965270,198285382015435887961590234,19797810801525452917984199697123804,103893617117,2416724951358573955940830988766,3109849250450833332205639354849,2486078609107508563021202901474,2486078609107508563021205129699,9342805252404314583443894381601034485904243296031684348415]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 813318722667479467409525032761069332842501805109974498634032521060360569320409698010509691131558454785882064448027109391148921770561083374718057859323877190322724979262562177096877256261968377023991747350593349700661087217360308697278771132895110359894689261897083150809029743714849935681819091113742613687997145961526049308826780640843183421021659174494061416336960299307263834771414065124958020885120931502904720459419855561103684387088385464435142726434561032654623014396651446700513626970589578933839934241697843016552117588423802882453689005511254015845519350237928308066515167060803329467337842376090842295943457926261996998292527348967436198854169869611307742539901399222880532403091268559833830994533684071997736913694890458546764212721397152446213921214310642981038238858880942691206224423430617465396050377343939367491583332712055539299629833876710569559035055560319292707700078236574552273515033311227611623511801570254745259233918342885513241183389122387421385955281094742801560407979519768490078813873881555068090742780284531586259094332499878864738460248575020970909729311150827216916365658833925347288795165926780712531556202579605240589520213282675086966266732601799380519012857321900031365123777102769528719834493176582172195806481900264068819209248446804055081644976940748944773428862699064544100577051033663129427518962486790326733537462201151618534405390909306786075212900913058011742018316511638099303984030276671058901218089087152422887734856107010088028732510017193812301937948109613629390955145396413828937120555497947939188730006550099819781279058634921250745552312496236757708928823067173538428819404109868550684193808407134949383394322699197556382204747116786085389994353899393346423213558009354084987598979503659779520355027210748372229440491017424651061217182790823869861547132759937970789784499379044285136548888245511829720348069401046953386671632145411219887055077942433964372885203075388866910294952909424351812163784972875109637720951463072176035791091342681585063582288771518252851068982100663694780151292249034460485772242575596551935621425739093180623780105669570745475522812736467874178923651246488033854357521571815109041996468280581690224794500337461249466169473147320714908556098717370701936211582829793516534335883023705773352125883951369856421556286854366147755762688250772934660868760814111040597773985418504286157627995710772161106630728042988210294944002977436171283013825402914656620757902233013929765265989944560938849327377250848634632514247572200772823807656848102594613457984742822083100227189764923602837862346048970853913563364705005823660338798878324157909497644604478182672231675780892249099226439534847664713964815797986011705837158547754798011068086873491757530359545661196163876609019508257188868162317327308126734115906246905467383648655191347620734212680538605069712373239729625214560246594246178340847094645038785560725354814361049630553385970961425663825474895319638324295981752056801274323443620358406085722052008317282494818393752513106706463906398599229239110730328162507749415608991025975417119158215731327268183107904827687982)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [41524289897149683232971726677055259439215794698504677548724757811671517713,1140483909701354236276315437602861646586483506635557518,1862191948241313310318093677673272480320148,11463949768215340162807473837254987084895013694,295005647204066382545832767,9220244545004222794906908302670617874146973758784009882440,6155232508993299714776020840280247775668456440706731297610,201912159672550315987258187,17039136027963772376227502368783144608671157071,50423664656795118839189302829541838589692364004944284350335841,5149762884087057532137252293201787483316204699399031690435882902309774,138853851849133367565897740607838613549820608400276,93912676501208102831134432002550366065608279116777,751371155035423023092587284811204983150708370839620591,751371155659892919885985822178235252708166205936126965,4745363684079847025966236493088455326751474543726058198029743607008250,50423664552004719041375415253176065471887269054040577756122111]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 7854356346824261182009382769650898411879188323827823805469992927469468924084605913829912802001620338299330880481246379884535421414541136096433506415181556127377004544654831528249624275013603910196179676015972055364810304326467998055525168143125297372015241602949094073906505078768973508029760518022302413384779390236861633052866029191598611195518660207224029064143115233303333910458715830435974806435632845074671739154120414128786175959770975541715977363472520242012387333670270787207323960136359896181486992622686409769159131293368259875133446938859328956487102670498072013536938589761082568549361557922072299471800100104970591777176296713597059053033543970546601028369603533050633254980557722043502140668467380113159953100744107273844103834546287788481263331163485767838745163371247546474029192921750832249063264148033704119880124206492094177477266006131387569257917113503214837015454710129564085628257069744886567510413436002773527726748260168964053560474941625841551769149788049454654607492129950841502072365759628913411681416317605332090106509749477173913488690791184069352267348434283388025607875880319721520848458579953115413834690709730741988061487313634506982304409265553661407194393623547048679004312550653789989882144120882871450178170673776070135120856741226237933406125084163531179529884279822976267033889224138136109099173814437283649281093811804035905188150465720999607999022605453804301700400547346750806724468453682916274271087775564390058604998666644058534880236289297830464699365381601004514877171878683678082128095311541715220943483206543343891922294183124817336316037754633237015410211469803641368612184115598564148094359346356299106049764685789462902672929907174967288101986274900417640047423084652123571024610422772552004953603715331903287998993727289171457169529184867837859245899945609775088247418222647177631258505667394169341662516550788507881218229098312028070912625341653089936603975002755783983628492085112864397691444684407809134581004966646016991704815372209379761111958194187457900937677859696075995992797507131948363653343782384621606948718198028686382841070471506927775979371708115979550616487094945374009925003701003537740219420982224661496012314248212716705753578043190676699787265702891871519693701022079686550201081303338767858290789917239391969537374959717393545320193224717386286545086041138886816283002134301094120946813163157322068385447386553466478546959247414362097774842726925594601892905506476143119379478974645524538989967011327100353380552468288806658942042984384393867134566442377225241563403190386140802596597202337066803088944462238794429839665857685602947792206519022059278287109119215796394821216371050486387198882252600751532762937044628987563533351369691918649646782532354276298688800182788573040107897313019400664084695220042819807480311261068)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [76335712334804088273757276183656467877636037201321815796796422,751371155035423036386327813872590214612623592797424772,2486052012296755011861819116702,20365678656347328001414658696105120,1366736168896056488290938437013945415847113,3109852876785516261934466256142,170826163414327498378287476949702855951,37043332057174399241488,295012731618481815470361873,751371155035423023092587225390083097398414179713338648,2416681423240629842817861438746,139219227258466093295448661816755572009511568526632,51428172648789739002856863752368437625343085723420465988324671,91720111698660036998606845083718661934130526080434,4522095644457487795,4522095646068297140,37045007466612579290549,128623340387817047138471946775134815223132365802934,137392350211802464647694055774974720601560981458359,139584602667798819024999583024934660908576633998776,2069083628790577762810852238652684413324731,4522095643383221692,37045007493003004530109,37045007501801246870974,112546822377177115038231413618058922473205491977663,37045007466612577455552,4522095644992458177,137392350211802464647694055774974720601565276425666,37045007466612579028419,37045007466612579487172,37045007457815949397445,37045007457814336949702,37045007457815947562439,134469346937140658811286686108361418808755737873864,134469346937140658811286686108361418808749295422921,134469346937140658811286686108361418799953202400714,134469346937140658811286686108361382771156183436747,2486070148840542767000784653772,128623340387817047138471946775134815214334125297101,128623340387817047138471946775134815223130218319310,139584602667798819024999583024934660908580930014671,14273843663228738255962215345298047856821685713,14273843663228738255962215345298047854674202067,14273843663228738255962215345298034660534668757,128623340387817047138471946775134779185537106333142,103777812553191697529009304618219017094770434133463,103777812553191697529009304609364525889595640270296,14273843663228738255962215345298047856822210010,4522095643381648859,4522095643382697436,37045007493004615142877,37045007493004616977886,37045007501801246084575,37045007501801247067616,114739074833173469415536940868018898817812645891553,252573685155099824561871611159898901988,2069083628790577762810852238652684412800487,14006234720846370778263786725918165727819255273,225989124991688961881889649388535336426,51428172648794854660142492950772437866299404543089802504228332,139584602667798819024999583024934660862395266584045,252573685155099824561871611162852216304,252573685155099824561871611159897558515,751371155035423023092587146147413473352726632972865014,112546822377177115038231413613484129942925522947575,112546822377177115038231413615845313184360346078712,50423664656795118839189298841614373189227022520672773297589755,17039136067846535525512644412223460550949948925,1366719546324699765942459284477369204493823]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4374028703421821241169217225321923356526139330881622626698529964803116284376316937961323216178944322686253388861513128103873432481985003217424234747316045254488357682215532558981405488455639323739262872992347015063902247191258303368717317240705739567114681522652800063382458548958998121176724444128027458470072223868611344963914506672358779786024928171208184105058830019392383443220846425913997313859173582033465358941872794384518170783156135944675559227229764513004881724952557740275405173254562422711750296791604888450330023410555101876962368315052711824819502955358968525375800485819695638098478369628052707977821274886921275701251834125895768262835660424284702747270894524370492859991546880565625143571446282437608358133674215374102609476695141161589701113687028090934258942045027716504252391481434683524675120457219873049711659924562731534981990925234257584166021679653063810745255211648288465808250849560366965262344623600239929732253828522215796123955488512101713779331098232931861528264249499603523374147504004242623083273118206306200022733716787895279860133796859388893252324234383782100209606005921347841348844058587547133151004704938086334784956909521514382638445655770673189422528083876543776798516916722235944800531953539914403652959821447605026179050237638427001437164273108862546037771954673606161390063784449013761011067929049497165175181984094965422872817139259648827057091529830700143408510546467497878818864106573442816234538460339830995586026502039401808243997117135195179273357919195718592794041754791432320293662515717932058134382865564792269220297110288066255530532504718820094704586533734406694105061157205737694052472261020124937521276689910312945427984138166083947576351038813549521489354580822384881202441410406651857321855642188208665935675243660102394572317340818958200093361349162277526154355740805038655175092869974937555223261151171998845787680691358438222946095776990661299858352354037210997158396085753526927487898035726487912236439883713603339371411063355002826346897113304077028925264705117741263109027186649215732141846914499018638582603759094841949189123390649456599013163907627777357221228030557410102388696325840469648888975842738424481813044048420526247007641326331907468814004385347263600556622443499319629871377794761206364037890340496002276573064262039565756869526962042694765491595141111737860787578062234430424522381257294436761879768466547120971689175181815099995945217290106159219714343190511960308280066252399727974175121348219984401675630062514819564739700732186250459826858251879731540910714249736994272750023400036418273268518160095190029975229014041117296356336030082699054514797882233965567275164426293574819466993129483200009128150944833390447422641108583555204875492420226972836088084118310217835578146640916098988343221052443075691298489773613219339565922255777575763382948238554868634691653173131472058683844705113976710349106443236623388351994339424448843311977019285111144705115856401104291755422637703113398129563991297939439120736764)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [751371155035423023092587334359037227246707059655134720,751371155035423023092587284840223187372237981523922435,1143477065054607925452796584140264742163066380746739204,957901433152879196510965498746319733088965236976307717,9318494872033518093745143116814246228649752050044958592520,2069083628790577762810852238652676089237003,114739074833173469415536940868018898817807007993356,9244764473658077016640641854996016392616683273287239650831,6155232502050185405174475037381426809100586030544012103186,2069083628790577762810852238652683607789076,2545508193472448828977439624725,2486048381532187300893113110038,50423664656795118839189302829623176264904797682938798917013019,2545508193472448811380957564444,116931327289169823792842468115765211817186596212254,16949933087052575381410626825419340395899145764,76737446845868835842642766706741758530685325032716716513906213,76737569466473327373353690991723397175884022822272530449911334,751371155035423023092586948079427990702088310150319655,114739074833173469415536959005448580399949355404841,208709161046575730579051888978003349045,137392350211802465216057108376032614247332948233782,11196302697590823781095686095364761264699395639,2069083628790577762810852238652684412309049,138853851849145331348482134280818557095683443543614,93547301091875377101841048267184918715127750348351,20365955965805463881640296561954368,2486048381532187300895261118017,63078473469667418500427186599427765922509960705992897055084098,1137490754348100547099834291059413331994392058236653124,28272936911307983915416004806613478446148302652496832744562490677224492614,6155232502050185405174474956251788395378951682949932666440,7626449182503698382214227394384711016600938963663916027474,116931327289169823792842468108681499954497034047060,75733233188811458451101851728064397274110484253167906582449749,421299590338885544104815762176831197779826572997745685981211610710,751371155035423023092587334357826382677392614010867287,413070660868465620838949885707108222859336244160071591217381494389,115104450242506195145087862076051404419857219407478,116931327289169823792842468108681608023295367597688,11196302697590336547681490493252514903258746490,5149762884086640666402238831506460556356601323764064769357477615390331,63078473469673630284049732250604774048924449637924914198892158,76737446845868835842642766706741758530685325140875675338231423,6155232502050185405174475443029557221161251500074155822720,751371155035423023092587334354201080381602876368604802,116931327289169823792842468117832111857764660661891,628645015901148246026560883942461556003655787143538746966102593161,628645820816867127321357410229526125535444259589268590700799151782,51428172648789739002747961430279123063382062543385075410456384,91720111698660036998606852335059393854715938656087,1366736169139445379355651649850188485283780,421299590338885541910511300037511352471647489406417393455536721885,23192470205819005690361804546653858173679028583537569434983265926361711015326204743679]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 10058185593224235434881055960948195510122963896736102079639614525431395908847151071650017225357830651333507815376375596329279816823163499581940204987963021706814898470694295670552330218960189510454119778266052873905853477486466825607581157780373704132253683590252508487420316170131381064185378576050491961756009014945981546460382294305206750007369172730991642939429639885739727133828711096847505492096246628731860133127423635129924014587628224855242522580924883243802948566766717815347379737631800120068217730976713977263018232745265671798169784759740216268454139630377504107370482653876614379720723506813791890191157476064629145367602126674451180788605057567849674947577535912141492866376864714044971625474332153043406821691258486987444785034951268544563077046006536145509518654302213827669505069251883427527789879024432595009009346212921234733693902090501355717493672997559006856424821324970862860334181877854405591474771552634752764693786622824820954241606271755349006523506963902036391692614060176361494731123068936566026010309099805178268593843998650391819641772221305679475621251694008685576422857394137825553158899602778699456392470364585924793956245826146725416789350678659472828790513521907930534583219597004164669595455094392424751263585389264940892155125102671890342956254941174766373792799767020803957318741685339839023385346107500181373993849369561985196278891865860147485497765595597547883584944698480378899161581347903020646785302011404956254594105523537347897213952586170265627936376190737921295499175149639697674034362826921976322204426700862354940373969713097807731118175722762993238121655992304900392709325127037168365992347058402755479650522339814109125698633768717767056375081650055252009397789889538498774505812006004878141929644574118153821809988343997206326473144059895276025398153535477463833553466548499687175863947176903749783218040861182632123924241168086081730081447389113255313773804633170577373991529214407323182088576003525856527156452346093352378133044015124509067678064799677017299775067116954710358374133868566212656174284413362260307266666761204624682955310511394104825058701000115655987798092283021247341876209308166311976550162108362320288285387900775631644734931966957692259812279535625643166952237144742097054696304116695387734240502942200800865614940066147273240972669742960890247338674160251085986587697478558140832273472436572331392229115151297563088287394296543317399688024464078610236380194192015030919622330734484636901768895169381505280386987692379304117746224556054401633115455003838725904250619756694710983084970615167431211382488765404303975943628431497865009139522227036952953380678568804568424129078925717247018609258662950167870163664078987460169269010412934062618797973422264118846302802196115429535388496457140513270577553582018586369871085043503191905876060082586671907483574754941840827229009809918688292790806199874923823783243866493419394973158122985957355641425551573421530573341104299722418436467664776)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [303476392713114393261395991,303468423089243179796090904,303468423089278364168179737,303467537321268468566937626,303468422764984006625415195,28042365962454143062044,2535604676849406328869005316127,303461928808442526015803424,295005647204031198173745185,227305210649513635494907938,295005646843743227984105507,295005056547932869278453796,16771527125464168047814215792843593820211531814,16771527125464168047814215792843593815915515943,17039136067846535525512644412223460546654982184,13738625778464003300565358106592337801273036841,13738625778464003300565358106538288004916203563,229723652692652837746593836,16771527125464168047814215792843582824825770030,16771527125464168047814215792843593820210483247,13738625778464003300565358106592337801272512561,17039136067846535525512644412223460550950998066,17039136067846535525512644412223442954468937780,14006234720846370778263786725972217722393415734,14006234720846370778263786725972217724540899384,14006234720846370778263786725918154735655669818,14006234720846370778263786725972217724541423675,17039136067846535525512644412223449553954623549,17039136067846535525512644412223414365287567422,16949933087052413032946501538934662528142069825,14006234720846370778263786725972217718903525442,205541889565299285780222019,295005647204066382545834052,17039136067846535525512644412223449541069230151,229723061964382549497827400,303468423089289359284457545,1366736169139445379355651920118942686433355,16771527125464168047814215792843560834056343629,2486006065735759104964752789582,295005056547932869278453839,28884637323968967733635770871861328,28884637323969558083495930228789329,28884637323969558083495922175725650,27586563109333489704856306504585299,27586563109333489704856306506158164,25477192510549288239700166627905621,139584602667798819024999583024934588839978084061271,25477192510549288239700167164874840,374782205314667648484757593,27586563109332899391031541505118298,295005647204066382545834075,91720111698660036998606852338601745245792076845150,413466503845205005954568287,2416672960760162949908548702304,20771673512744137981646359659958371,372364058473490014717530212,2486078603941231175314753736805,91720111774889272447019753683866607996584334610534,25477192510549288239700162869383271,379620269830417386161754216,114739074833173469415536940868756714524370554769514,25477192510549288239700162332414059,295005647204066382545834092,303461928069707047027822701,137392350211811769974286879616356268294724032155760,751371155035423023092587334357824021277960805156900978,3109936301521596900923434520691,3367459261470054914375727861876,3109858921857336197246878568565,208709161046498349437844672713510015094,751371155035423023092587334344528346343745442760839289,3070215826380479234160023031930,751371155035423023092587334357826382749432616131743868,205386091126471933167278832123240960125,1053682404456997254814392314918788728043899491307147391,3545741970973353268924210729088,751371155035423023092587245151183216581456785773908098,751371155035423023092587274933077866517782971192201347,751371155035423023092587274933075505334541536370118789,20365955904144933698328273771057286,2535552680640950998165506445448,18904463642770898426850956665147529,9367364116927348125322603357756562320049624280612092989578,19311151821751001351771730061250699,7552889396542135717013026736863607847212362346261977485453,9367364116927348125310640305794492033007492194231847440529,124239058521404564865876405241170465061308266893458,6155232502050185416075475778013981555489529109220246835352,625343159954707085757891178910629613247433669527109289291004465307,11419348277817872357099647092845782159238090908,4165733059665112784704895778007853196737037180519714338801378934575261,166837911271904955453501274732227481759,17039136067846535525512644412223414356696617121,17039136067846535525545288066026429532685684900,91720111698660036998606845083423622196706359333034,114739074833173469415536940859164407599440222671019,18600188231743679145420144690137780194772865197,124238835339626975739154822673248826940730009735346,875220383125683,884016476147892,892812569170101,58145434444992562614454,58735730255351268266167,59326026065709973917880,59916321876068679569593,58736342854866250911930,59326638665224956563643,107115237564,107117269181,3951620676003615913322891595967,108191338688,108191535297,4209126711137056274081923879107,103893356740,3832797777406804747994717900998,105505804487,864225266847945,57998473091917868847307,475121130313705348586361037,106041495758,106042020047,58293620997097221673168,4090301396164705704361229635794,111946944723,4129915477421837873158001610965,4169529558678970041954773586135,11196302697590336547681500529470368865021022425,20365955877543842723739648568217818,2416681423240629829621573898459,19797256127016452263631686116200668,2416657242067438042453084885214,37044124912837280223456,20365708266566542667059467202089186,91720111698660036998606852338159023339640777068773,20365421133389889777848491479617766,91720111698660036998606852338159023339642924552425,91720111698660036998606852333583546235824605417708,2416657242067438042453084885229,117296702698502549522393389326010209815367654035697,20365708266566542613003084244996339,2485960119913047325167135969524,1128511288288339479570390851442360373389259746850099447,939942501033357061452078619537620149087813768106201340,10201041691158391664256250400046815750187191226893495521535,6155232502050185541299386804919336115177013436499070013698,62275004447543039020050737074075334952133886614297933673648389,75532243312679708837922445968547076166074861052263398202429704,76938314101407421410599155296073567535061326880455963681935627,511803345499543875060981786274440796686154686778104649279313039630,766339490187831164711427521861214067114932146177593616,166837911271904953534625412541729132919,128623340387817047138471964916253287167058781163897,2270530790007773333181170006252291193983377,309522055279400366888472981,1393963412819148571832655622703836052803996,166837911271904953534625412544145052096,91720111698660039189285375868968030528143692321259,1366736169139445404745750805446352484356594,751371155035423036386327813872590214954969735197807103]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 5621263888435975037602378800412059805363037680622857315634813599750175196401247121961235657964565438592161455894623099881488141095792778677365580558846109468407322650591012501625317777920626297704673595910219200035762370392326134643525665539050811794491751514737137079855149733905790870409685613427518096963089238845593328797679023061771465501546822137409035473581020473827379757856753750608431244112842821041921431952203443404376205992285001732643166684322934417940997851166876405913132006355650295005212252736365150777268386028720416295107763335322438208559095901160399517386279725992025424507301217015330407350723800872082019964606998044889809999319765585619795652426443752872483829645465676001670019453877736669631870568536209062619519122978889803008288206572450648611928946390969190862970115743277616159537508535450493388395952434515877058190084778824398497969072494693881971511785316322218033734121044168413333866911143929966502228020979604656076061171903428421327823176310525656999542710816761291933189888551585751588146468017360094022837325197460017955837067386206778248031078322812579047207061181240570442613240236773871161242079990429416648895872043119508741479136051276284449157333472897458464276470531727264793290976575645069199857539559892389627514957382321693617661034094104923889502849595245047327847322287477667205508133878237422077633810249622307229060519325099574526886163708631309734565046099800726506542726901831794998235996740605873896885126070694508996712030842774740610412565076158383513093771249604108067458348788454517213539967462662595628367977755680491466326777457921482997761710656900328437066129649712871686846152603411144697566077590207009658404789205068267586403706322534943153318829545509034837441963925901390392451289035319505172544143941752554085427829169945167175987212016468515792728870228698783570505156803367498920756779067853774849071118500709445848780799511703510923489972085735724374389344846607877790885530899190778464172525514217870230736397232139916456210878858219952830212596853142751340359200329549182697771732933579180495067875612596916460434298442552097015901066474056197743228896402606335139110117480802625495031706740867781814301759067491294958262477485433324885765421542457491297740222144126367148528541746507324580342518408676067785313688652534609776882705990541318404867491561097486601551159823030333746183148575067702318273836043540526442054194350790642548269859004109265374269709437314064813251072441295333154468977724796200972538238887220763029250318038973486058836445102537284946636703721415990182704773497211157932223875227348118336638575551653329191903625957202828598269408465642081635498549517507485836010285492255961122149558993605366220637245625704404137366396894497279723149813047081964622493444171144581468657765373005580746615250789305702741548373854120944937259344629818730642035594181586306464727694916966225996302461706390518319184672463171526819221817656441820695326324513949807787791419373620510527942250531795293718418226117153151476390719852206147088997394414219398998437088259132301680333937510501990902643098836819639556385374668161643759695739196812352190393610410083313048412425015169793302752785578212457243906724185920471445045127443254424509045241824761360166318131818232471779245025664825460563087839582052327178098362968430268182862864317321936431190432276454576919019874728794744553937506559534573685937045117058926540906697063055236722956952178734813)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [9367364116927348125322603357756562320640028249929622966870,20365955965808710148269703678579418,751371155035423037050941811765048151064527124280627943,9342844188273493903575576064842641395040622751083416998636,1140483909701354236276315437602861646586483505830253295,2486013316338405107411855561457,751371155035423037050941811765048151064529323303883570,9342844188273493903592857489309512112908331823847720309569,50423664656795118839189302829460708986337048813932712148554585,16949933087052413032946501539042799510962983774,9367738263905247788076610939647605577186198717143914173287,18778594193331924130552430437381946351453754216,528257386564763934650584296903737106787109455120476080266575565695,41966851006979197797639334466582674360088200452905350447464077746573431691,5163455128914794235769871116642930572934742348960167444278701527159694,751371155035423040375715701920380707021097967350141893,76536579590336462058232688552423523267631566008375199004578777,2069083628790577762810852238652679312298971,188998069453249721331133151517747823505978284463316470647957234464244988373487993721082858,2816290698248888870047526829209146253853712744462684037788060362996525770013037553,625342155446715091138887329785736031261146211981866603387045237759]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2457709930940226026713573397235083228917412538466599510662373316548553306681225081749986662485167001956355652592412830022368915377799896124936119877974533113726746482359728465409815404148848689338697815239475964525256810034688079926703771900024008772562626351687026930023821339437158377372032391840014299023160046489867099289150795253945988955254320549601309882538600155074274363620837107640422225698578591407188229256399332193536346771099174492683533729628219015618007791295078845996824334815074212788075968754886032413327834684026149725236457210123209290117250658478471445248193892638681286016946364402253024523702364823791872754488444580073765942045737422164814805683412933670713751922747836779910538934928794746925123509159670343662278136745484854159680536711636723075144384830512832847129210796574306396846267166595874303849274815035945658058601197198454411196106143683566838765130438763000156860712253528620001210933736612410007397218049127694552728596980897590540830534887167769338366062675143295131834035225293916972263954353376462617914978238246692100544108561711681637125458271442838909376936606365513801072522102735652352901986701212677592173530935788129209495008872962936249532273454382445738834069647311890112778019104767978596423769471105836402968913224522436796514880552886185878520547633976843246667470242895789305037580929222946416799866218869850482514654048124543457791624878711883859417779290256007387398189772394071205121005068024040271810858975584414331936617091582796441064236473053638164950280681567142629685052711295152990150928492198230353314341666300903596625777796941171140363015186516842644829974328362364860835670306631109966583760406157287214936392597192491229296145078092476799924198711077070219315531849349197605691824183947546987143454133084515398715367231791296880693972149351245961437802611203668182403633288051922976200073123205246543543720637966047380523357313145762981034661280190641794183462702362465649250540943863587515805976037432042187120769375955200834049382561749169697876507346831572857680299691963271068930835360885358450740310696131757071310094085698118276144739868614837315794025648780970183754315976974581304006629168335048630348766198041721823786930536842438465425325173727557320425562134695704206892199790565913015117691728023768512966211220330544575912661610134777826117295016189474347293900029152030382401674847623562405556890776308485455679893193402131228009012500286061850135511072978350437859105161264662266458621389444377742559706154536569719453437754013549538173470117321610434759446564049731876910723502454326489590651055019873443679577581026691093453180155062361357995530745214378912505751132781398328584699544287671024978627678714137541278849477066246047690953239005595623686689492394907896430777568310288580117192591105)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [76536579590336462058091119123190690528414921662422569907606586,6155232502050185405174474956251754539700564265943577318484,2416686258943908358509164385365,16816128615861229294097287229496976931595179108,76335712334804088273648373861648282926273258084788196921529454,5983569056595755254647691019530280203890434703699336910028,9342844188273493903575576064842613589894327552803565688064,91720111698660036998606852337420577096150761854210,510168286039510346243834217307808503830933394956964477909666256202,166837911271904956634002783869573584267,751371155035423023092587334328806406937925781159892450,11196302697590336547681500529614470849025005028,139584602667798819024999583024934498732802507003369,1949307559272551911433998469657311139321322,1881874398650062631955134830060,10480709108407676409937082033524836571938871192074156054097517002361942426500971129867013593126399]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 43748095193435731341070283647131177543119345459414561551836349769083871359167585146685424969861613191832214248114921498900995228293957617307781377360562655852989069965305975503073788770713838207784820079504091862107617083765893062678167601149590959551761258740711727431615420857281214764447047745327906124659280605688427882040437989150074220236131529312635791682073295582215447129752835459591699309075954793910402101561210544955777310329337283691982352847301150526692384787028819921103038932606387314128806822658815392124818219745652236390704470121110246199543648585141437152419770936569669916524208861963534360935792771411272798174546717152324824635488087586096316955220671220709566505072836301291329111466560894505075247272072575720652569286960647870611971257016048960550818823729706843992325063730383971042750770670237834590303688889426841399463982574951638082801642676096019768067560079320731318327778342641472143958537643778427659015757066285059497297469634322536684431871354757360637025276276900078522732370827536322120463842031979755425472136036996732469673046363291752918930427494158635331201973480020049129599505125831281151890595076857964513996487551807369525744087950195028131970188246462425563139568843484189159243375268707068159410802540101724821181704291210075681435293748059909983159054142753040819024903114326050389590505410326609191411673131931516636901378771872062182686046025345592908052964397842054756783455334520922564850059619579012575170898333724432026619050653252057378902912792534946230116850416866769459535045374821394245402977558328413628446392689088885632805609390643930158002814489412467118915701567420281524930929817558360713913054685264755061729403080430667531912637274719548446978248798030865939526775012966091739000981268555082600707521434416105178097906358557526377988299961181948344715531559219408302649051562680775256593591344324528931279458741177390258658515402377382133625160894112272401626840634476064001707147205088966090839464935838579506724793176306691797586099306815416756219674387700525056569822376038732196820810738634612036374708396913015985962082983467922555324268890421758002264266247819089199427533573644452117821849797324722651964110000131131309370242606143065733977801411649188464142427255173941188075929605556891657077402084024561642485801470195671210588283636913393792603062160791345515768831203833601546827769891469310667346032259442450271658263769800538150693866541739373715880471942235322226665318984106359518661191461304719532862958975454526985940948439355862737518975686131805975024947739593329822517390348592039955735873809302863281086036767431964438482870514196676329173536401559427346890271073624768318415964690779853391330673609782123233749558689158395915694693384879460292447417501541381057633072193899414916634909897891786082116186377696287215557)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2069083628790577762810852238652680384730834,2416681420583181803496097601247,166837911271904953534625478523701122917,2416681420583181816690237134700,6155232502415962478393855111601634990444578185016817637237,138853851849133367566095832778330838409651517052791,303464880954084237656872824,166837911271904953534625478523701942221,16994534577449474279229572975678170421518161889,1260210123831501803335561299098979551556697499750914035,506865827319588256102569697518527443238239683039973686189836818425,1434211101115581246430174893431679382117051209173362106410570270442854088237040721340234553343]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 113071508198078176884263226141392676419171977921546580853725357206312414865960047593239139646457718306767073169775408563924888222400494385444005214141893475615978648096160123956651204780019072248287953411998130612181716745947187609425238819562971501381818277007627932270661455132959192032634427882653695840499038468607336564094077073162266678239734779094455861495066299578716739690111217722775311333046908519872960371773081564522346780506948855347264709007699666197920704321332748758578757698526407557166014733390297829348088461467419289018214871922007170431179447860815367489017317677042837214681924313834704046994905005402862717949387161186599293269255393193311115343286562208342325158708723904217035798605857539767683962097585512107589507092654456324102961572332593272294370443898440627995090888596409284466395289260533897773457695637194808801199923401290447597767217529458049370320050776686705186567487049189832719153465518581870851429520434486098818571091634450589002187655553048897466078819705673807443057185219427527285642523635164693816801184264780145938531330489572854656935342643085512300841041698050714548006104334918459372393698258691632277383174430548273488870957467917573459210192373890214400227210142272666221791979085804449596086768181248726960245804257799301927354651547395876979616684203581253186558164912254015508057034966478469714393894158481074022117622132299395283977569609502350527673636492046366699505192279947916409206474953291105601095727874405581984820448570130517712283134784509667904572491527500028148088202347361072284931882474808162929208203373452139618527262369426777396921979869437425102058757081075254281823895753778865361188814806652674975785824543091330578386068614899594248876980378471520492991319672834675953529793190995611535591377921213135131319509803923555833627645773292843383209319427718753539734520776075178291994598178887204682125232727291177282359586502372220401595673906730660007597259646898622676894569703399460324061050630553209253265592189073162562928830010577414958848932525097241441873436442062530062821384655302654958742905890847478071567754373716240934023588581875335796007093215507325741991985739835986024628008043506876487553017622556242241038403778759220602450893357276139691588672225810890503210607621933173725228809777923892927544717197710350512703946632155715286590438358617585705895121209823074562611801674746293606352358541893612254616150898595067211319054173896640811501119644383637804401464094841726596182571784131973408271130004391479621110236939830975329419861414509211010018585090417250819750174105119154814597258961531614437328761131698980129893998991841300300045823773706978273005531946138652815347329693999206901842203688863634218267906991524822239804906155166161069951472315964407668202703793459461440600815203106834133683922919287972)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [18600188231743679145420144690137780194773391661,286544937588241481199933934,2486078609107508563021204085234,11419348273830513799490136254115273705091258872,730416142239844579942162043755778901673625805491427834,40640933776146895730775180734548067476967020172478009928160051363109558783]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 817281474897063861326894618457107891268901850648615407658798582099881561868749559744833198503192704842541729655333012352618939778776885257880907092724106319828313503630029724949922634447913668144788553481516246090222853394257581636715209804544338425776536974796626228488205000681482089718441720350566451287239659744329115687596769176866912101149179186936650111648976393587147320347713143613662618759061836852832180701564806754729561579729649929789316837534156064534048498627809751377039913872277006189279618485882267083687182760403837652858038788649438374262968577739275723681790374135146513540155216183945933601659984095925681117633694303150296583914467543348099309645118005909969095496412732808490270169047294295131405867458696101077994570892932864951614625222843005682703500055071163719786928524738188236225895696109699145901891834952432012394334180132240462691605375056520020563878203130175318260656406690564757607254051516921556539124805687524914700026627281037560767563222534697855395036183914211475206423405033041185907950741174256229713618476547704723837592180364041009839678796112526271656801688889096172537365508031210790090703992948074688270416010196339953350247356145546339718921205264232660217053119429137391621334043785730115186311798893763901389131235489496277407120531827575053749394673489286109697193416807500595865480209905155856992057393336587630270460562038003797297323288751220476451582416103852577503996384736574856305311785204489006788376696954717905629428608153140067129424259053777201768444038802368812167153001256049252647852247787934726371144862108540568324950468074868354979989680103798259223517020389005893474175865461923363178864215793141441874925775862809493706737938865500381756120232943378105260888967587706568074378219202330698539375067741893734339457760109892887026772008185415346114007150609722634442648217260487970994461148251374335796562954416233443836872356819216160876222574860523221413530923315184383486444604866013369324568944619175949610330020754784201234242360086320546822704586820202627283443676971518792681501608133454649155735523408964819089604898985137809906409009338495197749150946768661055982038320404411667181849114389618441133513021050645109019226596923746381484397844917367596640404939340664564311242441358994571779386844294773982125675632794547076353562304042247870296893978195266922051121400708914889982617041626408016836577989745477101785319521886205409558822753487994384440027582279343516326176926165557428485288735699838124683229915531033660488735116350172939372845450617088491429357730438995329000990227816002339860612712595719456636748820116378091175547187145108871456203040070066805198058031760306583280901974565648968947971944553219750341662135465491323086067161990776538843353725137003041)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [4961051486346056607760642179510262143184450704648194571308600019802624,620405641774751473011262571114985114889596760792099525181670578694,751371155035423023092586720268233779778989064998803978,751371155035423023092586720268233779778984666952292877,5122906617062890356157145320627767866221743770930054794212751843973649,2357250630834178825629524253202,303467536960927697122843156,751371155213888910936372952063881331460980129681857073,91720111698660039108393443707586949761452243049020,91720111698660036998606852338749751601131054455368,5136282910753065346513675270516248446560044947908323719079142572710535,27720702802611981826097804315793783302595350624736480190920453025341135507,42076497016279332998561618723982013872203440263105173862762682603236252413,2270530790007773333181170006252291194510079,6155232502050185546743904675654351525720616340193288018704,1897364678061547543170888845817269311106423525577733250080492025781114913901140866,628633164561357503222037417039737516020240419627319234102073744266,2416681423240629856012000975755,11196302697590336547681490493252514903258749838,91720111698660036998606845079585996782070459423672,11196302697590336547681499643504149996200680433,227087997358997351503856173156022747968374043731007850693186161890141626391551]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1281676402304792715547933191853138082902959500694551527202554295158635393357453439640283718711682018583772001265177751887931613879643257428144798725166034637551228653328381603043441388656740079404320383427188267995652752054552885849163431356171280927135280908918789056661548628503845251480491170639666830380595003004817431500755711397115049057146243660656915949296867536632235188905864041723729530713390919095215801761206357442892760579566032670272975734610013868385155166230358334824808973246407743543261019207980620530150800111790151380794694336058752339368864123262169237212716666811355981231236918113295158709079174876316605632142785774902216029171519762104859927782150148161793079359560871705178053233510476460943744512491621791460355674818223157213297657846112487147154188269070100461947532368805677770378690886622334776872964333071813992807058812975871077791045546014626279467977476410552512483129933212564859330874914094202784931056210336045045638372499534297548083163317731322595028535680770832351890055338707431829873174785962420565585092501358968431047867365481726095920149081959720576727812965729582725701348523697425201771813688071988733741357874232242280274387410311678653012320340448487889150584491169133637101035613674607889423586887642061582300423023113892765284467979145364453636108037810389499028141285752864034131960964071218779770114303016123379254046809746799879157288824256660436791214509362961777972026403425948083184636389517817952698983857488456829407765848306778971338347695146141843583360074980771568085514494258587541711254140645248788414808406967136094855477077718429043087335356739179188220865245202244323898580337541817469070986553390352942439027346808839673316217872239390990961241396030498874130272771261960483208243756817524385863895138321856746366330361199668543845009081916577253024858022056418623665476228475899249171775073063781861071527510377997361227891305190932530831570226764202521147672050909637219210660049508434975511058986098497917823739276142597410471866360589250494776029741555410264674646690418110864207334404396491066620694282966183625482632449077070074538236522431784045429024623121859531016857917512373051494102041958594735892148859602709904909350744968612269432584028403028479331339909400295306437730636202621896265929449513680796133896579736968247000375018263574357092614191614879820311866846216638397822290590977631933944217435775761623129908233104793458740674917772199567502720270674767192016902417599536047852924309899857041109937432537051269290723096144305219208272532582442078669949396875931346550826353203478889820187255851071174023301385470265492579433405459204208757849180534453648398545694951991670544914526443693818741156257072469510744102135171802540393740934381698159831890491517611360461352864596539317341353105928420659116686190917040546665925157243228672010384799171870984)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11419348277816818493845643407498045846177176765,11196302697590336547681500529614506043329240285,7700008968465261047428721792216949757680974482077314374928,303468423089234359006748000,166837911271904953534625465320703942034,295012140097652765769227667,50423664656795119998926067102960447692657626925101144192507296,9342844188273493903575576064842638976893835616645714795945,7871648469042240599551562918778345787397250857840013663662,76536579590336462058091119122704120671853881516134016245226945,50423664656795118839189302829542046592633626395484731177098694,15239617546176943492252991057684587859968418794034897387626014697243309848465301757394,50423664656795120801774684286139305539801253056033696722640351,7079788370289319392,864231978819041,9342844188273493903575576064842642604114016318299583700474,139584602667798819024999583024934588817988656815611,187506099744035741809107391302953796194614222232060094708652631952231702329866551097777663]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1395084431229202437492393767080978598778897728162640214903026482476870561921041100898329466065205928538647194812354742364446201247775301190987989148873993251052079418584335191959045949183415766666343998912494332634971553910230292964074657537423582180437400925809758913242515454727018138655097288297210460675823883527391038760192317750406128756412101990916697194286917838812036599667331961640239826741371757737868250588297059929798598130621986394927522061081862420457895624671147416158573133951688109957478973698747166145898379914342020075575485164700759279447439120713117075096685927825642672720301455011953612203923190398056853983243506172010500820012564151730945798786969374828941967563053027784464170329573195369710543548590297351118114092238251229590569010088609753006530879928224816070661643254889775322845720473988855891658179306592657546346732520547776136738025420880048911654806535680287256681828616058300255377177950988674317912095728438633443166813937190266748672236518327113499708894064170955610583085809370915622002162065272968597439419419849915611177864565076816807215106056916027149971641574769040222223666600036236828613757056857887511362964315459073882759671488542115549804556590706971077074962368312415343483219035961165737871868600267101246451142827187900143047106587287363838419939799784548230686437651925478678681559356714131963978227791055196643603894158547247481256592788882914368640501485850921085167318380799113710995511757869583529815132498442053800239260217071150076591517588968854212511722730102185316993363525433057455139431436784127837211376270426735676946156024182529858147853634126838727944001325087904844267030313669196886019576788670404779581820828095218840454571362204369589556366312395901521235956273327466911902529502301109983415891495305134424317524074306421962122212370498050933576906936632329170262647875595836544570009502813305911963707844866268320114674265607703384467720704969948386252731181052592937843547907624325774551796118165175289050036467394119221331751225156572004579836590811968819378308169662498193827536876063844076845888878115892666751970626803157306235634552587110377324512175441440528647626686216277720014131859993594999573449443423259516620955040238376981115975127824987417470587963322926444678722203842947455506191154218656628514434779061032391196126422233156712648565903510986843099886976285235384253232404723736030691838634701949819511129123629587966616764888353721774115860217313607534438730350946066177221297489080803277601959927716470752408906721286913843865148456431409354130113369215923310423652235401629630921880745029384811439860996518422956612328511555457377053854628555730355490288157694012714344981623849994168289020773248294148276747302369792094685676090769190494679866334658988957970074178246025613474371175731771641810265721352155322457076024038672668432834120464159305184405448)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [50423664656795119909837435808633447819970264887607105437490753,50423664656795120801752894250062880787943484686383565690003044,295012730393388355805142638,76536579590336462058091119123190928212902464401389953303371591,6155232502050185405174475443059264154883901904023360298840,751371155035423037050941811765048150433996784410746786,76536579590336462058091119123190928212902464401389953303338940,1624353849470522869369565306814,18421782270155434160287858945127658964320739263,50423664698702584215191518046487353526957330028326941523173315,91720111698660039108363733144577723044815502237636,91720111698660038702507545381475604285631835332592,3383874853834470386864764936493913273500388833976613900020822014615549,15239617531702932256705326780620042764403240025388091344259681640405075093661554728959]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 39453334037374854891400976642525188948076660800225194388911445655314790934805652517795391841680437764643077360743778010650872648487746962172765299804388651204270763808142496772953148952244678484371357876908661434978163636727767192212772151436678556852450432695645209014830430578930127183842770761293566641081501789800290754745641475367459703088046201002981980821142584101499443181533468290245182102450627308298184468235084808773533983281327607050332525563910655261291757422639774054110029785784751054035597938062245886478499241097191976581231865078838111718910170638059267775746431308779558746607794797920529740884336107801753304379169477049333846776143766228842630597395983186731961581960820711032678492579377379384142411640874074504191030535882757074721839428531131456945663784625825668399232630634025378473913172591457458858676523420291154109167055717765413838452762625088770769151584382158723130843446672950258315721511436200058057374933549422555505264335848640894340325619224143087355692381003716480499859497713814446991354995901453007522500438337228274384652389161165151399500883280573355957050292646917895018559266500478971183839034890555865768776915732203266020079696145690113088514715818403463240741767442883213396178035437906901372014533659758413696757081361349429486429870666182662322254925845755247427783296999438252890099513308907668334777352490332614784095442245247064519513120159167608502260080444445974456858274664539451730750302184291187628385443966996355707850652327099284457742272913717151551364732248518601281829781787671184437106019744209978302351179554082830088049340349719172516257376850611414824141738241395713900860861597727011377729081762387713111655371313048508509104173935817997828140990861794949409577425064512374462979806293241850922139344043525154552440807669523600377428636870404932153626137414066525478985646608779021233486437147636219677406165061858769905166073119862536388769653485956759649599719812612280121892504940293048606521179623290610609527585168218440699797457426607792253187876431440948277821036729043455266778090294183942977014005795094590001191594476623698028744634536627923277635206666665180958559537543882790822174401142411423842804380967079694151361127834435425377246214359730788066977791629522407919010508020920836952143642485111531505008074316126491143859432888829510317950378655844272775274275036041657598476567899657293327616875000841481261731181510820634160224275783950952020519734146397649742102114395738588889867972678201676690663549207288913688290581998131875558184712500345587266290364090551574050639948455261385612305222563196474983335839118765942230293983415897976434393922381357506136348753167323344057658769678125352796219306324858322039641669538935732824836438115606786336416183184726226719952165834153406395502381711809)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3951620676298763822900827873347,63078473469667418500536088921841559424052285713471135906947149,1001888332163498608682044671988550079602787,303467536960778163541467427,1366736169139445379355651920118941880869195,9087599114311101097405150842478924,16949933087053467807433187498917994080326803789,6155232502050185405174475443059260528106443060136104616287,626987660004036297180060951836707380937868157754934582473720750448,91720111698660036998606852338601799216417153180017,63078473469667418500427186598129384695118552902023300873019766,6155232502050185405174475443059311303433606746728980996490,6155232502050185519521315321979274453963292015683162759574,91720111698660038702507545381475604294427928388006,137392350211813763816280556990165714077307000086952,751371155035423037050941811765048151118559322812899777,76536579590336462058091119123190928256424236683419767710605782,1860304874364906260728033948098231383237565059574812176724874813837209264903348709,3383874853834470306042992793842541089277786371133771729918504668684799]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 7325337401456124745345121736339221155253516233321485960558792603892019693243441241221598842669632490389109791108135388886920443743745159257146458011300777483883818079390510476793348632795829553040342435226198007011689960567292613461129969617587791457632533100510654750203218360243208807492106554848942042243636378365142427877423262498636139522516073480547298078617457009515032529633829244818118659463501560959591892902637965969332788512658855713351585156278375603178194247796599457866948959703292531348654639055720802043494150775772135395087269361593878148557731449928746172658075644228295351287306071859169081372852305787297672874326627663167676639838385233921189737893384717884738609991149911797108950961803979316193381467819510664736696290437646864763091558380232896268293503211293279373758411835397516466364805953170096178061797650152687941450055228503287835561973414103855170789953374370746706183764489659798905523887147268590933158992676217356999560479458983626420102277612670526493004606806064317575900260615642813861610437348303012937682252099048554578327544511673073360990076938586689105585491347664218460474630044238344984307375595703133689241146958538095279699062380492913889932170413537049963142560930559231273300965168835354722085212391011949851248370912732963030792573124179580685955609749918395445365462641874065515751353956658891061799833072458041085553161992487276864968981656453431138620217693435181346717500428028820047458547564518961367931649572141171270239487319436980906234843748506379028367235260627486973039576490020709975411233184993442736585851567724451981082109798605790489996569522035626486426943542481375389337079447788167484668216487336679026476044168823663980530945424164367352090536303633023761451938797347568128248697921043423752195428768779831125088279037555399952018706828809325421945315810281578051809203402116395591598867074442100514942579956369298554744586796285456673965672753057414052936795861918915842611868627464253914010260967206435642074586398748214119571367458296885116501759163323005331324034590618231361297497033367417913582562453303049345654406199821750411982069218445924365118768497253461394258820173743788323377119516828670603736034905200915276764437001064205227409177776836820522592878369501878032696286095764614874141751887830381966420321108984121758713518744081948029715996545744196323042865507466891249021325320475862793225382198031635767057500336957337900626546936840151410492009226273249877258732670166505553041811304914270685562723409989978256576133841240487735253115201718426593281177207227822824725740125544221775365130656433749812094135292317589119946904586515847776198992999244118912243871704538326367575898851562591500235361161917994951450436993836900510065149179335483973696933703559084671840413036418993371578055469337514369828)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [11196302697590336755677190598324658727347184327,82964331767372423160258967492555548908803113166524692403512022,91720111698660036998606852338601060621678606738178,14006234720846370778263786725972217723735892860,76737446845868835842642766706741758525841799650201809345045412,27720702802611981237556653783001598298877500011569931519354942153840059391]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 40773428193989178302752798465473581250343021036585572336668661769278180309022482078922294996775244769858902045199343309725342686444084149643561537700711411471360925719591813687506822646991802889286558706919762946381388903193394048002141565823132069335565167185174313603467778293711697015365573933577097897052436150274581608639055168396012076089522806452820082876907705091172840605519519579479331263904794874679092911470698921122303448633335963597219891144485128936942866813103271182249517942185701564674271157005840466751518884211294464979433266691570967665985513576647367682389365344574357854410774554863206975423655990030658695452441525916577972371499070364836389282019274661919915214344649961107018202318842432683738393418209321442410503879660883517533919633819126348236162459873543366360811533544938107202376104661186246869384355143362567611954284235065482123292061353863798655672582921078717086286980948849085494945666734783705621950924727021079521855868874182366904275834277132097466197310404432656909279945221885271087547468738506105030770570186184360040474365268197725926081987433511526097645319751163305227866971800235335697921273808990571187605587219771114024711807049323612727607644189854746533888518548705421140997766059986167600571265147175510102109867071500562988471405515047769576465598821065545418628983118780833631457939005293784046883017270769436102354783827396106806248433434782430315125658773242599373068167446948287111779850369729958325940401887384467321087945721730668463970182038020618305725478045399689731184159918877357527387632661968001049837903551252943663280960638759645653029207081722056311605448302251934608033650429090990222032336612783837599192539613294806112920136913626282540354600635257475104934000228374053257127636518100356734097198295142286773434126227232372945744887694095010187449401183788970217984696491687344935361216322201594809811137726239410686771765880844235799801620618396401647344679700839329536022982299774698122382483469230792042038515910417888025576747655971800105703746368232158924095013340246914913104742257339091947043764697152064383131986608688271180082134080493286083232768597495789363446557614542316858565797000476731509568091631955959273438039655100237248673859746613997587522850771999611982601142589207023804698854014068410836028039358780538906084597812860221405495271312758280930312036564327950927319706167486446525043994632402117553269484207461269702063988932389492200321205948658079339653727655332178892553490445700336327043151907783871664161501598863742830082556059308784067235895363018951442665396567746899753122769770717551743625495868585178198623042014241885175568875235279998117311505381669818353746795507003616300824985969170763396811649406049615924946029582869685719078770842911361010502642475420226251897472814056)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [14006234720846370778263786725972217719440401416,20365955965808710148269710121788603,9318500858344224601123496079107316206515729779673464530108,11196302697590336993387068240002979116636398783,303467536960791357681001681,74445774233431185377119003118363108562,2069083628790756037063630436075008914253137,91720111698660036998606852338602015490357558371790,84571269811631413435800929584409933726777742947458768413550036,41966851006979197797639334466582674360088200452905350447464077747379201493,1125518132935085790393909704915846908735501900680390143]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 63479634168828704973077896647224199258964349269442493583831545985402523164020319697276306393983757125085639656666240455459236232477538771560716009203907314237433776687455877050745315219705601811848354870609611623931339064418121042365082737510440260207825215710207926645817928721272670220289845355904070420281651006814434359264760217845627511469274264781522652727626346884566922135235788733364728032559357770438067481085383230997119653997089229693070202077005548144917812736790973687580362257043200832369764593701528917534695452989987182380059504550974893066980025420969483585757297212970226958028015407368298567293077220164866517304723395267591098433377990819423799146911225872431062149607026936354276059000196754309581344454440392244961084983113418182619170151104706739830489489076241529232727515741783860543616340868028865515659177058625228963136167804450000339308012334246191027737882979528862767180036257510264405898178652634114882745462053590470947145359997834593716718437196223362953358115530144964826574668304293198506352239690699129680164604011457096689759737738436759084181576236057528725380241361298914914184260452441433221806194922899929587162682453566523148887392595802230768200689178761597728789850885443814542454504282032632944607881792040273207104393820521401944287031478311783084160521916795603904838657858580211594792419538628465852530779981263953669936612696391715642872195439173725211698735051469351004445096140631117526544243046455003697621013418780055042958101740716416698206138047738709624678959385438590986871863716097488099282022994829155023741008324600675943154208948300638046476443728631050147343777051094514548336859212300049156422534320387684180128615035823389235608273322385135503381091384187214977597885286285523189588771274813241840619252020515516036985089854193539337093872457593153310015561435405584140896430910733859751123395524586444430005505555887953766859687141364999932803725247521194977644041189246004332170400219027824283229577380980592518685668758230164829745515063874262190368029976987984617714732412916522360178537419990139118740063407206671051847254799812336255528866416206895115278071112287773057734471941857666052290152734672524787058882681339710182177212581490933792615825833108354917884986289377352533201502085518840577084329804309582835556463791097512219362446464592518336344144768640581706157713554758820658703375959048298411399502032672310140772244866057863015181794154539272166752281654052186606230014677599341100425525062649063957843892929445332798989070653125486245940309784022458174447213792739005185449696456067643781047264687211567883054226798676432611056062740985286538769787031709356240448456070226754284416557100036020459034605903007596520483791328649366239388179370160837571190251675288005459682057051501157374498892975101131995296054296514208187966710338912694414991584496649)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [11196302697590336547681494330391479212120663578,11196302697590336547681496691574720646943794717,6155232502050185514076797451244234854720189672167424058981,76536579590336462058091119123190898545863293888342965146543801,9367364116927348125326592664514971696378180926389496801065,2085417182402961083309872417231733788403499,20365955965808710148269710123755308,4179298599235668756429489908185567264681080586121159910210395612374829,50423664656795118839189302829623205975466183109876148512122879]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 52525124467313961438435579035096003401627659066665773697475634910876875800930118077166477580021588232679286179688617422180577968427414907998671387520357155864368481513244512933204984982042881689859400106549828546568389521310367075464921935370765666900526430201097832424656231875571641847995115773234496440885451320342362701940684483052477411337733953344366786193132016222532902416257117673278891961177804345533835580629229739842198473519004635355709074919702944264526556775700871981583832524562947102052934151309932228894113441848201573107744173983302857165536529478923842745765171969423781480727156319775384220641776522850666451180307134367981233791026844002078482025886658496942429950052933080147056636183349629266358949912217521083718087999345283787414977912988372992609127171990136846411449247147004583058557771223724275211290162253227971383904761664435990800057025459467422757834284701132379087027557073783716391812236858225679357400806845451542692019236716739112353311229885508445952406819923285538012339743390847707385672141705108669219896712246438260356884326810613044276034468128132294750609795501974408255865209117107418850334879538802077460745558775121997804536613001783989882799728493866341608721852940879962034472364217485768568393125909809617126478100574643446785153170341409946953335612999495873450587126683242814329833481050259457335226171544389945733339605618372372884412997443617268624444040188616419710365871984566342200375067287894249429446817947852965411029759613388258714551773024366017578910074459068755389121238371303401276303499826647383608927178588184220781109091757676886320040879281204736046286837876289108957626783666786092906318305096373092032623114680415047786751629448585954303167758508996453774629922511344788303166767566764001530208718791858655515708302942933680438024786092115697955555066628813074458605569286625524839756422245810698194590440374933112142586042827805952235532207873041050909422340838991979812137095130458225039125806726138756357473772508775760753329307778441877503968660090106944242881177905076484848093844438996363721132913323527558078527591412805266761317327700741934449527369924071241363194348885717059420752897869898005191125961106513017206221202604401436270437783076608787761584904507969428469676453591042130085464445588213281299198064941818066704417528771083450373273320627612045151098188468593434657719973672162916170335976640627832850629571285917768102389923229333725855323707518778944779944394508262248482632947034230652500173560544777266806709506994871501355539495416093438560864976658495438957888941057179095275983922082567334913627837949442490771173749542067876863743589374567243900271522561147539475075397930097044276799244153514680985845121807925093060039414950306916233173832988192278588051420017416977891597421477528011598681166823630178195257)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [751371155035423023092587334354201080381609473438378015,2486078609107508563021204875356,139219227258466093295448661816754545188796528060577,1393963412819435851299517017501454915332349,1366736169139445379355651433604838873360656,751371155615291429489249272735158523610787108055640403,1393963412819564607950723799719378909817212,10323641334427662772924918162129683410916474166330250389885,1366736169139445379355651433587246418586032,1366736169139445379355651433587246418553291,93546988837895095256978340829827577295522952309199,11196302697590336547681498315626793870051142106,1366736169139445379355651920072763466574335]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 45788027751629560647118918899046239244478638528309723192604091621395747423664000517889873925245405088067512599029233931977237345104958265503534961780481088112556941198941785575705204856724557199410627705814061062422244108874871145633811843447507679592685711381866746171896043843250037485336298590580064188324307959360387080880359754576114313074291150497343765486177405033503937827350370746378734567525549237319642796571491349525746856884405751481164346390448319823018624670443570944994539774806250477790343108129975964003450715483295918160407393308420988874451953358046672526777241057065448545299015991642238339528917311009354451354074404606102023570584521757075406683625030148067143913291028820506748626195182174278289933810214515907838135229606404163872059745377934088617486542613318832808831657453351288234250381021727039880741069755297033543446912731861213256388307103067849917960608821088754476702708651142692761089507845605602671497254070961445928183278512997398893647728166289136598025398979650236530693895479228447478438706698917882289946413106823838653433611602112923884057089753877647415147428590236406027020978606734644129684674794286313699776919041617742489035478933113729802947042079330659965162413940984638631380277183991113841777994777447632218551595740462555199890926072452691466664988493458985789529354527424588472659899376999428013779341958328594571139315491931392037558942319474686623357277373938871764907118977561273580558894760397679716308971065362974940584917748602841861170643456498373349103011781402369785465950649905482828591356100300769600586565403429135468377337846473249171669743027976100863479185168555596728912224908398583500629588765382349577496366311138748479611867123183129689306575615929877617063842015827358398420703039550326977262835203089522784402444090894622841302755040166380065804624100397421033561198587573111170780432621569125720422180478305070418206651051611791782364448469930428534655616359023882614776504862722862588805797887065444310573168548688178841942474940437764132774341970877536324373477296766728136273609410338602936644573128189439116273252726194939949950123994008087373418955139658017282551352364279005601999491463928302548981274831086293218089106094110100016960055418090882980928685793792180417845915720413434793516880736158552542451552675945329482895989869242420304833494897369605203664852576027791586243282487430210580000135496633415076360723238927252614636582112048132525998162198011244353090298685682138775775590010296838849116436801620731526808113872338348989552256836369804989593258352152946270773377975802368541682780029810059975548319240854222351765339765702669323183015350275137227128349689168505255580564272206926525340474399558239990477674324105246920552403224667914991653368449215676153708683872038850911050915411183326095232248747947150358220)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [166837911271904953534625419139068193347,166837911271904953534625322381776186083,84571269811631413435800929584491063384540033241872637158320885,166837911271904953534625339974230993751,138854074894713594047843928932627468662314907364193,12683466113043233683388192773898321861963778697883780790603613942272867118297471837775756799667064,11196302697590336547681500529452257697408478155,9342844188273493903583552893339017700764933460902934965216,3383874853834470324008502518193662491649012823776555321260832581905407]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 965380557534977772159059046489337812925379631188888258841824169910491673691386964804062668070076754681670382692928033946766137838321924206176631158350029693579503471430994237262420527349331856081365352778516639427383381988694818499438656843515635685594717671589903766355211156303406708925308065215585996999474900803184584939905423812599082042611037068620282098575980162205164602770135258535053470470104418967747065603659197084691464393736465990402145712220585488121232475205360874029968792607254015388483196642111620254161889904201750687776842609933079816211871214957212317036617194826897896679267751600681800555756489977874549317163019391075379596122349278398633724473829214690434261828067276153923656480457187763940195014314570421946353539226084085039282130509435387021010352165344512002919504153880699838437955070217631682039987959661150600636004925198085602318972660608680822005992371912871474508961501303348008250249222242530720211535862965903353366742164274463144451070281543354311857365832965792721095220765263747158024368395674335449320200378198245121000217337566830578355646808061791924529859791958169624933274575851118061896605189782536126183969052264355935976968093956803875696136442877783206939625396039621272862761692297605578081135629875161993520151717754681203377356648815893591845091596195633265717968892032097595203583259354927260797650385488835452217292946903011874278082203128657612401168949747217046234063552251019196291117822114751541780153489003246723775392377630013981851049179843176967926382663642728995242778136140216371379631105774642948713412526154636018670728855687661763894205535828036401201789153545290754140409801163581361474081440632055734848817577476271386270768898017858726368287273216984369336377563817858448554312032387234709758261838664781648426051200563689166918778483765417788503688965218151557588140951663802065627940890426272311086934940005128939231707276573794549751022887097080996578577708501184226029070895629498937794791058236685561927543754612460227028934942840777043185740764051542992348777849613055670406837615960964237046799946131245132605092275697019487735749830293483946923665619069632739032898786602645368814222770153529690688236258757259546570904151143624965454932408321033554662856357513183139186206336584739555292443728268303792318880963604461119120813446148441013318588502560821472684986151951244822234319236956436337099953291425978837927882673131429742488509174406486331273151671008408117840733710885744350493819340546006240598916590565139479667087098687702215093220404204797338327568830970436297752997331080819471965661836129647554060416564910169595767885867624680815994799232120828322394039834705510133605080137522253054598398434781609213194105326656089854392053228882439871955976302390121634006805272401857846785333930961613983015814736244319478)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [20365955965808710148269692673584268,11196302697590336547681499791582505743605722266,751371155035423023092587334354200932807650286155492564,1366736169139445379355651649856785287113954,413070661211771572450528656640441401869730088602582680699076537631,1366736169139445379355651920112360917593376,91720111698660036998606852338158446872293551893854,11463949768213879740128714844061370161569754478,117296702698502549522393389324683017032774486289785,213361459279444806311209302884582223240,50423664656795118839189302829623176261271378567552849573244362,1393963412819435858559860661326902415486419,42186857546437760339107270823030978524403487336429723348944725341547097558,1366736169139445404745750805428750903963130,93547301091875377101781602964125019828861932039675,751371155035423036386327813872589771314300674492886527]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1686321147358098989441139996109564480055353233272061465317882371786135985120671694159493738802860024867639646706031437035241813428714942705195954671765519872272018771437935645118086788718653461749881200395844377767561436823428632346858233702733450647773716963377518447649714184990759929591801140042630076546146450375591916030665870363878979989806090314029409855122556594297307034206757261153404099009010989969004071176139840238446122518549634752518806955942776234813714439767391086940842487119005414463905673572912996706461306648907090293121962496303857850805928159055468394445455045175062398745711939265879699644296843668559168200070170564673012665786043795689979752902960294787654012656777031919378124243184092740303153243985261413224176097656503920063314919561947269080240251711240943467543565603182894980144349927077344514248533825525107093846122284086350197035400086877944932157873053269505858866557546698889971038710768528765056499967199144075255351249040775153642166284898275876934234991422722845002883907221064156633214213907912595738959443675851481511006961010695561946059362984596923101874888857346523132216577876201372517328558337102191457106965976870403492992004843921527462507722441516555351263801538625293835042955700879167256741091150906803605496244747027158632701067288004109811800852794757945460018095291213301866424255851637650038341048500264971359276434802673338903422728227664745215664370584078561055911567787684622602178129085490362585417224837833791925497033629886596835948500072150199399883176989385273166858329271499721077262669208511996066763416242015939898895487140621876500220628627730973741016858317055617982248571293860163065976565247715868221231914490738954042734811618691558961603011034317183781176378262911093504861687993809095527528339424194900964754513036892600512274439178145499037925903910673176320830044597814256922216244724073518647301186198194910792495424249932742818253292318691791789297399602468710718860099645992019033319088839498021410358713970293222945232856033439002294649661102324790372880728072290715232357285367741635233402822694201795093757993068994708984028797263297447224370665792341071169687688563330511207974330564390617775738026589322671815749843596126758960958610322727236469459266146637375782451998899840346551841863309747294165972681642577609094029534359418360215399044686722297901297721892803701713093376339761827153330369754021987983282240800074212689922728099656918061663911139459301368224808119597132335718472859872962656397745831514481130848966016660963038334750999849364352081666581186789414627709500904709699800686089773452097159090426944160365199376887683728551928157682733122474462939535951308809018233042718777642148806422785813667045182484992659481940406669763629577618296096393461580904946030076561310807929366209459131725942047370705016)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2486078609107508563021202747001,2486078609107508609205525900922,166837911271904953534625337774670507672,11196302697590336547681500529470285290594332496,91720111698660039108155737454508868750545734299483,1143477065054607925452796584140263413673156935748677506,11196302697590336547681500529470285289519771572,12283204868329167462794014121636275623063208057251168660977755550184913533998464826971827376779204,1860304874364906260728033948101222711936746846073812110039302385438246964902522879]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 39913102101171146704709843017710808429224027428170668357989502660575388252918623187327769629250736818850948683122145513336963590175716828349904262789320492526956258411291549132044486862674032801393549092764668357454348588025178397397674191678385762145373963119270995185323367012729976976594445013730653665130764061521564079719100073304090225162479628589553504531359718376374791122035895435126680145231547578414378628654139533558284664527137746018306914599087407242644611672600171466045638819912516145679765654851075751704571507167671854658432339175576348596536744498519692912577262822086991831972778067210973392619838994086499178756608730275245363418214723123208874479252284473742406932560024234315884699135671560591670504267704435034321528313239227049075391146398574808580737312916319594327389948768590529647019075442337603733308634634543399677220079472461028192076517204980657443408605773759877764997943493532755118332273759749552990008869950060130871998276756519754783807921840490001025965455867570189557987581247602324122803412867624019591700860633499451434937822308007197513507367915705661854281323924437654622621927132522288093800315733653069803253954081938768190938688457689384233492650332401073979048927336098257887653110265197428159584706693345751679099977543906292417499494254503421307964320313057404470025451939116497430786569159960917079152612548025495703006038998425929656383037248825773426132626917993104347081461950782189834377738216054643316768748007994355598305958997507981081721472855149978876094074451122853442264396456485688830818185718463926162802878522801130375433332428045011169369773546876485641194367406917049967320814337860150080049182702538657605306327986584844252037059634858178769713605134824771732267726181937336010567031489254496002113839494695151801468109478608183631692213088482515043919044631368480354346087213085363991100191732888093092779835620402775201145500163965658467900833519605764627730283254161680038173339624954424885951612330306665599525437799653805381518836838582056480465754103463171820922512774073741210863065995208579478366150737032601233880026361789859183464026974911272305226576433998069283578871112587546399667426690820821789480596503523038637895259179253344320295087403311933402136884576333370103111937791089469577671289505343798487495030769633288088325546143715061678528956457013737752357309928725586715618363311245505664104600369416661099376530786571244318576016362853024547643321447135887208130885094221235635660783836570872379267805278893471475869217402013119616498824255848502452056164448130424252382085802476109602740699681529257919575550398955064863793773782611210213983930505763709788474106574141792159744165807782985736326149802475228233329764540780974535624270689058600441018510019571611268585681386713)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [751371155035423023092587334348154532804138264067305520,20365955965808710148269707707445566,91720111698660036998606852338749589359380592062903,2486078609107508563021202682365,2292312185128857882605080073948533496476159]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 15513127564282681785354882685277481081901808680346898845915702687226697891957336473049917902494126994130467352890134594667386494169710170179823804068128930901672618148422443833935557903746817919901380901240730942948089450230337360301760193799162422800576297251743355694696208137796160326899580259107155436628167787028740342421419569280406222484831022014903296013115000593244544888373577841366119810573046212037832164479763726395784660753434133185909476422633222174943454877186304526728678074715741470219445317022950416023625523655881724773447756067537390675604804559885154882476002784756093757524525008104153267946627913606134393435164392907790666224615541299803682111719243877812777303296942758425687513111141276476043270056275562400896738266513138742551354508757391813823204572534809486735660700905885787708945884395641726380750054687606670939575957180022235820758917338264032489252841983728656866589380090436112756107119268250395511681672966758662890436427724802657561001707695864082408991676667665289478393603390942421770076312837480668612919202799992341219111773060746628299310830671983544461578536566411243106030177431975562999071100128608414268302322642983308278158729119915133188565660509591559220412709567088390761030297659765965353111902085028103826118331344163389178113861696064293124461677285328443449692152442370975385564143164375883328621265036001089723209434524096508943454417386372488308395252221752036699406074176502523982524208707491610611344997545846274053968928451301872941799202405744782040274099495183523367228844813241396072451472612349080634658099068496483481167155825999600379973713074956644783779147878798930854720255968920543964735936800301749336218219223339400098064411877282373440798349357213990131244714891193452843595290816141449561108532560692798299606446517825430616937311903572698935430245341809138013125449260867639002352755348824093718808187564297106752042507651000892472563548966164722777207398714295908835229266594746636423319304182116462893416820516719416781128927579363165109720011314559473926433661601953522503959335077844175477569613372937583059660400543453692323265909613077711868169846691315950410853377330631715285311255712025312958117543402680794529992397906131482831944487482409764879231340421530135977812128096386798593780963098167507638269265388966448058533513195967123955345390798406596075800950202275931211597991427240205272911160108307223709326373668428536647085817304962994325805242072644072034549725326906985995122818576704440562828402290762237207410926620304608869490628877009451918504903261597805801732255771723286779167439319575884306316363102382023115393711680287374795150236105042874267258722171860214858711360968239476287764726755485537400475439646008895020303567613900159274087673758472)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [303476392713318916384453495]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 376 s49 29184 (Replay.Compact.unpack 376 29184 1221783120309424795257548387265920146387791834202986593471152588339154635266684823991090033397115125013129035405814543260283373250109189025243656998328174099939651144386562866367118512993341536052265544686553391271418495582343878808777979007306732423236253446069800706592110981017213991427454098845802626290835859849960364130967548015655727874869262936440177025582073885233417088925869249238331512686689480097972016796676639053579851565815270129700921157793466298180631987263763293706053646616837848025576834414080266090049054508013176966404655717739638073997622104958229957045058215724503811194149431701722970969049361560815198853679210656229312379692217517524481444816958591496460348171326899891632216427329103294236025609666758228741843408868183940320003869324789366012697853924432098597696330520041358948437399237063116360969223624597590146756224770029644444931722910075299333975994481885276174366688996448748919781329128773613246063019584694453998750728858109015393726272662727990219811150574336426599169933970034249541181612071103131606848459562830876856206597144413683853938242750568981516659240540950339508071318443056181969463517685179963844942390503591682319104385881337012487123302950626868199104068440397033749794014655978839160614329520269371152519039662769887076799153663269110634222629606606098509261395453301491017386926419472058572197564015341321732211176339507994375333691691899572832056202869394398484534274702616687469599581809497358381210956357678200762119783094913650946297402401821470377368527235005161133163131636984581818216630726740405629442568921435007201826291753196914288313934020895081405918954499185071374937033966486938953600234452345818248266655463696797609436587376643324081370499022938341586996017275183137537704714676485472502012556228956710325771684479456790077457203983900115374725153689003811545545131267622749283372154254096634433829893033910273100275942982455914188883827180937748279110502554300959182265394247970708385803135459184371622152449132006655863478515106364054068743072189812195415550778618804223776260989)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 3646772342546729094165704764542998407595088385958944494966640577306748256256 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29559
  rw [show get s50 29559 = 3646772342546729094165704764542998407595088385958944494966640577306748256256 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have bit1 : assign z 109 = true := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have bit4 : assign z 125 = true := by
    have eq : assign z 125 = true ↔ Seen z 60 1 := cell (x:=60) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 82 = false := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (3646772342546729094165704764542998407595088385958944494966640577306748256256 : Nat).testBit i → i=146 ∨ i=164 ∨ i=210 ∨ i=219 ∨ i=244 ∨ i=251 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (3646772342546729094165704764542998407595088385958944494966640577306748256256 : Nat) < 2^k := lt_of_lt_of_le (show (3646772342546729094165704764542998407595088385958944494966640577306748256256 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (3646772342546729094165704764542998407595088385958944494966640577306748256256 : Nat).testBit i.val → i.val=146 ∨ i.val=164 ∨ i.val=210 ∨ i.val=219 ∨ i.val=244 ∨ i.val=251 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
