import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
def a0 : List Nat := [11006676994,41075380228,45370347525,53960282118,45370609671,53960544264,53961068553,107760998453259,178129742630924,354081671974925,389266044063758,459634788241423,354081671909392,389266043998225,459634788175890,389270339096595,459639083274260,459643378241557,50583172648982,59379265671191,59379802542104,182526178594841,54981756096538,72574479077403,125351037210652,195719781388317,125351037145118,195719781322783,125353184759840,195721928937505,336491096739874,354083819720739,406860377853988,477229122031653,354083819655206,406860377788455,477229121966120,406862525403177,477231269580842,477237712031787,85771840229420,94567933251629,94568470122542,217713772433455,217714846175280,367281180872753,376077273894962,499222576205875,376077810765876,90170423676981,107763146657846,125355332702263,230908448968760,107763146592313,125355332636730,125357480251451,230912744001596,371679764320317,406864673345598,512417789612095,389272487235648,406864673280065,512417789546562,406866820894787,512419937161284,512422084644933,178140481818694,195732667863111,230917039951944,178140481753161,230917039886410,195734815412299,230919187501132,230921334984781,442057099481166,477242008506447,512426380595280,459649822396497,477242008440914,512426380529747,477244156055636,512428528144469,512430675628118,24430153815,24430219352,28725579865,63089119322,178141555495004,204530908565597,239718501879902,239714204815455,459650896138336,486040249208929,521224621297762,486039175204963,521223547293796,450852653797477,486039173369959,521223545458792,208928955142249,244113327231082,178142090596459,208928418009196,244112790098029,244117085327470,208928416174191,459651433074800,490438295785585,525622667874418,459651431239795,490437758652532,525622130741365,525626425970806,490437756817527,525622128906360,208932176760953,204533591281786,208931639627899,208931637792892,200133397287037,244120844341374,239722258862207,244120305373312,525630184984705,552018464051330,552019000922243,525629646016644,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26577834129,26576785554,22281818259,3664450022650534889795930886292,67385397397,67384742038,67383169175,274910391472280,266113224183961,266113223659674,266113222611099,274909317206172,274909316681885,274909315633310,257312835670175,257312834621600,257308539654305,279308438048930,266113761120419,266113760596132,266113759547557,279307900653734,279307900129447,279307899080872,261711419117737,261711418069162,261707123101867,543220759761069,543220758712494,279309511921839,274910926442672,279308972953777,560818852565170,556420268658867,556420267086004,560818315169973,560818313597110,4125695326177267899,398071263989953,3723878398533908750322635641027,402469310501065,3224898423075147981,4089534573802983634,3050483746679072898637832458451,411265403523289,3723878398533872721526152499419,2287973139692965937119448600802,2535602259293131206188419682531,24989840239634093041704590017990889,25475914766627096899847910121705706,25476618070120846589228300695998704,113022570737,35568925878272918294773,421299991999875730985894114056278372704679270280566720515528003841,34388334222364423721221,245927382807899233248558364260268839180,75975725326,225978171193104351222588035008044044569,3070233960267881539989504987420,103893209373,71143887134,124232813446966944188149453422171183266167672803624,301051014280030654671950123,567357127332143,43491332403,38960820608334628917557,3603249178610241847,39551188449896945848633,3098819629918097723,3675280382221521213,3675315566593610047,3675315569814835521,39846372388271364215107,39846372423455736303941,3711313577287061831,3711348761659150665,333675922930111125498958154,333675923362456689726525771,26566122046600770031948,31288488529470415245645,31288920875034642813262,336089347386791491111817551,336094069753274360757031248,336094070185619924984598865,26861305980577678692690,31583672463447323906387,31584104809011551474004,31584104822205959606613,340930363327552033328271702,32174472685761461817687,32174472690159508328792,353021097515452191936155993,353021097659567380012011866,26566410312165589324123,33649960036470057144668,33650104160455031427421,355432160788891122726408542,355439244338615427194229087,355439244482730615270084960,26861594246142497984865,33945288085635041661282,360275537912893099765469539,120960507810149,129756600832358,129757137703271,120959970414952,120959969890665,129756063437162,129756062912875,47815474015675051315565,47815762246051203027311,3819501138447864177,4107731514599575923,4107749106785620341,4107749107859362167,48110657954049469682041,3855534333513404795,4143764709665116541,4143782301851160959,48701314078768254816642,4215848693592887684,191337842971013,186939257491846,200134472864135,191337304002952,408630210234900743977505161,226526510551434,235322603573643,235323140444556,427975384820241810414702989,508035851194766,516831944216975,508035312226704,3070233959382329738058779529618,113023685011,3644649027093734715112788857238,114095002007,88860627352,128159419940173982030434714,3477198968454582683,204710523310033071402083087434147271068,128152926073697919178445216,4125695326177268129,104429883810,398962198239209832510427556,1274166737589801136121081652483996483391914,102821106092,691532202960220174630412454347890863542705,155537688445777277236190338651739984307,91546620341,3060328026086924428792954491318,3119741889989765757008772010425,664304292800071915311991110453095818269114,664306290536714091588688754921885205434814,110876398015,2846466294286094784,113021522369,5263591170488516853157416240474555842886439366,36749967911727208600008,102822351305,696982703330798934589699265315005591982539,3981659314751443406,1881881656486534708601947722191,19311171596153290128352630305919442,110339461587,102823268820,3793203041324257920268678074837,35569376273417611514327,38222950845386246853080,87048562582899218348249561,3070233959825051595829419381210,4341894499788001755,30992779772593399954107639445524956,115170054621,3793190947490656690368984846815,27747505066844585657975383476113888,25151356648453666738968737533628897,46408119009614821452725243974273801693513428996594,20771554662043051476821303970763255,691532202960220174630264772308910130237944,110337102329,83493556730,3080135061992547499192058253819,110874169852,84567298557,1071662888105288703103632263285425288083854279843582463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1181964761133377603422946721421602178735618217822990925330473668454428669765697495933027294349404964913248409379873685200325891348057673644277957181699675390806673641406580975938391709189163138872032474954505343220501314235711164246837434000180749407007732130898257862118485961196042945306556014194564320050503712441665027453375981942924309034218415373246768669231567279324724946295878637271423226487203142369016344641894702478348033716847378819289752284936917848091164868513184096643424848036817375553032459368858997494173454111148941925819443392787045862127662036308087586600596496336877961040227979981493142876278828655431085710513035534851697757591227443735097083210539099112938928963822410460335799566708174173663131676679891058896208394766904195408951103144841515326007772266670459558670684219329496413905573620625431607564342447622140008329495441003230429785049430372568645627506977964361781939511738682103453574581792670587779100393335402038993435740751868647244834091957438649612083371704242674937280345671990968801011686963939404140793108688721352968623831940689357198737493722932557393583536431139024501169901154166028770228426512846302000182220895119121380881440728478892272147581320340528460964709762715706684892266610152184325457351699240254710214029603364210673315379648682131816310240494552105727644833317843606809871596560607197016489516956984252840137448206916889052632416662728118798452002090970975412656049694427574801886279657093274723927293392962955553202765485953860782958796801732292825381290564058964088587961244166359079800003474852180352570001600819377455383006285468941457172555211237891156847075408285008028437645723102367731459685647102771774380958386701303124244185135584716981438306088842878184176502057803118229699535437900455221602011774755727931992577013014385236674479153642717409307855024988821997324228258743036383090038076417031945440470808724691409969774858925606467717580374222792079317425036342045904587148680296860997654525513215189178476445658845385789038868146022916494288442291328866304416950499942421125019320490429373411195729315433708578343893765530616599310729629378976379785815695779311092653096151062058590293629901299735013988820845507218993007202263238676799239515114415934467326138748558692235102860811449252587459142129262099889943984546687691180187497990711093135498071873310036440382778156698833291558259332864489507184500605838112102986855989965504063739498675402697757524228792458714184303705725595403271358395206544312724952879614977586361190129474217198174754673895011737733265191031658889847123605922912975256732207149870120383350262091530079071015841367023503000197217957295520219880233580138500478647383055080048633928380431583951519426237146158976454482476969981516039364623070678813085820073888623235806548519011607674187052030060171898165873332287162176744211193435283937525236635540788308437732921973372644206826258761770771139991450014372128262863313744668209316748421245555878084607704203231169612248122440578587148189776049646267970691193516648326274534096929229893474229267676074726284992754059272910676455478414901828775229844161374328702356562135756925086589716489078772260682794539443871598606191100428396748983539661285866260254486248099923150635558815877470860814164209036899561571802577339036584542807828923128781608494013137404435717015303752604932100916621961769006775307029618719628322728312790699516058166981183519367186243982372980252833701638930855281031974115786800942200745927484276659959850403433396257513253433231261669300098195279017688495190692765063835060373227537161139220935663511389336591355303822372912163300347419990071193053389140080951577022136421506890590853379973650365962425310385197789635129758110905240066174542298651147016405146229958235584496615698819158895436067399071765573176516923575281718408198660336798270487310653540648008315055425072495885751399898317255863728468895314038345977696681217056097891526100006108148675854042044886787449732109253615468468086731838311756212912882533739541339972824965365491127763303563350988589891586)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1146423081359709051173494930149916368470526892401299975,33207904797208590684681,287752387290192794472387082,111947911691,295009779743183624014008844,4269913877743047181,374188999774176999474284675531371280894844624387871258,29045668442177702254745893687464475,30830530399284500837764649860338217,150546087677538899263795344071179902791598500123193,3260986605536088634,82361852543539118446030449005393503395583065096555356515897938,124233304204928747009070997891654028650909222736496,149815024779071211435846041416216009612302814351993,170161711170590016205490883751681823359,27585225980556892053241351174525568,27585315141253940271372244104417921,110338151042,112487010947,37930991825216450237063,642530209001119204771914347996292357755528,4630248025539220105,102823137931,3793203040733890052310565655180,101211738766,84415795587345972134682132478004564627,111950074524,102286004893,30506011840789780536677430304969374,2535573241236033231813224665759,111413072544,102286267041,696982703330828670541330989334585740628643,696982703330828670541331043375582245819045,287752387290192760381084327,1236260128716436345514581411448730030123252846247350956,4139814153767620153341457404589,81092076481532481588218929402447565486,102822875825,1010230405321830141081739137720,114739163867353604158510205809103111799520512774847,1377618559227823320107143890090360482370241,24339961177120203982169250406208194,227301668694507496554762947,3477185746129523396,3477185747471667910,3070233965875637697401241178823,85080734143412216745472401551610254029,229721881895328943919567566,3333026603089924815,3367337155829698741366789116624,24989077542822864908519858592715473,2972696843944366803,110873252564,114096837333,10750260563047781441628968149718595423750820574,691532202473600847616202951691865775641312,110874039009,113021457123,82955899620,20771574470294229302011635870470885,25475914766626949073676149126501095,3260951416867001064,2416724952245188803117626331881,85080896392781895029846871741784101618,696982703249669319146011483929693956575988,3525793483219698923553518916341,30830530399284500837703066202313462,28883389355890008686047255474606839,2535573237251032055952574419704,2535592586410600569467410289402,170160738040834823332775934248253657853,3477185776999666430,295005647204097169408267007,112486945536,3837508939079095042,3109856503267827205040684045062,2416716485631858346873209131783,30830530399284500837764638853993224,30830530399284500837729454481380105,696982703330828670541331331641151360602893,25475914766627096899847914417197838,85080409585238428742427960376222749457,3070237594866759871129879515922,3545602941995052142389607207699,25475914766626949163754738743677717,38223563444901229499160,15968030544851175838658721770475794797763433244,3387146614605051960193750602525,2614665982214546984629847986974,3070233965875691740596769231648,36601673306234560221986,19311131982071885530319834742985509,3477194561013027623,3477194560209851177,3793195778471064201276532527914,5709682305685905000865890118023479454730720044,18554916987880809282425836801972385876824101681,3733781919733707576651456385842,696982703330828670541331331641142769619764,18555559510109817453162122857941545811464328001,10972658171874111911096998339177421021108933490,2436553755751270367225032512372,49419009533249379966798503210097353311787741033892050097476482,628658273262639974229857517856315390018942109853587057083682657168,11419206705730752361392077793995639194311725973,183036686430264762706573551820328333289607432520347945401796727183678587461769144513926062,3410846317225300130544610479258628829780519548543647754768277581501439]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2699415757589257028247987338420314855726161643597346279540321264581120152870431003796544457019379671943865535605109641280818934795948737664857939433977788055488582987683692381162667209141179463524020146765661877559122194149487882326468688308574637961275302164769319919684048068234490997067443384539894317600079655450818534737092457555991780916675402285760370443136822423860511833586250454208914865068213541745223750234450837381430467575746282177821816142771580491902502308521045741531926497825097272047718082932692225698040601608453039566666637938207130370678967885860602054171296731484922622444394361332899667779786463536939801431290879934770149135822510991088851733083749853201795093753781772131703122762795476751919383482097169693676500795201342547125239284232150227515529048511725349960807696010822234926846154098544291472036445522110332811415463094469604923926642384184959294960984438124056226289438764859394733407782616522096655416594567435961225611741166218734272489028324931344811766579268464350241479463288508856075388528927038375516168890604587032129425825976064523315193518845654612570177515661207399609702034739589202420603696871022434716679222870720330684646222690437130081849724082810573642596879988169889429881220349804236440002952445461574514301198338576958144603421774174545590938106455052618298019046455525674865402522479535623879210183001274845491612573757951463672015469115049661234592977565827914569981597660849713078091399858246616073177384901461768748578714035138344751396425411561133478777188405626928788921479402329027088989567912678780393547607608842829149124823429700006744436159961923575246435171088410991352060759143476463829312512968891564500467237816032171305355470044887402846573511280760574671767138351721300804824803503275048689695684961429764348119879392849756343712121343978387809676305480178100589538728237748871738261390804610728278193926524574450712039946997733614026459283266940937060284973644895260335093264568184191739036206167271160250443582710368013185606312891020761554694543143193070982621185494345878531570717723077002389536980796295174705987102274301087035854529996708629049040466018283488606301610023309194876203332985549841733431932388330357719143001161992498165185577373566220590318491852365762670443780955300857590015430374317675112407203177986020023683871241081028129682253613327823280326305493649361585035907024750729228492135120440538791812457762784680640122104670022501900166587618376906870592258175677327684714369796957860866864794169107251627738398129548898770563569231503707588085865456579116493897807194848299064193057228876184460906620846934744867385738249298533756504700870783739195867165258984594097061683440291463526632461577603553430425679449467964952914535195929677588290564399086034554014771029852059984729630204900005801112473134976115960608829694924774958425469590513795439231104114942516960582256356150153830569136897462985079601976069812191938494335099894199062792822861801929166434473132154212584867941052412928712353952008795720473924154764088938565404589396088152931852982462132247045623636728362776242970500887709298056733672017)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696982703330828670541331277584759812527272,4035504567581643945,168831915732862107413519435670656062636,268409573888073368427500717,30506011840789780536587258002904238,454574852247070194982982834,985567407758875147658638912875723153446077,1339510922871449856806982356777376310662340,268409573888082166668006597,253892933046530587658666920029402666263,5082371246750018094610379423494387005933845391920688167125771537585469,939964052963605136430976316860694142766222832213169533,30992789678531565876414271964288383,91720111649648079427938138378144261625189250799006,114741705684033830130734413679283952974391093237151,7700185565362701071477117840137249236778696047355537823142,104432244191,110337496544,102821303777,85080896363065286210804340662056949223,2991065041759606170366187476456,36601799413621734381034,115708040683,3179184781248341435964895008237,91720111649646085585944461004334905914598830282228,3070233959825105641224507430389,113274896730679874397401786571114121225352283493887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3672945933046317373074867493358342001340670874717149733949704162154188359910436827936440519221718382126106823349276778392894910679547624417016206336786970694665985963548925707765727049230357691858700975061099460795922501011425832395354343678255830601308156511853074366476946382120914472291867726504365757489232656176415468622031128890898720093860613616119563350473919718075719508134679361232460595141603182472033899434834698872782207197184434608821706591961433750807243730697574252694468350116226255495984184997717320843297510149589538409719073780829736407479967393431975417296256928542367453012743650486834852258963714173544383959981840637151718890170960423710197819628788132233865041167095538402239413732423786327612964560368190439653691433749169410479462364219529202121038935432490803732771695509760707178938085067439489169673292795130708563418143104614584813945911250574424737611753305658245158602407402990984264106488685767472506182207540695040102576373668149955885536572063695231856423441810764253427573568220799132052404894235345484462825667397690039256868827226053037785937101841958341910645460439437292902820589664863266807761786904586498124726526501777089442145062972555401061521070056947184652519666732037205867531157195551236101992401823575871019962841520649335690086713167011921241035298837839110513170295262465142566861179428007336728179077633618629693837024500916728654014961657562349390748474121522453711485625371377678783258317802311890079407153225532544630633471077405459579794065883546454503994514637024294323414000016791763812227160578330982790834183979224278513921342977505979788704826634133389031383761702501749196130622634679920047446736753958682673139718385739827448989083722130118858944378317749431251867387789593057911837400550679433578807368585005841294799307805825233672042732973979187584681771046094826962414344377771085409117453517134242791345977414809954229916644169977138042452162421447789364971198236545163269546851473846360789645412908508261128578146483156967866555862247227330305600224643119010371162838018278720464234305409226891846314065537667926107857244264450827605692526259734561256242117373733863943900487890822771319930058283217159314588613231519719307538009562289083995889087699628517012538948606771276225100033509642925276766510031395015595085211909984248961903805990858821260195959193829808279637839910690786740768519766906632186083848889763888728247516547993693846259247582822432621352453952789624165434447030566758743032399499967095925859461817233421680448133138710689293389689787477327224526540224991536977953925278646208018330184143583403941720083274168719054380781104162012084721531753854448550759975738662694367771009366247488384883776070722796081791398426699255709373309921550467489206870399612068647924376524052280356388960795822120715305918415556)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11196302691606782335592534248788021734857414238,25151356629110853625134670737806944,2436495720376259463445486311010,297423793991242609477621347,297423793991225009503934052,2436545287220325404174139758183,848832104044136,11196302691605159554634385667615685538471122540,866424290088557,4161710929593570926,297422907862856752688895600,10304672454430535894237585413510770,2436545287220325404173333501555,63079919992796474721823203810170675734704615344048158765651597,276868365024163716257978049,2972696838305093350,2972696843944367848,116242880233,2232337407897719323949993558984027379046149,718444254030882932948745075926472785101810319791691529,164844231745512195350458477219698382747,111949289372,3733767409819642805337719969694,3109852876785516261938224764832,4558137662456600508,28883300220580402643788181124814781,91720201037753777970604442281431648676536280061886,1125518132935036759823982662950897858038520395700017133,73927879905788334497355738030217204833527101153771846938728447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3299470282659325939147427579733191094694555805978040523947576335961549871954993781722549746751873746179942459208422407330123085466065041343473631262112624726819783738117700103620184589241559815869283697397226131470133289954946781066647178731291300551894303044913079980659758977524616574919297893741606477735671495820055649889132862398565271386743792160181251245698485848398643181614745544828212011415171068609258977454199959220075096475084627989675162154451851154377119685822332723889213283095262142471047382494814989555245003785878992875189078380707224493224038023229734293060230156290889922801040595375969191239879946247580628455212824153460999390318779293250177453303836639674724330526530077884951080248112512366131097639034589451366927932945012066066788873743537420399041941095796569788708763613940187347199704290994596171377998505072670525361471852903744628087682444628666070309001898802734640681125674703987778150888974853593369435160466699498449541182435418499721577957707532698114892425344204006229204730039875811443773631003750902390317118851352442255646475587815679261432439915879222183941868793348347470963166613153265294869254462758945441859660142932974462707162912818127774591899588256100200341722402960346631147994308073480414122401437714553988948836540285652832708782378033649979524385833017732995126101516762249142134014709773783186603068630906551966734675836604486613742463671593038847485860997743082269562089293691037364863105107475906084024297898807897370796882424504728376894213956242260720909358500952091334627786830557138733455619305173106208548720485641848865139931625518168501971038504634708729176114937140923279250720630948795446563866335647264637777339392261696073852274245385878829147294181329321408218070731916872763278629390472973166419794616848223666326710425103651964632340583707602643898131479920292984736905219628834859092041663112269548985302734121021298038333439980650535943666412163473456674446288834085104541426211740439382598255107658691599641868892152892151630177890368978690434169083542958215590706438117866687956264439967512761576428681605950586419481289323570563549990527458169362989330638321601610847753123246560125846077018994881671595155756278528000304578229078375276068480471618033509292640123216785881419800905247917497515036439328440922019468950099277635853742907380348360494833060232216530473725132911740841196615481889598896213505779826656400483826644533587231883733847031145286444392337327570897631467437323025250831895638275331453622663762441500093081022145256254526058610467781937891198197882702134597189983102154930424241472058977422662419298456999038499390303335968896135361972127074493098146848039669607202630871543965813151201247997729916926603941314170090856943871296739828629612471115143876158476275934841695118494251341181264016970185631334595564192)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752079892577412450068075026472,11196302691605159554634385667615676741572794409,376077810210858,2505862680588332021390114822189,79197149230,11196302691605159554634385667615685538471122991,2505862676308218966950254975094,299846663739398845755037815,313124479180596406437615743,62271742871950299058108189781223083846737282875797347672594562,20852822966669823464776500424874116,4053725705950599310,7601558056544010830042012874763937397582885580304596670615,757360024484996366535930069093132380954737651986536847,2535573237251032055952305592721,33208048929988852324854,50423713771484235434174144024295741227025979846381815010335223,3793203039553154298817187158520,6081678688513056620183701346344271564818947551659839461887]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13222218238306015402975348307139426403925008368807594544182996017495602452693374486146857020913664248229552692985132098340423463382062919691769855037574932474225057576799205899214350754100975402426064918352731975169475494969328471727777553827256256940986512796850563067292213274238610633079030202293288383278936168321979080763400084103765001245124782554083422527187554871969015691804298677340325409183201841575241312541798298196459134834221269711762244483710741716910992404219715963618663796404940178658556164377976496457142975708167663649263655232091301205968308284474873486540092109927707394948740636325023749950155200480414649354405108864968621919858527763237173637467898181453499119327751468112183994041732823553461257732889993050063005343228923657791402008678482816569388705057311879379398370342431549680667370901158701412412298632519364080816556578576976027695709453408665579351839943309736919540485263921717109878607493956618064408319501286664102781189751465187381048798320440996138303592135156196934461678128703055690470002315817616965689490614503208595296144054914732381340962289959456046138842043325537227544128246574784137988514407697948351164231424074006105730586309112433890830732245102568823152608403895676246991489183021891855012491994222043859831560173312045085727163385167811565531154441238649396011414444140661573855881956608160211780154944374178776270700696001880262777295315912559108783177779662043405699570410713737799584948485373404306641452236182373473255784918680967030642638973405587961305216977898023349464901997533458089800949421274382646652683405245988148513271904355256853635512400661777167482918908796751936931568401457558798658006371523502500127349352683693005548345048329011450923823198824221547194657775419475583759427639295247146836213368608850213123369889098763112986392828402029210216414590862191309738203337188678012827929977516038398205821693272287952296823824408007889182297425588594135966615558879198151886119382222802113626924741810428039624930929973022978876961971704276496582236664797128156881651003494792458330949184361223082741339094460322232231450862194178328228556703702857425648078164213287735242417105757341969718947764457095862509921290281463281605454356505246082256246915533176186808608730412836199661656587690102965061505819123873574244852202652829811977075188348120882259427608396410659667219843883872818276639906672071726133681923433512254670245322213147897615519615105964137716647893943025759529440264317516076575303985314488494993950279573643834657012314405347313552362227388422819439989580246716967894573818910435390003493762202678697470283255083021699105676378898512416851977516490629431596393832810277090173720362416636322017066507284765199097973443618515329682325383821004102927648184247173887057291147042988527538692461315530393174175069188872750269)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [309517775130387494726539784,3441152579250166314,3070273862641348310004315396667,13827670832345931437733634192648360555548187196,228897469204771529823324677535341952269141587677992343894380711970303082666573,11196302696925722559692562907445644701107395154,295010370147111160102132307,3179184781248341435960600042069,3119751568480881327823503170138,25475914766627096899854511486966363,4594091682484394588,319173093982479522598754910,2436545287220325404174138808928,29856974723800044570508589390010978,374784861645812063100148323,2436545287663155348335030245991,57112416776864827710057,2535573237251068084749592992362,297422907862720413247052396,101210298989,1119225955967157794397414496880,4100197654363700845708936616561,19797810808792142836257160755452530,113558526579,2436545287220325404174138808949,96378264183,86178110072,696941492394576847197334737096691457792634,24502240312974299003035039470787195,27747505077725803496247984981842556,3525797111177821447951515523709,275159607235239617200023450577058011777,25962752021863400147132925538179714,102284237443,5709671416650001301268791019521783254786415237,85080734083981416368874858088590908040,4110115682525797128192438835850,508035311671947,102284434060,29938104376723827339110959797410447,25151356629111296455078831629245072,206051029316068027907389847165928970900,30831788298689953499282750167227031,393664356031129,116243077786,4305830515712662171,25476934987603656580894705579694751,5841918321912274603036713589152416,47856994942630209412315454837912672929,367281180318370,13470205481945760694292527682803103081188235943,25477232093217512236695176133122733,24340614867489533776569769833667246,37635879658549623036591,114097167024,18287661981031208285202238852541077901396056763,1916635796991441788809743079233374026308289,3783414369257986177419018443480,3783433726238289540885537299161,149812393067934484545755346517851862398563823557358,3783299521305122776650426030832,2535602259293131190792034720507,19959772941322316947979109538437887,1897364678282740450290121481249089297951813682044834601907328949853607639641398036,939944328311675563910648229450047211933729727422831384,466224338869017,3783299521305122741461758974747,3050387024349290319090063153948,18287661981695822283105577121369513093571713829,1050918900630157589952570173544808704285483,139584825702491341021781845503197473859386382162735,253898207106860092091256152391807769398,25476618072538994457226647624915772,3477198938120854333,2535602259293131100600671017791,28272909954657346972271771731161574899646124705563890484390209238146128719,4486009690011671376,370924256568082136336022687177031288419361246579561062199106707549269343509332,18287988691320952312292807987228176734454455133,93547390322095377875413991626399249519563202632548,1881881652057082074984403114856,33588789527185871495945218524879723,33589928442902789144187557320760172,28272963882778607045265642066049868306800859870793205891979445850166696959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2255319347550093811785799274140897922029368773051796216664006727726457562699937962467626826609981630008492606691693298379658865830390003306678236612306409358892656420622160152952375783474318186254775241351854718759207245455000940716086947409532350884700109250855114069119179764362674155199055210027902816986356592986853869519596511248969051691599214091573477846280663340392908605278429174608463059719306878833862159252702719410299671746769366231644784058725498966774469972733808446056590910839395665772532956344940814732046247025758502953800815334302665963663527454215259256438965121307346281240266552607660367144096319448902943198143543464126232157871077567125481268623940897636539779646334962732491960930782330155101550026470073136478225692484818432033349518835918118091861475438043832237733218759261518980952686101920522463190856016752677528118579779149034506692148888116866460938233876105926417368727912795413330089961889089356632449008343148594274217815085941901192224950869968336883279688152736530529121602910532736528253904046880397610802657568505848875844125890124602103668992433032898474434754105996359776329027287357975799021187302372181826347818002113751250684113909222448205571997558967202733566143836482001013370812415350726205001544253099037521007130427949629498643073592429032292809836224091757572424119177570382844988195117332926402379246525228183032461731357912745000337199753349234782976684835931410480032600500571586423834167904399681147364534407339423785807032505240528774750055978036637834361190379875498181958172423304863428955607985398456476257955941358567934597350507054336235992440204488810283328085906315233436890015097725735491749120039124170034445523957015019757340578727204058895802035234038947567892294109590837451326017980997708836596367740550411256893817644081216951291256540914802426029863620116977339082929280018309561771857863139285530601715610359089406653887182870770097564853989401141054862087840441672030352599058600011422652494650447483530112328404866628362621115614350185772957756074065855804036941887447614145656334357401741299124976249530654653249451744920096816341728289086211218849657900057149587943892278338433914143083717729114141327642859432011751833245837314853369895233153903469385324214202164164676296969218748643898280555711136743805463394566667864958733374099543761005242554122889431653650845772191173706086763657059606241675591846551870163234120797881812130341222235867673175892903841046905073300612151881209525022269146305029224064786644457001010975835668071640649189815577019362877554660384537018040114006810774416241255622686537315326414637961082206675974350788452405631430487004501499010508818388066050126172247914922910168236651480821894575099227944590159887229964120005380364023211547067527469787300849814144718926276041556814607953970189934875853725502563331928355968628176172777016165210353880165021867233809951297796178092735045925303907394243269522721603149924458839914440707565478235101517713861729196477529528948000309020252099857806604583079913314513846324)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421299992245116934854770333559064094823611674767469131805559790593,27720729803697869896875821077833576855162171173961223069318478814449671173,505809443986439,2436525944407211570102243236879,1119215073272697198016157260817,20771653708129330714904572409158854,301051014280030657087872207,36749823792141086235857,27586543309564863304951944952028374,1851306237437082236717974362591412412652764,4486097662754626781,301056916103073189237759199,30993433484731068329155527873436902,1050918900630157589958030427811622310812913,51428172654785184451551060166993484007238991395355335897554413,13827670832346499355112106696472461363037937134,1881891328335380997083059920369,229723062540940069832465908,1677077010679120962300787267356487773494776,3070293210325411401241468673529,45278812953148493656312968522917970438105747316215441205799665489426161151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10992015401916981753783483615406025918651638781333224641786249508576373341780720776005043798131580186630132199045418946542956954395883576509132136476959971466071914742131537534568243075307201385177442131719203584436545349481333286609749224592295967114234601585902040543328556865594611375149086543120498742768195938464269289879482458503086628513292922246242881072643114186678264733395009901255962637931728303229315866524137511183346634059809920392659306192868225796434737701059300623319481106477996443303588085015117413006397054860442655068641924469134939056846756452210720581831443234458000934692598381986902216197773602560849053134988941065104673004659572892332491990809825319014611527119307849192013531150789318480191234718579993670952641410987800909332577572738177784528164938403510289315396578082003424401054044406695379062465762967594060456523468796065768856293238055158386554163618929240772278298575019468612268925680849629015235894557257459105595263246738185403446973783251876069013944896337708097533772764391149925425912353837408764882024256773416831186381835703542161022067248399405304206701700818053241950452849393691247311697703663848405318235842195314345653974486039908985293908986444388650675633544878908406875883733333704311013207988078340831127328557194598188260128298337110118699200652235035678822219223336568116732575192243785021689428944454056981883109963697814254589072504399031805602797554002437039782732406917836430440891263692415535654676830107662388323608520422251473868423993127741021666178526401350995894014113390522514944135526366686209564590573006428811191108290474260460384685377311383888537364725944418432276900834161668589962771743708653298753791603503317600020214316024071121803603977185660181529106299279385408261117992173084354674541817576839805790195878873443048103023236203881208870341541402260986218807185608965291539135039472500212676360583089476081753673536584590050817336749818636236306836458253576761169139700099679946401910532217880071222488621779107256042326525765600326923619274146751826035373900140679734706423166127162461881212311668561550363227293237955675685125809187655104759577289868071441823551517382214080727706192283461677931198917886472619021790337985688797651487159119996710951173877240767477859644005829179112937688279904674553290247750618458335357924143561035375651443351101561999027165996519984032420058835388449130408416862374579684252287709437650509877818469709495491555023070214885330968204627031916296814629365775998553040431345277625965896349518974133954495505829891002055926380928955797926885152900816130275040287207943101593860267551661622031220906153088251891211954923575099622336996768010605502318227158531190753624027664540590248449153969945937421176966186944880203530807814297241707691658989573136870551697017541736)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [751371886901322535189601083530362125060497351802003099,2535573237251068093545417580189,142242811982918921434752784390647946932,3060328028448395935792596393655,631635859755516942799583328910709858901688,413070661211768576737146020750807125120992581779098880311758855879,29856974723800339285940660092444428,9024255683240382517058891347349312962761341824216674836255,2535602259293131100622416813861,51428246229537654690985690466836635571115161700381475883884462,241813648722548677512273845,17039108809365186159481515733266382246112174007,516750702839858258483864378904565744916475013093547974044685082555,3464766217792073212471388193351552629540784236638878887102965609832435,34388316188174704975860,307607414268271913229810491810387836152977494588496956733225634864334274961407]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 802238129107460018834068159573266316800906623006819034106230061458339221932051855940273935959147828123141635451602632106358131877154611578724435184622339202247523321942866040657755033514773312969780771733610139923554827818615399022043002267255122128346939246115896143597483833486095452567406348415600503873318954741495684246492771908045212066146461281160328060601017993107249325808905900125168948203031727930274950370448638448125026631622390450312217011493870435111910887166354300637775981948447075507090588616342072329397653913037344371001333021028063580113242745990369923572593058183605438069976265724883413477319059869531700328787664269088367969491840111497201750388073279087250611426230535769804714000851800266152216874428273732552729480554937972260242049774859885032291313570235019027960500899092564659158762381425604473959393214740964257829568608988887592411166789708608538716839668415847398520798124304347496364168709765062890458255839314565362157997925010201763074306578822454774464422518194670671952374950326242192741591048018107836658237193580042832537961259583946395624081839522625371533991537779100870009941195562165912659482918806265606067493207712495731491655324210443002773491006971742734581040569646792771834289328697194754066805375337409385114225904892350452988600658853025766311707981914354460333890886626386816711629182618671287240164983130873495656655068623389117853103057252166971568822181686321467818074689631453378605025502566220038724722502483873951564779141418255909475335111972290584683356408822082004139594999541572639625596837441718504644855304544113383208059615428169009380173907230885802870599407384862705686190190028387744475456041735693313661777735131301366248502533917559380389617913028025513558418818873782460000397736031807532575041310118538972157265877843262008089461269974452215698855763878400538362649401768349876113621531217467379265567799865616960470127381580097181952109074732873238861502333954449674847395374547019060773397596544760547030608977565831609523184360472734225017544964058428694461389138790645535975768103833052770482227169506448370137727323249990271909642596250093979032390204748266620722839695479678005088434478502796454039331694097388565164959417671402987630924509174858087811028924770708899226281841475615772371797975849085876101139056417205288513149063821757110861187448227603101322355632459633681111840266615795216294679838714413158609813269495220016775003107141915145695011910970371967271083649945503051676270727745080279543681959424165003770601418849852570873410922149306071031634712433092649887544373876960703011380989000830797749584908591877372373654360483369689845953973565722817305016970938401470733471955147345513068278539905119541570109264990677356306634398724057939850010843582635315228)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26713858115576448851992,6228813249965873642903511919432290404665899332105154240635,84413118002228051727808036518541369473,63078596096251278471014674327624919759555134318949564375081096,418008581273357821500781116334616398071839418071797007719215833370,1119225955967157794395803689244,7761356311791987652208357748317771480429928735,3383874853633603137328568734302786329528295695072257782563745635410250,128285999206293421967499262680810201441,104967151970,115098918993395320257144491948927658827204849574263,27720729803699276163874861663449858113999163887492893184726958278022963680,23253215670314007408928037562920191872628297567590722894247241327826278252865402610175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63439403683590904932554545493407581492525515608711651996470298243070932287777551589756212866476504160039268248732186916066568850315837189495288879448359292819540128434186066666913928160971599983810226768936200013646239876690334623707853717814357500368345792513454112682211230847311385821092058770631771938260578970449062437050950265333859565923349552092399170045376347918350516811505209973299945901354230862150642279230610850364934571559061807409394978751059132000903215960786383278334851501786490648059872341226407100922610795382706857611664148569495990754823984686436231357891908337660113818089119771245311603567684263795931012728363814988676683869086508272256684410105642621504647386850776940998330115548878005955029688141300136437698191321393910350573127200773651591197168450913016020355813696437239774916104225033167948007900768217747941542555891711238418830753551363783200918669821714646732850565150639667537499826859627402118598322508720512299802261972899215816091761686669250048726808880875595357441907132428180201611414422864132664963698175094424450144617996701535369091097717512089438141617814860317574289582861935344368303025790080036185631591102593243832991692671755213274046146205022684825928831230380966188494128482142966957997584497989267244802695352479349530844281188290080735222965057049442059778120745675141220835494925689319659742025528933861173443580024708282484107371198172419696231928642705979743190443107287544836183169067841948430911562649208506336743837176521974249654005819052462425699313416982985045359237020809699517914926811092346764536495351055173299332899294306807254465415155887505368350989232397203403253849215318222039042738586406447359035801752822197437366916593780839134695693572889174635724657972661378427729199779867975832273480292330377313789158751713393505483949209241727902158059222095111699276570174515843717005419155763951556078294408132590075224554517416792868972083528541993075678664853104482803250758353264648377231399430471676884286244499874278025478788712642144077275636767658037026612767167189876857972905871098279246612255809133865303605223331113509362686120699228036785192042223788660407422965454816488553597368979885847050378072092751713871478816212003526204275080369912532879019344366713535855557108461445097840169481025084742476133913712098541117305425245593903480084687351571677845576371570833232234397462860486494283276960694883251941666491100183933849191370878078686602194190172637043137723820808137187575217174544291177653963848376078730153744055897858125190714323233088511430430970628871736622247331457433503018309094298384134728414513898851380012459065962845006731095604522174986460738415355596034017345977477610839285688110316050860715630812111417976748334647868)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [114094940714,40640933776147298078308416571505292282067536461773231664730871303494869554,760353179927474809924745107322348562550548483842417484,275170398715242334524047754395171332942,84415876667405124492317482042158130061,297430878405763610013016974,297430878405763593099420559,374543311563859173588167175272426772275407163960119782384862390179669503550360,112547045411869637035162231317706992623546204234659,45720619087385153025899310829985738924753997974052887810020972671811363752,1306842482686674560739834924410255950455723,10053916131461853840027474870562191957135102186735114494897,30830530399284500783604893213959127,7596923082868259893074150490276109504810680206901086597973356584275751681819444978791640012464325594099131359,1043088755224937336778585700224133747633239175322314186978908107608496151047549731357343523839]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 212406783731155080482878557701080329253660977832194856256061833105795099397322206162314850099148488325346774038635904005303156194595653715860693135805145727285604268448322208758096937543369841424621290563205730287400200269109688023209333707276969139413256179272436495234804453371057822607939129121249749210154377535090132631674593859946633980335736866665463267153595753568429141672022624155033282631850930023720062557469808381131842953380518147963747794860790257760600935147594820434405195132303042435757756993597652665577237938368335689001477341315569637622662550394820110906286691129703385012644773212745957336867485026579003294398969118497816448847619899331391866711396014029406767595929993399823681171090306041425677462236381239001869222097520690981417375077589802677751819924537010927858578262241396307677337996572050969023383540791724209621830649669051264265385578288118438821877262590394313043848596989882618561671418796142365232839086089357130055372285238733000476359453691933525428446652364972424491309814829247090800618106476768525573534088342454312852658128219087324598133069078630635415638735312078356066175116969963033876011351654774472753336815695728166045737722931206317267807125396393119044947844864209368062237890512457499995169623055647366485652492347948862253571545855312831408515497221998868995447034623260865690151955626412957592886747527143638195017072321136659690160311988804531803445157580851894929755363603310762128052474731346616255103960427716891001292910323976343410265347749368493346251164587245081636144488152904437844592804909697589783150913642594769617519062045304717016771121958698422605642774089096685964275842521512192241893609653109555763412123139091366109175729952988690718125337347798859148318695245020379858152069014324157726883081948792250318151882368832687575527765981784475677690926744266501598621407322154691101249775842515292691150179488450076293112051809390149881160004410060795078878942834176475235361295331450856866056472586354564573316891669758527659195998512208674309546218876262008703995301042670456880753030809055394483814581885582251726171972779102469172488920863203929270335796598643922518507934622202527040665282866587399706463877625109299132388680377527879729125568226102504293496921181477403449726012352283794435606573305412750777290490777040773090353384463274941686557902559292851689691746549950093223973105807897490533981057975927913166473258471136354351603003543268411154968896408779194968416407434555415356210153195151385328321192276138835035237907401506885809495070481809572258931807311654517114114115551027097679542963440981267636888735571078405413820510171527108803334280322288946509117107637329182314322846212823681186681417357239544670080853613967816891641099050840985)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3179184782133857195900167726134,3070293205454462146271476524204,253892933046530586921427729203942368430,760353179927474809924745028094186048286210890298467505,60293455049029919521696240933884907626168959018313,10304583255039891482117840882279762,10973262586474634739344608200848379140597425497,8378068338488411275756927184282414767062027586717280520589244474539718672437264691963238053324147,418008581273357824058408981645084148555033259511862229349210432894,3179184782133857213492353770879,696982703330798934585419080196373282268546,51026487198544253267878466209955273989313601291060731140548016,393664356099505,28042365962455753663923,50021979260426796354915021662965329788984474164400538967319998,92083167623570528582126393404462000248989658031560,11107110622448522971676940746816264699615258062,11107110622448522615146580292813583561419269584,139944491445850604175865709458556928783376467895768,2069125490060475894263193245118615711458778,2270637118835467033053346847360646089352670,63581030906201957013452676970327085801409141450211,312791306084559139744734366441659539540785862277058303375027865675606080264196558134952821754637624782058765753427453,116934136551436288757411977259935668059207315203583]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2130943583234482363798616816008256424507477643203879794634148983897775352023023409660418624120942618982577626525471724565658904767559066692072470856632850104827098356606178696457865855135789493725427120846863717174901725517548196037532537232413114885819785715674614201395766644167666035448116112846976178032708478642903381292916361467565260191152719473750724008393121999158015919429211213780367168861972480606875935345840175574832642385162088503396283858868356599791902298082269834021737997100960516169599513869308780495946906172105703457546819038846762763165500029276274859067204479291060405974221782496602874169669129988694934774646292042605093985449107205922931630919721677868474727263838628045546566915090741206701114061800842771854423090278040564465004335620608147163838496361427902409533827666601945716823077367371026169135318567835316198796432503241903228626539173489427782561264772674734165891656992070848657306147885081616518621317304031059449348194112065919685820118828559660186483914611606769661289101651932190327411326375700805573935815796645172470954398156613815088341464764880486249938407796280424040482527640982347740489277433940726618572121713823773459381218676116901866504574979036083926230933254617874709815097339072629700947781506878714960359087617781569332887969735334946217218756135785260921765060032908243016552580803784134614505747635638667958560123178883633155136115854146424001228589949462657340451872930716782499339167953932852515179942109945016174899618217062890819353070169647488749383021874944511793887955511300512476677033734877738590854981334352475796294469279764198742745711788539861326117708375388930558705421302469237171508254810057470331452292163878699431058559216078332038826757560122561789766436499435877408820812850950825214422816309309255534194171448172689125821521862976608328417768908451965539754721342753000457773569501146965093710036910372034977916787545360696879161409974140945476443819981405444462481985539163816797471385710026604275998063023488082896886129544741466353864064487548197989734621315274959501728646430960245191040553703674538590354206924051958334828859587803059622981343502509600513367924932130241613136399194006330217392411002764666842630255336151262877703475826281993646897297349865307830357886892732819091390957865818148371313220361493222013894831658846436854817971256741087122984594413804352965592674675156664071342349584237887473181268267959573711742520907216068751272461302328980861567339304713344439023412794950995998768041914537966455870245807822353753093490389133930839895398850284418030699774087836972326515259373173868587484603171857997228562443876415864335535414267063738768831195663520261726587881056189235246622985413253193236666587212597651338982225225009457268715164242099460643948)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [760353179927474809924745077611787619701421886263436958,418008983130474522770460395186637504021907080081499701911565543343,1633482980496035394699823761911369421399987,3138925056693471419845859107974511107034830766371102959545,5149767822007045558605458602856413375190894780761634918574732072101859,925118752743834323202824090055261008750902569083090220716856009171415404735551110324721450178137023064063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 784824221397982659065349235225952827924461988233602819253946598921871295801901680605826881583149795552690527682419631242648763183229982655139957293389679488383129173516020343231759860536184605995723175558837731660750558593143651716477329718427229261867283806595016998746088864125490703227203078331350406496593421239861969851587206692351789554584690431742924614767104290163619938071131770005288958447854619847490672792277808014922440317751929671612098145325571766267332354046985880788255394776195150984124948117327008905380923435988383334058724326745692602019716737614646852493243764624511311963102554743965083490126606265163178719846262155538060327448377358309860552512858826205855050165758528369869003435684409288369934927225644651785123996140764540031938731047676381083367901471006753762267816278618781462643235643248837628653036405052843768105668623092969995036737219564067806291702947277362393451132476370535865046317220558031151818294095429769798813029971202778061107085538213370672364750935203303507402807449354131166209035273484598653190764069646663500043461871191419300172748158231070539453228960429851863047393265674554943501141600692501870137482663051950186362091797099725434423676842019911967663341768275129786337585650093441682241377427158945780165953641325452627815433402217247549634054481613015223858174424442483838780434076581901602402442686517477717723675170859611878668568979312513941448880372877682509832486526067985477645438709779812014585932566040290275690878339572051192850439317693321518208178307457432079826719193593484412113290893408652040001454979583874848608700336858726508418838106506746631296210402741933593138574035006199835467022193473540237676562075363167865721877914436325831544283836902107251920140551867613273924881154603253593124831250551518958844569689836048206885244049191826648522180648337957161805379622888895717957314441498016031072841496822928365417815770838961956636445740777667816597301122158649283408268548119683780003022470064342442635515418553643364996565896524385022422536826659828287091992938272768423122782040510710150240861539196241004355646819946438237228878192064441933435000638983355185823793046470809170227556334557175266896071187800927982400648046618615627446840933344235611939579409268815878580140609831321640198654269001550406572956294897398093626453765000182039156534153596643373536366281895166146777639551314743791536574996396666635944213031354877784176283737295662900483351254280299667890609458316320931928353189993334379555189635565037733629720773008112090721803471186305601533503088283544643366386809861698662679977285468018691982194804762067246369791563400557490233322508097724610883883345836874635408354129277875900467722444511310982659228306140)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [9736121175700384762275386838558851,760353179927474809924745037997706362569253089491462479,6228813249965873719136068734132031403024841284952184498519,642530212165224627797439172829179458300296,628633767334844428540080893294586801835185659396359214470402583021,2505891698350282079590839757294,252566707035541152793380059089097632241,5554162084094243566278140648189682629093698113122840662506856294820346,2069087616880272739210557699449810838792703]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18968749977834988151780790191986801360616343395039279141217718231083890843334918422013646134776254297468802958421102641372332142161254058189836103474819143940074347118074733828789841958688187685051861771034773109351871805287470396228360769943530157082825808059357432766482696458031796610623924363010385388723036897440332654940722824637833169204641047178189437316609376728288277888946891739332737098868960994778842306936107579176494202349213107845028299884010586505692929798538930503298840293976619016998705355402742295421620815364417319036921783624293728397026035280849854727495243033221830822688812678270043205325762426237482496141256109204395561092483835517109793183441136931738438896427606946257957073440497209306365063769072411965883527024957185072735273215366189252858968274156959958417497693035801046027346727536264201161131485979452556690155752871055703659676029323581153152491688724503462764008593855444961512734457001228708509372128973108236797714691083079178182242024364463955741748821022804819446582325781229312253553441836154097093971021466752724322873018937353020299117350731907500339693952806200496310142744770223298950765439980527269027626511619769269267959382599071343914417449186707899098250996115484669458451307652004067947292704167125143542450035325918135073155681902794340546425093875358786095654194269066109619339616078755824278486769773062848789046452186914097430076181760601554172940117079540837004902471127377533966404556367237823815280435026621446149551534575401207652654053040331018058475995906945851723151472341304535961410471628530883072207893503137311461713447582980578167487772933292536717442886671642250926989276722640727986043483472639183946820838539888227961204581047198660475231397280009954672644410448274252211700092633001640894330838236828973085580506827584978585288228137738288363213660212813091466881429262034755262906735720298993506783735799415680616951099996062516381282851126163117250763070005420074855120354638013990321455310698888267900505918359958422921239039636603153823465194310405908807167599405271384934577826267867860150639931442322368022744411230862399636582296207645712543939408339159412486422959698836328282648168372445862991152860722506962454342487624659061117974617682020589356778963018393669409672665639656640314733949194917530713090484326648323667686180440449831725881322478922851906670954997657516829389396413542993706274042847815359159409248453536970861157754866457621959966719870280188855830784565092594059149210224860210042129902675386546231843630064355019777208004505043934193134695614103955477006683132283321043237035786444171306329958577390385128463253559020519336080324378991019739388715587737220376558358681137786034348258154865864336627498766221668025243005)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [376077273344552,696982703330719706422904815858779738319434,233964330687434276836663131419840522909,92816550284115577383391702880957930651278005152414,9898935108905744071087423971830436,112484330149,631635856185367139739608831080037912554152,265991427100934532141820587,167496114978406940490832779912039279314,20771653682738346421855246325656376,102284045212,115170388893,751371886901322535189601043916280867928328555030031263,75109738728690418756195016480969272224,106041289633,313125069476415562310036386,108808341820198209905568675,588049140975613677539383123599038117718954,3070196483567473486485089397675,459410703171527897864088495,459410703171552091414866865,459410703171527889273858995,3050406367162404153156858981301,681289310395678008421234407473126102320622411083295677673110940599,111411243960,86177917881,92451174874782851653840781672778859896364022016954,6155238497495634208267893216998075056814677799671390710728,1747773322424286366500022733507257425112046,83085918346418152130749737695891074033,212686865038479993867625038095389731826,605597105217818751390083530702943210985081583761725561057386933247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 392273245840813701694493010456102332022506971237922577618554126533313600964581507981786781126927293047549331370761952313468346910473201406215982471416183429329346461544038098945197122346424962432279365541611303505291028744867176345580009983004547978151109184068103951826641029315152410286796669044090850800821877311954749867189442653771164792499700461319356631663838543127860442431618409258359606429195065722473758244742650773412061493399077471616179823246330857438327882118371342463297000996579904893315491512601670014915297805677523867157563473248133683478476134149774461923575174212083938841488026565129063932928254384403869699773348340155182359381059420621806468935943613983703045732820604366095029831235290341302074787539626634828688062306661859675059694633367404629086599370124596745496294488592005810404250911944556219084666683533398502062335327157074280214871262453036569394679655922071254920184588066286016204980599733352168528922822829705409954621753308155763720781246876370312599187135705153709922809607187406793116748869390502793338117660075578427517923754226652809685218682896826512795344770079062238450270577442447702672616680915233829490475242351458675980048153110391252194424917246473595715430945839338698193710268627709705460230505652023129891577392864258026815942617881287093545307148050400906462277701531301957120611476730976774327056719863504276341655765469080763717101005994316732020471919124660933018328551045962071146726146512715798918808471718155466138088514750711273959461392152183601735690643071871213436154826357228221904083033340991881276162767596838240315136669815997832344347482725862495221016252434559486943688960060467604484004018768936850781678352342826024262231725478024210341704618603205600088660031289036569865061907478524676157744376267764365498496530176323851572645754653717951652539534043865964997135764364271821569985334192066013865173395891009181779676703524403825408639867656985944527119329763877571503536137046083702824755861651795856471122752866872648022402043172709914685559080830022456965281115565094910948519398963942825340390821895702659185519040928296455136364730085753365961704953385662641826262385935382168978275220228632288327008776892145155482125196262914186035248624995308306587458423700854457679233256434054479530747796829076352048519671245266170099439778452642134419361213350974752786880791680344781546510333785010655260443170310328744337244352704561002042452124009833569558741141978397306350334564289807703107429708506397243055232155263831311051363682298432430614871167423431570900023029366545571205253145710978673262156889672612334936590901721940809226341953901124277365355660599938161711932377287839866330838053515120805381420558474424009658385126218209306991084786981108168283632825605626983126787588136170885277031043692161092414960510383622875082350709514761906181426788212095510280190588198979789)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [107114834995,91720201037759098533807593837351725352028902698066,72754703459,71786506460144258936858119873542564965,861693318118924967775916534887,3134635095102958710,20771653708129330138457019615292536,90988513440776709225038431227483903580208463785097,24502270023535241852161637049773225,631635859755516942799583274856517872200878,113023102127,225988962712706653615750856540246944990,696981374102783361978372308610254248520929,83085918475215906520611185223248293108,6155238497495634208273210128981214720306293027912512089522,3119739471842978618173023202741,102285618621,2535602259293131190784246820286,20771653708129329976184471011896768,6155238497495634208273212238540003357708957699742738329028,3712370870418934194044774326092335264774469842261966082678204784337008451118578199942303247061937414411420555602960494076,10973262586474634828475087121667008503187942911]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9554827735140585001625054279465154620859997936078198929642612584780564958327710050871246645259167825710001014895982472879741239430133420770129833347019176678446900611470130122918357527770799136142807896115958604441856629388736483821450156628479047603772644007948443688723003341971981965081701379440210913671454969861229217558796409496274131742967786649653148705891071276673508326683515037081185866940424109807713665314064055952580914276220764473552897185587046360494627012392225190718472173558742459776329435012216274893776166858534577438094561874644955770968004343955469806043407554609427641489999806834891518088827932259113781598940659683411744802070173909488646197134168300904067850743906264823894654138962833571578845320250349655146658167859957556949933838368429071562137537738774072850698706511832863616446292466772889016208207006172486535651841875421431233924476402656188640465028589283668113770361445118844268562743404057383069350712562733775771710887090366053091715142334526723598917608319944013094476137445169267990186620055423686560151119166220329827997665333632925142128623827143283804846915207423328836302328127336464369141862875877475196878977379897280827939988467591679230065299308209993278492648172609818722969375208321307616357521714397961387956832804753618194898142524057016814131066985013936214609108083423269611285940390709966980695218295262596382774374390182569538814482150398433622125713414375795418537215578671925630718125777794013268114722309149729871855084690865465653641341166938450761194811509950194361085492579539563617373514023399013175799779628522504820224744332355158824519305256578951015970728411877092296110675669369843589846459192368557144666431525088274190023009814121077805179434777570873595876408561352917689753870616741028733026912868511671708671133297673178832106136080915891688985411873643847382301550808224092305338996757820971256125680871867612894881577785651663992324119743896128675313513978285981928242229628831971007852944376054964271282683370225415240526468349466887208945437731004535715926785083154165487780949214846460977201232840300659495023501941180205425986003322175372632281563953369524550266051639125938804339029480854273081170087391930815337726775654591317951282518611761840887049661403990488832088617457969198957409346603321487486995005148453681291884386257702014735027803750605972149731408776258278966286902840559763199172640784114618111949448188306834330014972104595750887551471381164225874497849358283357672031757334777897591258871083136373632078075541220603993080290059889719736079183283993626155487081159597799620978775050846710594938457030148403720529578942556801006971144232113930405986127185842873326334821323354071348287352853703400704513946253621909374836934125182966114264450264030170615343801746690714360196176945071749828583939622046020475768545480880)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [751371886901322535189600845822902187537389285633601145,3119720129029576518541408612036,3109854085711353904159242661605,642515589602803595958675721652855070469942,85080734004727866412452671871337377601,6277853107273582086370978861794212489076529442171657826166,4558058452253814647,92451174874782851653840781672778859896364022017912,5575801601938799057626507395550368768130527121,3387117599499919468162947461027,51428172654785184451551041554312592192919383766388904576397262,3383874856646808180617545839722869129792172986503424408782425730494430,2243224448661281755179720584708045443444709,117291082197406898147231974490359556909034382995443,394967901467894596099537705974868009959566104661385642373518110713,147561914644595416133054263316399861757,5885495331945646527421622527353257396903847777762899111935]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 13660315712713464244304868913963510859781947590129930896940810962451266852744091644671171283115276414294520247239091428430402504129351390029977291679587504215864173242996329938219535283948360875071997255790303648272385459782290832633773431629947291070435218785927062560794838687874192302042682500075189611461580285832550415365152561811713831379192980479705022511862004721571895684817995358909669252348460517259489972091292380125258938719585552485506006437900561723699413087461355897331509967944623948464478041282319621120068666645831216149563267375189914143920548948408379772953215029980614888789873636809022537530726811114335223681992657262323662979948810751024993942851040528009427046641916855286144719150573940038751345182819326619252461910125320309995762514927201233045112139678901949407252160605441380188766355213978814049684080580738018920027066442865722130341503015284508491364230481697192050941286320682613817708372780668405372975470559743674370534752784030415177022411417043518345340112158530349809446616212819583086676153099403378781945948927626219628140920381521152611124160953731755869864521236548348632778968259193320584371239567614841295020019742021005294633800735329266749585475062687654047290274972063480183182017696039350051658483984370661949696768877307693398873855732322876792667190897295853231072906909126370854805422251652842623694248531994863705285192762038966929278478940653448304576947029466698322140433312902033292559543371793965705188194636487509907903761401505821194593428968637020703564826877133786646075932474042658760264827203406590546064724537172994287234251108435596883858962887305563017227766761303766815546011602757133082536982873866220108752060000329550670057645001816399263619664171529337035732387183367602519291534760093259116190578515190024858660472203455248645151317317200125987783317667989530317199083875296456392386946456571532648557523810367614894695645708644442903213071650469907596942966963282029609141550130131136643519288600911865241085522401516484917608755016189051861546229214992364619107251844572570853993739716784907435469916148761054611551175121214534961986489085328229411930035070153112925468623628921732465856636318644129063542114022028564840324649570832657175353963665487978169602355181167328525789469024409789765134280745924750965836345500408959027356736955106716848067060256199782150664114539331806477956800827576810274488148183126218751913963971457620041148187751993605563392667494536393625257259762792200221145901603756856560227967522540454357496265158539669117184715506157456577960705661926260111853640175743138651514458321016107345290912697865177804525152397397229938649929722412135661945937240280125333643593920192256706832630497589085300925345943126731484936582286104493542178981794710298256833732235146931210148)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766339490633982188277707123075613263143782320598069332,664302963572076130396118206641637491355900,111947723139,422945898536958185842464450282888482108842823777410012266917966335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 16314721327754497168906147417827023772501707212624519820937598016761257499216495219116423592803881376595542320442294724082460668502845099630048481497739850139558800410490819966361661368836685560394262093076499909990994657239904129371195270638205768311236471640409531892734292870562966825465267643202081359584274400429968113272554077999466494037813497381100410037773578435022436338373608841206386269666014063566800136064850200021920394018919227073736518465360087374316981406693252436839098517123457376297937702827062876819637308542371425318585649954881639116199215024123398041382727173628034144216497051328044139067750197512435017951971835882694248990451082524530211662229921627641137554970002891002373419188934168510863623630707049065669658011602145856430004176443581134284800807520279303159115183081198013936974147019205617455509415465765423145161264886088412937293049664512676664479930635856796805302986069651119793131837314782331539445701817889374572401425001537209565612766491529856022755901361236519090813171258082821495772334893014323451414907939128246059460409053220529658800967146124666337001472189518436711690005212458225021947900081659768544013642314324255248749002922930202775976764030470954652856000861742559682272325222954433229246706268424260283021600279108123678257284652644473936923596062011281363695068348567220838199376276776582366156171660069099678091555567104736903903994775328153737867914650133297394933724253752886094500106135919516073458387522787882761165041962048191516778386837277397374183766291821540478910802276505884345112877557651325902038129068263364956953494675574117897006632616412565377020880301098433603531041217769438494945659421410882821533152227772321949596272517454518516252687535058718475354314078000207736923906916698052587828707237128163113489581769223610068444507984893565235055523602048065952003647992120765985511639269455144447288297816726990213546808425606550620728893895380482143910426175744028470896647926116281740912003212303307912457610073624102749497752378394798928472419487880984041772548819940821216202203229870396061781869443322168292661456844919439063830278127787140538934393349163323834370302147160479067551677884239160741992190061288283970935142780661448590836180164730436727418113976305381858377239382614259542703649966938562175736442230415685643176718115116897259460591667883665100606287278708786951646836667091457281060224565960001129835176535285247339808709001025341664101864865760261406879277475941354306625453775359843709144763866056321590985564487973815858576670741306442310863419298493673421169872686249495110648086976902320380446266176323012468769059738183418902974142076733970467001225991703410465570569599321881164539972869862383734423522549748946263619815722322348)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [47857481859109981452440282353535562250,1366736169058315742149971058020191743422987,2535602259293131225981238653452,14005918903577455218296457596034950816995389967,1867721903437987492741548052949381345872400380730290416328242846301112475176579661,766340586537131949090886898736636221115442658728620632,3383874853633603137323452586438861760473944984117250489132969001890397,70000501414318613706714248828699617566739399476815959560701524695869175478777079219148399747075060331,110338683500,20771653708129331003238309365985901,170161711646019445847478137870106505841,1393964742615557007960996494420223915995766,766340221607830099074268491983114377874826180414157440,3279003203606327938,3525934928721257513478408778371,307100218765186205999903435,29518267666326742807245,27720702800966476900917802800864847502238813288862525600119268866182787815,170161387176995479577843656787973714855,27720702800966476900995635436783834945551161043615320904500969677387609042,3050584094753224587554454057942,280467981378905098139188776806657095146423488477266813985220463165283503092712,470414963815419048246561257593874002178269975504527057949491642983811498978239940178839048892971110799826508049200127]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 314142767062627646380554676709583639576496489242984285269649573379686334966873178009474435693539497477909188873629399945355714772643549699209423657947621109643075018403080345437345671595031433455946666640557790005830026352620918747566149430210887947455166658959291341646309615936653617781901334026638862812122973186613301154014601970066267423801920429489507031432139728768648149424973728073450856593828374351902672780201989906913658800606713936492051191123434598973587065099263333142529478954161313911179031766924787890095178970676124121891811206349268281682007539660095974655541899355701950931253320567283547790019717410266332351697555175526766584703403630018283710826525023979863552662848247873854488880140582355164336386908903951413448622518719605358290751619790100511115284979292279288170022947046703177991177560254635607604515993341720309207097545876549002282462845791905988787548101222847657190235427846427411413093475119995256028010994424130494663371915614696689548447651875327516674333340849637590260561940285245520349466074378699956082496116815530809019823816743801609071491084284082842279770373866400655298561957698344246003248082671199525024299419861483948175614362233744870701201520333866290046211895752122575311597756309728612791098581016779752484471341266089812622185790720475419314993095911088530149856061306520981899718657811223827481467768276708328649271677620742345663016892365435053335307530763783298863985195404788561969365756862285862369481788161622643056417361279228150732040398887361252982141783571450061633166798325570878139032971253375286844041953647773466482563910916290197886308916914752044494553904796637170024696020267915303077630710468010887105651342377926218337424448693679374498992753933608202836631066967690027328400778760752664811723148566027896703565027880804516437770586442565838134095382048840318628266147130362936219668569415917119728004109919760646352142205199077548817127069240666948745769700967941197046010582663814602098360651264898073199977955363097025167857866061194865763577284017055532945034167796847186579830172696503452214474169904796795990007653296756989703433611700981364628814437173451034722193800009415171555440011704286454807863684364385114199340676769700575540251441677523041131716339962018185335288407966471714858205550488936001051533273811512666584126729095903111659382812471847774198253529179768440248257955449303958496806277397281735815539006993475932972879313665061920774287202309359158090663442807526222152974774047027139143751479039008018504163533202165152307138434207312699843954657034795737321802771208549539049080437732236568334461355414714232092409680613503395399394215706180698065041918721818179908922899834530057427403685459271763332636783549828502223148729399504292810166407556336549290298497708688066627983602331902930089010379435645836484277916629909841)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [413070660843945694743704865553647371668801076938482023420011132129,1301324186657560040595061271563702801183970,25476618036262660111165412687459555,27720770243617870622814557337129338234444907775299866097150266677113304545,370924256541090925082282944467563328917872356358290772845678159240069274056172,20771653708129330138457019615196653,11419293827322010605523841900147991065182090735,2436547708909445906497670952432,30020214460022180287273054785582578,20771574454571847336582508207617526,1157163764667595236414793874195955537176420877471027802111399600145857856567981822030382020095]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1930793248760011199051874775463641579089693105760426199079168686215220229338575265983507541819668056007733565351146802345254456539732690201575155651682562555610573471639320050440142822290416321495229804176804826245073226862856826010063956958943526835411217038087282022184368282504054517608956997353241938226323023852386875562282760763540110064982446101449857862596885880088086712006906071372204452013285512506102073725900054889178693876431268163723865542169104526503590148738032532561652041111945022613726871049986070531887313394590410909701071437170315617901163161031074398920351437474351370926307003683612558856846204878238180632273982633677967082212480952838377605180443686513642845153907705496196519829095393251961390898412892063586592660943226165858480320948653633800245509291596682253563055361583446245655722056465341290879538505563686704865156667051887370411046631704593279792275167153357538195860683469341502537136560639896258963781011934215600491726910908754536548299687595201238578978433930427737297820228305673014899728780243135636244569232284603093342910866554697038460591470342742521368319961007472704746234263769114637836758567739239661673490372606470961759166429872960315329930212315418392571718657414451311522271993810902391643971252890327218678196276123352170155363178844055706535206170255037882367095298801568403420224603119914503165998376488897345296326284793441459300376093006400846539696446255436956444880293127968724900652847551426731668222500174291334305069506645747754498459893320249632711494963207641420050966509439420640276242084195046126274225719609153135980869964771992293811686386956173825250367348734678727192251388991179918287703727853204748919215826618236296975925015935442566021394928208512206702479722811395202325664529090397336052534606698334846713519504395945522761306924374477922544254592215692397594407289957135120709283512363186663555215813812657772095861745855746138415449109407891658460184559570792991462388609581785442854592906395692103041496866479323578492491998151091967017030599016088971447309446172043158916571937141356751226276727664268263413482332593853327377605664463441824953981278805347296307729761354913425754525646515593050108700889384060323672732577910304541223382801579441781399702249853337968844014159906285541816958594982487722158686533962515073475862978888841017963819562797884838791967092032500435048153602819938249975770802006301554375938098435365815210102991010977878414781463215344234058536200828131780089647457038300243028392570849149567739689469728289235048366878670580250674202104677322077986641362006903206527916394013342627190323846192493256170914490162122169071903697207663669453762043822632943104379871966366832332299791501371566077730503518008642692406388050823424703802573015295738496)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4053716906638194343,1393956765705960696545838959361300714239679,50423664653801964467271860856267369742380960806898656083359584,1252323525821113308850080198654436314691430,78432646458880715076033638846721898427,84413118002231678505266880406065493948,1897364678614051266150335659495418652372489559909191845437004980025347906953721815,11419337390112333567642974774302405551327950815,766339490767786674756798259764529127167402139857893358,70000401281779156444398249256969915217955724917349148385082602645707230429632025465222579926645258239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 75259460495933069503081095705664916927734129088986566206559107170307273259418810110403610489973335315670198441282175428403094970801176317878604756281750060670800161516780422547018469338622108479730688105002593830694291362273928255644819994988791514207845797772927277740001883629010218213985534836132659082037257036840998129053532228848643331957550130204457023072360166939456382222925012623270645092322497703108669102316040040273100494996528638218794660057997837784706424792626898439944914307256014686428577656374881259775017128809513122954061206406055019360514689427005691015473146266750936057208225009378177537410199931585977473606329467923617213337331492037249968953715719329558240527560645161735669318050667297664234721339775948562051872190965392445604010816974888620693783122881105841117930228007613238694156802139177692868754885633900747629835386586707760790766553576558335156480823700865245652573949560867043964252626225391216369227005970796055703093113388227429553932559472216183506326222400513321601805828581347525747507153339954183448901147075713901164489809203017070210517918422044816101984987361400474324265004034450106636499264099384389919884152758501986626420756551311568064532214174035814882517063932056235155850307711088338022696306586956631362088208034333028389803268016605598980951896729750037319498208498139436327779163491989760841049049075379552765954770896321379641705072256969115437017061399801517453488271499383271986216769199709244679917548080746303622860459500984733163801985773029673126613011782871861276162137188373066363168416635677067124425117412050391628965986554970238134057850972814315854351719052922752717326749941977919431075952002960220762637006183346941432343489407392469454887352116900062210605504994788448959560105702444209716370559688420518621220988993820823703578034217921694422487610832405462498065872444193193213672879124242001866311686175955146992316182083643199286642130082973809325277290196175806072908978210581238790731561081049130699281083965783938792009656394093156307902330838388076525585162245075948443086598937402294078148610750107254015800228059767496964670675496618133811924672818635697848188976955098180122377592130930826090055521122895596078228568747740318112302514596765286930418874018619452312769466802299116770565821187232592028684099272274246360805756944049138288889938851996637880533979701638434103211899377155320253929520824912681458599705849014393545990666484125624529260457710364921458783585650325845121402812785404806564566268891808945704076686349268951272536784860375893201761171764356466240185877126670951105742844664678813608509061497047981088068806367762074286885203152397533310456460611966869833943514438805732022263048377441380217869009071322425137371001874307794105163695489053548617523424355834906241294808)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [33207742636835680073763,305892768721132872779905060,9817726239907819556344849301518374,96379582503,6155232501684810001286267746562058731955059544975639754796,27585315141253940307407638193158189,2275978631354413439120265872666259140556846,25962752021863695222973909487761456,3793203040733890052314861680689,3793203037191682791817545267250,85080896402660028639841881043818788916,25962752060549764298605005357627446,102820984887,3783299521304672359502078392376,46773628239753619989043458146156486531266333030470,25962752060549764298616001279211591,57850286539813209782344,3179184781838709303914417502281,696981374102832854185859927442766586460236,3477194576313595981,3080149569840360739476366964822,3387186512698982193708495616087,3050464403865959064571037169752,4558164037853526107,25962752060549764298607202233399389,27747505077726246326192145067980894,3188933404174858335,30830530399284500837729454212954209,295010370147111142920206434,30831174205477067134524206997715044,4129915469156687636049093802086,85080896432399607639446655659763578984,1366736170843247069839331809710517230876778,249905248999749881418699834699969443947,8386168829587821785941469304922633208617346149904839882868,3387146614605051960194824255606,4070501601268664959395666344055,16950243347468194115653557255138048141103118458,114741705656808581752764157055650083207239662286972,152007945772857442984475133914417482723233639610502,4053725705953753223,56965455423790133950600,9087004830548429895833728833829004,3783299521305176830842949810317,25962752021863695313052503131994254,3070273862641348312204681230479,25475964287855740921818967542937746,158196387578636864997517566537238755479,20771415987368700346638795004623004,30019224103154753232419264168442014,3109852876785534289526578067616,113023039650,696982703574168051256404607313320021735590,237952014833262274298182202184164391081,25962752079892577412450065658689706,113022515371,3152887019799787692,16994077184107133940060226876098524341631662265,696982703574227486887171118535298458204347,19554471412359263558652876796737732,19554580369218378979874963997866181,696982703574168051256699809261694903007430,2535592580064073812629827598536,91720111731332464867587427754440531848876634519757,3763492480381408725488492263630,46407940521975494719792011431004734418555417573588,1065680231598922223085640093042479352474202607291742423,33207742581858219571417,374779844185467209630333146,25151356648454109460826506562877659,9006469462597277129992961671117023,2416720115655295435849331292385,25962128096456822802563098969946339,25475964356764069755843485191026916,2535607094258377719380438399206,2535607091896960290760428533992,208698693768209177803554119303692466409,35569520432581857261803,4630195248981489900,120899075936034176599931118,120899075990083970003450095,3793195778471064201276532013296,5709682305685904842409565089494804263347337458,2535592586705838553247386482936,139584602390105143936909038490342911011485915232511,101554786866472840134736130,2416724951358573955940830984451,295012731618618168333973764,2416744297419719843678114724102,166835558225157411559621539869459724556,254557546984997085940683361704951363860,30992789678531565876379086517942550,2972734208815282476,2232423153164265527171082471880251886254398,303475507503836738975021376,769332645897891333876161924012940031547238913853471131,295010370038993982719670684,2387020432536822460557791508894,2387020432536786422964679522719,10304702164988674333778257990629798,303472260570588820533885351,309522055369566926027897256,303477131033490219975063977,309522055369540537748830634,303473146032329752218122667,303473146032329755440921004,309522055369566930323913133,309522055369566930322864558,303475507503836755081247151,303474622042095815880817072,303475507503836755082295729,303473146014304358592362930,303475507485811353939294643,303473146032329755439348148,303467536960929898562435509,303467536960793559120591286,168832321381054180446927914615681792439,2486071357322685578220997491128,20771673518796736163385305525402041,2535604677587492277819413379514,170161549465982869734056174963562985915,303467536960793559120591292,30506655646990759575740054005922241,34536232504509975476674,303475507395677780148697539,2486084656983738143638153181636,1355845140690974540594698501302446861040071,149815114156331742411984567231545820712672496171475,168832321381054180299263775665722472917,309517775202462680950520278,309517479982376745077553623,3675253993133488600,85080896392779479539679114294409542105,6277823170601760645209607330547088672778678560923004680678,11419337386788289864054925549025337444060117479,309520579305700488205842922,4341982467162585579,930964861716930720564104907504117656496488217524845043,160191365525838453668683377124073617910,309520579431865049446627832,3723874771756449871246980299258,9367364118389072797346693859830517813286747603404115917311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4019912586800561493276073517448375839608746806357071397190785278725612681303153327430515761791628947874641110877508000381899894747055393139135546238954932142427766202526733592979204516176873271750027390830296808275195134101077422545487906903063825137960009549062260411171655987647592717066027939958197665200891221364886555204644110026703426764555592188942595174100173413274367292582957565401123447246339189285713829135378265476489435003512642301980068593788636398558088450839249565582809599363825489814012868608913884129755913030075233895776065970127302879937892346658203704519494758638980891786509290717842050550650563601539620409892347761518132715665990867173814298318487252880147763546757215680707748517104970657679544862170897688768042256723132359585327027567836804144201604970770328443263217407993848544732381188582327127783411065653182852719897543979847156003953345254329942900787676412674072176951002818712107190165769003397918640321886267299666758787102391252907806915671877366952911102399389351199273652980470477640669083538982074628300011497163386423101359400748087259754323523166651355127925081854801311910592954646102552519127109819584992719772493288617788287580615364828817142936593120802838279171694797208389751439126638262761020362707473631512404186265185759618508984947426866125247706361479000715538284246835227976638350477475977448289922656725128385736211882707451857893154803747484467332996874423212971456318517217934180751640974977413986046283484136489474245299557658790350251445730146414556723516915288377282112858209805458092558918144225254684514517751127829239810633714442676926335833039356222270112562236266070577931788638636175284000701843726939680884643010030601816149531232049018607524011786085349030764592862810410452500798859338630291058714479664570855433017521088133003048089219081136926258691912329098403343220600996316878156941489412209196454680853762661403770654714013472123144981359492102642335486638816833961638467717516517499682635566484575617036884611397476181395333792707338082490367406893479809728086495602208309231581587987650318253065756290560850191902872027281593332658570221823026170529428470459047143210645606832831925805394230121708913922832698750004618636558364278846542392603763924095842263411223362069475988011813756991823750663088485783297049047928475859173074755492187117257689874236754744543113671686411544583302812556725755466328932494412030816455684238737666676206109281494800837860559986559597963359116565254063666286370009770172627606398965395788363479684147232259624073264428004935433692872352028942493324393665537833009740803841387605876762314538341011945494230924227668932607946429238852202237977283032377702731651687612879500064615178349591923071897143025451073138013233464602054789666644733642868855354590515585484769917019074442122604199872756702638157051859660594077054189315448537920727194692257523546662335064268567755886226101664162501897991215066447478198144248268334981679693355168591470699377685404262371899567994931996219756161163582337158447333864214863823097258537490735551212589325257229629504879548148692304398574266931380931067442145488534433816363041475723477421608867306210511588431599232949544298634885677271616194050788062705434615987531690074168178615476050160377504749443347633223337911727912219499416305940050259684673580)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [50423762709560739877744635079054975602062726716562341185010191,303475507485811354744601105,229719520333741153487632914,4161768112786192915,2486084657426514046808982567444,696982703330828668121708516710847853083161,303475507503825743856744990,2486064103029898140691167951392,303475507503693801656105505,8608964318364792390842221306572133396935064100,309518217924302857793485349,2416716485631858346867571636777,24352332554373275957802,139584602243089200070789593713720286067155781237295,3783299521305122776637540645426,139582015476439524382179868482713238517459620772405,168832321222578510243813898362156694072,150546087851787397230952756506437988884651192105544,1393963413225331649518575125519427051633229,9220421144825246266970345319249315920187406503800825625170,1383074377483822015492135801371010528426579,303468423089304753520982613,303468423089304757815949911,303467537537476436126546521,2535604676849406111160065473117,3909388382436473439,3909566512446978657,3909388385120828004,3909460959330712166,2972696838305102440,3981454775251778154,114736264481875807945279465299181322489457271978605,3981659298641623662,3909566506004527727,3909566503320173169,3909460952888261235,3332927624226421366,3333000207026240120,3333035391398328954,3332927621542066813,2535604676849406111148790135426,3332804476239755907,3333035376365943429,3333035373681588871,3333000191993854601,3333000189309500043,2756530640375397005,303472260480490426820409998,309522055279433352237300367,303476392947519296515095184,309522055063260570123516561,2535567196016494986795332614804,310712679785004512639498905,288967805480879485017897629,24795396632935279278752,37928667783088624908962,149813597041370567638409088542665610436594525354659,499222575659684,2972595670350183077,3405084197127862950,2972696825419938471,4269801718156769960,3044796200899721898,3044796213784623788,4197788104585788077,2972696838305102511,22433925260088940870321,2684330109825858228,22433925260080350935734,22433925260088941656760,309513052259448694551624377,309513052259448690256657082,309513052187373504032684731,267204780931648221076175550,285334240503047353600981695,39192738496,2972696838304840386,3080783214866217669,3044796226132654791,3008725622975838921,367281180326602,3008725635861002957,3008725635860740815,3044796226132916945,22433961288886496770771,295010370147111172987042516,303473146032292355935779541,303473146032318757099748054,309517775202462693835422423,309522055279468545199323864,309522055279468536609389273,4629964325499452124,4629973128035973855,4629964329795468002,3909460959331105508,3909566512447372006,2900529283439999721,3909388385120893676,3440890865148443375,3188689286016154354,3188867406899854068,3188794839132420855,1274164079133235078681942219461672387427069,3729294964137343743,3188794843964324610,287750321146750349220461315,287752387290181798282607364,229721881805248148834564869,4305861304722602758,4305687561752754953,288967806904047753592552204,4305896471648221966,4305896468962032400,4305958044299377426,4305861303111990035,4305861302038248212,20771554662042018423106774143875861,4305896471646386967,10660883300524748161481783788221952758174432024,4305953672291433241,4305953663701498650,194659489946288528196287262,22433961159135534758689,309517775202445088764476194,309520136601859309996358435,309520136673969689182354212,309517479982482315373722405,170160331798357776193913308014047148840,30845982844473566051114,223676071791196132978899757,281709233787393999862151984,303474621951962242090220337,303475507503825752446679858,194659490793035636012989237,194659490793035636012923704,4630120473598901049,3405128180814592826,2900654627765566268,2900654636355500862,2900637035579521856,2900637044169456450,2900458905568951109,3333052994590620486,2900529283439934281,2900529274313128780,2900637044170570574,2900654636356614992,3981536151189994321,2900645852342008658,3441156977833556819,4017688098882206548,4630107283754335061,3441156982128524118,3405128185109560151,3441165778221546328,3188794843964259162,3188920188289825628,3188867411731692382,3188867424616594272,3188920201175382882,3188867424617249636,3441139385647512421,3188867411731757927,3188867424616659816,29517979400753062624106,4269924866682534763,32173914217391661759341,32173914217391661693807,303474916955596091708783474,230923574609438721526709111,230923574609438719379225468,4197796888599280510,4197796888599608192,3909566506004593538,3909566512447044484,3765464540254845829,3621327334833535878,4197796886451731336,3981659311526525833,3693384928871463819,3693393751003249548,3603312936592522126,269622631183768794732411794,269622632606972250365344661,303473145924205964878887830,19311171596151813776082063695723417,214004665090040764055337884,2594387858308447136,2594383459724999586,309521022117658833593449379,2535586532924921348221964860327,309520136673969680592419752,309520136673916904034286505,309519841453954130643532714,287759176700890805498821547,3675247370293918637,3675253993134013358,3675377153470544815,268405146561409287078230960,303468422981191974185024434,303473146032318744214846387,245926084099802479618866738137270926260,228505427822304283288058809,3441165780369030074,3404862069740026813,3404862067592543168,3404994014356585411,3404994008987876294,3404994014357371847,3404835679313476554,3404862069740551116,3404994011135359949,3332927624226487247,3333000207026633681,223676071791196135663254484,3333035391398722518,223676071791072987676589017,27303361114261061024733,4197832090420263902,4630177654647831519,3675377153470020576,262366420385347144805694435,262366420385347147490048998,262366420385294368247561193,3909460959330778091,3909335605878340590,3909460952888327152,310712679784986916157438965,4629964329794419703,4269685155697146873,4197618765568097276,4197618765568031743]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3800799330715964756298617090954210690641119190606814022720150259229880211841879045652857833724009432541624107321744116581071299019320176398767771465142138864572603375001030720020693470584146474616452763581312162502427579237337116601522359621459945024868989697034910237402409239285099874592502651809729633479969704906690218359132880086744954195899810546935931715675475638406069517524609132779697421793411846320505611154157680733850457699764279969595149588517906417836199173947616396629073699158901538245203116680668252650466192396019104488065674463859290968248880828443918099537423413228810279940500001207689765514597504171142709028468499063054345937415370193257482267323607985906384375490026035816405569760021599048007539346687148719134405345581014110423606966179067155083340214936108646585762424869207290423594687724724544937040238191804485302026622360322479139029636994938469999690666154894319318369809220267986557281202991973956182987753050754209724228146873125355772741051343259403956955673245343582127715329697838714029453550149557384888598105771899862851277919504601106149310591975715719162089815014770155609353416214223504972125464396947832421055600695705740041954653552060257354960827237597007555857373964164978974135658337152893085386161116826904860079649621511509651824387261091901098785818285663108327910605533807391019276845196046081517038024509399605646416280818181598300286832482575400278846105082250422961789406082179738332244112326230039472653197953055976840899974756920404271653942382367750340753008099984809931614143308649095097847822000196699099864667651788379732938194840617381362281215694202291100033159324605183939387067591077855870493691836720821764535651453184726195087792756220541857730809580306744520633721605183580113372962658077635365474215331942030911815454365338736769366547746405612506239003722585314142589632375101579176363979818964084257092595191923434602784967725265999866564977261881157319774676640013504621413873267669612489914820865740622225017216415947053181039943543800018068645703540897142083971398401442205093332372920316987469311355705450666781457910205659991301051258435217959743825216519367601082587808773353003671216683305366623722603291656631124077417318691414004334485283702626415389041936453451072177593824273223853894766186876724980332905420817024967121472515261586759174920113644953682207462734165952912776165324409589922454414125426182333818845277914272197186520770415072567448349520123061535523569129215566354587842254877460941244875453829455944715053535732889559734876622444991115140307544624601300644247430352001872824246983614782721640898693210456731727844943517905738682733106156110871738557364740630258314283022341923489515257996308065860683099603951870883964493575473864931144991383590513542277069187012821701409954129729378297714614473183304862411043117477518910973095918873137167776144435929880382118802004490558775468031416571997096590778235697704782476553342513465147529828886049349244489346367775951431077094911339776129901020410917775531980060616854052726573066242479336544216560504289082858639697389725216256316051121865974036436759570515535306119016349931377009517489737312771931753687175679198432170405841686565724432725368315646625053770138798793195685434731535573405043040640427995572536145409190990449698633568504037277920282018040840829171359927230530233361948149913473193503813865260190923892123159362443369917560884020944563502030857613156975220822478842129305261617632478380172733856887191861285484901992806039411420705614593629649913898113617050918165291172556478403555275268984804932804796365515501644154864530924109830862223147945928743025562217351267770740396942907981822096475139169075615253133596881843292886012361)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629973125887441922,4629946733313408005,4197618762883677192,11196302709554038002437967090808164798986828812,265991427100947728428841997,3440890867295927311,230923574609438721527233556,3440890867296451607,3440868874915888154,230923574501343532229311519,4630120480041352224,3441156975148874785,3441156979443842082,552017923554339,4630252435397295140,4630252431102327845,4630252422512393254,4522135245129923623,4522100060757834792,3332804477581900841,2900637044169391147,2900637026452651053,2900637035579456559,2756530648965332017,3981454775249943603,3981632903649836085,3693261768534932535,265987294922175630145371192,265991426992848141084933177,265991427100947726281358394,3981393199377562684,3981454772028718143,4305817321573137472,3333000207026306114,3333035391398394948,3008628865952595015,3333000191993920585,3333035376366009418,499217473944651,3621331733416983628,499205662719054,3729418124473875536,4197601170697632851,4197796886451797076,4522135253719858261,4269898481625087062,3981632903652064344,3981632896133643354,3981509762910927963,3981641709677198428,3981632903651671134,4017421996933463137,4017666091199183971,4017666091201018981,4017666088514829415,4017630919443561576,4630212839019920489,310712679712929322119511150,310712679785004508343483507,4629973121592474741,4629973128034925688,4630212847609855097,4629973125888490620,4629973128036498559,3711282790689913984,2756535038958845058,2756535047548779652,2756535047549566086,3765464516363566216,3765460118317055114,3765464525222460555,3765460127175949452,3765460127175425165,4269872090124401806,3765328176921722000,30846685441210545355921,4197726519855037587,4197726519855103125,4197726519855430807,4197726517707619481,4197726517707553947,3044800612368333981,3044800624179494047,4305962474826906784,281709233787411594732551331,281709233787411592048196774,309512757039468324679859367,309513052259431098070613160,229723652944902799149251753,3711405951026445482,3711405951025921195,3603317335175969965,2720363305428270256,3909562122722032817,4305878894226128050,4269685152475921589,4269658764196854968,3404994014357109947,3404994011135884478,4269929247278513344,516831403195585,4269929250499738819,4269929250501967045,2612397857966013639,2612402256549461193,3693270590666718410,3729299388222094539,3729299388222618828,4269863279802072270,4269801711714319567,4269863279804300497,3333031001673383122,3441117392730275027,303467536960929898562436308,2486013321947007974538349067480,1881896164923706841170562727132,25476301080086993326602535302839517,32026574447594496015583,19310735835213356224248912769662178,166837100104285914661407504112643718374,27303793582970590903529,3404987431515077866,2486071347729567994364770335979,2972696838305103086,20771673512744137981787112181087472,139584825713379045344428935286294320668380351118579,2535604676848541420031610338550,93546988826998084228999953773941633604137022143739,27720702800966476778378025561662087278906510791680042127385121646370536747,303467536960769365300428080,30993413601521029469472809687661874,766339490232427210590618439223979040448831256431443255,32026574447600938794297,20771673512743252177695643003796796,225986366395878851690689998055749369149,32026574447600938466623,282921259560937452515376449,231611899177458041499757588952894825450457209312448184908515029275794344426820,25476598182064921902456563477429574,14005907968678642374657981965327813658442382663,17039136031954539468106580362345307714554117449,253898044223660273414209537919718112586,18287651050789317766623762421277597601055030603,27586226269962689858565979924741453,233961733657476848923948129604219092303,3383874853633603089428581581936075520107104504933775153575947607883088,3008767404686163282,2486078611025501484357841337686,22433925260088940871000,1393963410953444261827167907325766538378588,2535604676848541420035905895776,2486013321947007939353976454500,29517817290944800505190,170161549416346775574411043364452318571,170160170093738539136098843215262858606,2972595670350183793,2972696825419939187,1881896163742899047671037574519,1862084287411054504755952762235,11196182912212003443744177429210606087096122755,2535569612686029385852347366791,2535523666421118062492677782923,303475507503693797092703628,19148892524370049631392208384966031,158191762783144862383932673297999084946,166833529924755367306990489536221101460,2535585328722621186348775062935,20771326846014315668791144641117592,17607013427296508956954656413597084,139584602341079223306055699405809390397184492125598,2232423153164186228876849973455645689462176,17039136027963772376227501778199031304704179621,30831134517649563776085815004118438,91720111693215522778893755439002397820667219590568,29517817290953390505386,34387469458657462336940,93912676501207438217146443064928701693198578892208,2535588959633159713592530451889,30506576394641758844584002388901300,2486071347730018369722549222840,149815113943955666828583463867627425135558189366713,6277796211742201540322300211310819128395495582853535612346,11419244814693821592944328088724374150831619518,309515561250812290309242304,930964861493596565605001497168629137781083881967730113,158859540529910643021247144022458842562,303475507395684377218465219,309520136673901510871498180,29517817290953391619526,7181536936630191480219651630633155260740156872,137392573159365415312520490496597586887562333535693,2416686261895387410302692638160,139584602243077901632825421928800603707143398309329,139581792447172245314398615415157402949422311947734,166835801871595610751674585611188026842,150546087824524928441186374416051691823435850726875,1393963412819089168845396097331715559669214,1125539690396528467258093087075662280769813343555272161,1366729523566551878294842190438590854708710,111949757927,5442024358653394169480794048155268032884620779,751351423202092631541620875493354971966421562121993714,252566707035541152793380059100103949812,13827828744636374450526563115664630884045766134,323890235631355567953423670508410389674204145166711263233222660652041683615231]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 377622630672967605639169853280251261386551658026051412657405683985670516173369806233581673370210705665810289448643152469039618282158035624596432286084450505224561482890771601191329334292701672906169527868295344421858853238723279432907654034244273551203277724128901170924139487938859820931534239319415071264556563922643730525174309730688011326538595461149076920840892844269083429232056482137561467456019056283396291820976001207508382502682385729121663490254041379171072144072594796020129058447957955812071994286000761631587349427326043517717567756310257116404450077260725649519166131654084303323776738768410064826388384226718068143416108740220025919664706775643930603640830423646972678832347859094177312864518150768614793667064767251746292042212266810997026271309253574786479445063034853973873031531087662552802165305062132740890617916994263006924903389215542469190388140550531081954016253719772586892015556195966768039839594030937443203591304649580593327976064259208374892838715126097338442830753191886283776391964251593540927016781356779481956821632587742993248259894555205461793698090257345633998064844261700243313490569402475737693175042850372203789100301911761223421920919758067834805325900596418682936750139271340422311629088622051809651999530967961074002624213630545600994109028585534973324486849705189845764324132480535615939141727142091757666962800373563000312839810352095840503724915744467567575819703003194323260428313340079566282440538758973303624538131618478334039474923370258155624880646979004476880094955908861722776851614976333080449893987760330533803096383161305326019608168291553206061886682764466589783744775429923192228691237127200260045926905648601816155112323379830991369688922742715009106862228143711974295666992260801371502369529031067498231999166278589493604155435880228282701199348953583963004385943897750824536660872544757599196619392470451516856548879895314588850291340487892478076672801601842044839300169520450410858116913206739912889214613584690067524571262726165755359371209976775956753406912339267440568888359732280057264032297141385580134134821114301863517176231686413691769809329898568619552480710345607220557697072580452326162421404593488950263595201315972630351901880890648077772224293902731352442149540793830741806254142524895872760374757609193658687660596511978949848628318126780522658628115513025888058832860961921080007975413222109607099307441269052935525591133946163620709682462025155535553976261815854633484530227236770395925978287180738487904146103047389973115735827899838694222719273015675311797487694098086632241019991790152845687924521531246724234192265299854064177197722489373812191642245703996710857579291068772860826461478292715896245789174170635342661159051429462020029747821842450355908529617768497613891362539560106182816362619626900656354554652604173035896214552388544073416252893135866179346289129681070154598245107041894813032459346050218522173610471481658949663219105216715470862831495576707956807547628978757235688476163168758922594645697398140580706590246202582603386092974061427888982504303473651667522239216873214117617056982758976200861633069639497079566025968337956497298773716045168482192247663760352085774504742215821644308343896844056445459335237374881615116689926518435452263572672419726995577658413261968997868832272516567116901461881398516091234975269995252514161739877110494927308760990822370557727122858124985624298011645011217208364246284104126177333001809877835205213783038307346893444911585688761524056352538139800625711293862473210499303845181176524416440085638903787124333593388260699543038)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3109912123005168592740819746310,413070661285112825183680885932577116675524813312066195267951934995,526612886515434710437598868329045621225538194465526058317272497686,751371155659887475368196216801234445414159698947325595,921985396103228142398395948284348578270323052297928350,25962752079892577376419072032882335,3723985993964872083059496468131,2052664329748755115206653801986368585318060,252566707035541152793380065690731265711,199490618486242374711656112,115168231089,20770930647160613069199925780561590,303473145924100395388059319,2149267030023412674834872647353,1203320871385814162893594057709058897395393,34978954355660457262787,2337458098200873861926482231110,751371154990821533360140105781501310017076857495011145,20771544752477517619692218925727601,11196302696925722807303543159143622830148403144,227087997345517377767982329951895551539725551369585415479175968707769267273689,2347403937116210759795710050266,11196302709555417285573582384791368497524228060,25475320552990240451914939197472734,2535596210824948373963807277024,50423664659791199247614907084608070028082499624926667264081919]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4435984773429472690662816865684019663075499563179895008674067279787122428337654444764631745876427346342566789725789748073846211564626923449671333344478335482865081712925604138634261164723363168305013153731321244991925622811220343916394558682274334675789813545377256759051433447832636991617465028182195769941992747070736986427198047505043047950373624482948825302934559641668000300670411789635532525269542872687681779841591645182192022836453014628517675520356711295107970107224866064355278783056236803145475514328968124515909479309923814985217777205463847294317806762719720623768399618783806012168724974052641894511420825239331898019828975819901683486077275012038115051990536797571671939220562316933284676371452419200479479701550880374005884299741638364416479970368455747467559626453745702998956927580327492950166494468693398238903510631396853336112311850206681761928393661752900145392172279533818830196473614905064973594765106077356669856414322790374019161721824727882370120299758317321510531606465063758625778637108820301671550245204851619110315039089995592380253541022469027046940838595887977727684692160273065849960577584743629142102254265675670988334348730967047043572253685650977521974916602449708836864468327413324561559803075246191679202238779244742377674414777478540959142116490256162325343350084940482049947681680061831533396779675455486155202262326814872732772622455366261659522609492982516480860121004488239738462535229996400518867406120857941681984534805119726631630595284861632427605934332454832419054038729850781837335384629041775614252984485436058110490760814564724637332503164045018391610404324631418969693611237922568426748970934240390046885034817005364524463527334602143222014753002985581844913412065017007695931559621075133826824418455335315273639060506024767075469162084212871864998934067543497397978831712722291403200193935612474537410417521776571933759838222684475067587232847984419025765880345358543762703971412300963500482585230796466267177905938388460529148572175378114465924185406539451516598961309942285112984941683407248640403280439208233522591327302278173454070766772237227070958983548541314276006359369561237140066353934826662032769675192874686382311625515614496948827500302934255180050586286497428553637607928302786895557197722004347273180035985018878104044124592454833311482612704885559491775438332358723915703795169116110285355638155221828574788956514602485734360797651785441681870204375755834764180772490782845445308399479819416243181492234341732302382499867335476699050249248632697872381325705798308628190852359815392248077008845910772531611844277068807734502032358758748790777675547532036262434154386459989344232203368098733628025857811341633763495532299912100697568803859513980620941843837635971107401616457752617192483273088243417488948848268196728318622042404824634682802824880952988358561325269784405328781994629096)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [6155232501684810131967325689386121663101942725048895520897,309512757039222004277887116,2535569612686678029574960332980,6155232501684810001286267746562058731955041521780500381933,1366736169058315742149971094079791731425518,9244779436511348947555292360749444049354013621153892319482,5149762884086616146481988656300869911645114106282254367708776643412272,2486064103030636816792233918769,267190907484909716280066354,22828256848330378157819963417005258667040726905921873192343942393834567189799419920747,158197117884052433775464976038967066988,20771168367925819923103115392270705,2357306246882693846941050028403,85080896363045942512174709269613953481,2486071356585554504564597277130,50423664653801963530537104050365564993125820284009435547451899,252696047710892739140272636,20771544757311154286307555879174654,30506011840789780536690628202611199]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 4315175098730242013346699252890743196624666313411759524840830288109483141696882618708970889214597625533241807914644052835205803951515729054994910536246437133642762376132168856826213943661005426363500854824222588487901792554946125385726202997620822749655701169607187373417194108735938970781100180522022227748016782440016723348214302283260402037771087695608933022086955305676171409561517518177846107643046935748083942776523802596149680473767321039616802393837077217480011867377642323721199571821337692176859042112479952368935296493766018933992925900998883434032601744056784301676424451851508559246037387284335970296621369595954591085500229428012656726028903565430872840989099628861118853222426792290478392263876398613247278759594147280903599319264004494289630050693549220913152487353312055371936530355130880587282874302924566453111402777259178396354833342789279463993935983533953923907925230859113563581928201933204624585075501099899528795841175505680514858603949388587273694108139747113585766419809074737587051735485400612405340599592005858269761780270058787121876336099423611007177854421852169003876130443215134953267284022268658520251072984664094923538090821119126007629764289059204277303444085224136348129697874188132824836452797666844792568925650463550592960127973616932977606588419244408190667509797702011529550676681963396692153803386711447147753412684625040445163686593839613250197872450444967632898732778239455049373364882971733662083171695021014423524443303954704269455701214162394206956178141239276493172723706671371539036856597420109503628177355367944536466366204022309501644041262956121535793061520736661357380621478185139430310930015370894360214056034119721629145292120540667185617055091101771683474619483229042687331230366996049193287693302519794281015379356035876157403220535016943096527025533140462051692111921135835643070410539618744394200124101610445704680629680479582655694316691444178876649555431067401628903602350699599217546530415165997904111806474325602650511589678558699197430474416050346019805266534062923818029117640516823576790042364156865349152796960360332111786134729766448968761865141812635597132212811168311479325093687055970329695082124290389839754682554260988212379252645588001496901541190420722838506394134145016242372398667940738592884432558550513341008966596027410911043865118618386093698730447332677213586989878357184369761217630841355020197611434336129759900719437100164411747598694602927415408039967463961818210555424158541348413734236570544710598720051934988001477990351664026154958269752930550774371964927655545751181445831461978624138266231763783571398924401843488832234265196278985415991154444414858510858607368235450790299521607247632606998459050695149751789191550656345368971603838642859040534315278015538692505845698500285919872526716097032025124028994726526158011457347500)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3723878398533872699535383085568,2972696845018120706,2486064103030528730398492148227,303475507503825726674813444,62074137192008107563141172999978584788958110952044883787563541,303472260480384858940195350,42076429604888910598510046367983894789639255160410802105829324442467648031,36011827660101090198072,4139854056583916869717524562490,4169564617526765996315103543867,751371154990821533360140085972051241563089609334374988,1293122406429459825263520948536236030813685130304569937,1822403708002953971267475030613,1822441183670110169463532765782,11196302696925722678557779073427906888511996504,2535604676849117880788209255001,6155232501685077855244583342279334356345392130776618156636,35274390524226546745950,1137492578816432560517221019945269500319719380283769441,295009779742957107436765794,3451230286053315147946606752890573195845467453233736962503878349111915,268409573888073338362643052,204714499187280553262083555272091583086,20771069315779414376288371702973040,921985395790887034536221160320110794003229148800041724,24990117459609284327278731935171326,921985395790832532200709991414574119202336473831391999,960894588506127441169657039981683981242667647169643283,91720111693215519209001475337793766628353409467173,518384359220833705242345829609615855764200594460294091564494013231,303471373955684462423130928,91720111693215519209001475337793748605158269338482,1143477061530692679779044590346987438064622792210891646,1709659701864208183670405047196437050999684,511802340991548881073725952880051229971657041726841436930676048803,154865366161579200798224777933210764198,66293820720945572205376545300005212735207312677667513261999031,4152244857402042474059942595629406985301177202660895294924640540902339,421298184022894505272181553994611990713712672556159673824661357515,511802340991548881073725952879385885232614674101837823746295940090,74327162400084841870794208919684722496706710289500426091447295]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 37132682985516247330932371605033569815284609680193602181666752265846637506595725920914366608118059786288588821343352044239963830495282858419445288435794422798891493520017477046835321709224133157176568118262024871030004434315437187946663954843636269760823640295997271565210235784843872089504495401891983902892636849056862321380010637356906465814615911019428424883769115534751210626330184525689007142431083676457892248803671720231730580890649675454710971194357805535086225397802220776314738677831461730397177141910684017633696468571992344751281575252548663849092886521143608358107145147223316502588442103001078447967492993558899709976252400706646541839230688799988505347695053631901817371561609963845901082404052533220338219483350626357509413782746515610170628994883681215247140631244341336993566563058318166456562956861923091168955737632201454029466391126973475919106762420104750387023163144436997015790538684406666741472733666816167275973397552760577635169627518682002376198819480449029173884659790189654502132342163490199631133063546039795468520507902774929438891346831260020533043688987480997439702640812373152684304054465572124840875020413947605048481629704873956230155127943759473524782059373574893335090126562062760553794917020126270063379353313657221466722424183019153016782987665265028858766206645215219458683132519220752225172475738916410641205711914114050996201860378778964526937055331565972030516746440468906494338460171537606692409585128749546415292574809633642489235976636379098526421438103554574707492830881914266107756347197126930852333830274485863445954556455221763282290169521134775055990012959361634385255057740473060918403361973056728642562984084713079149914464444769276494566220459262405744159105084736172202366731405765839763162896632939027176735458600722527622098581536604479723526050788868384626023197546110601205577827940577516668745171249906145549605814933369996301501242735899616250328338074938119252251955720675142261483279212762299693673008467082771046800712300888802687690667560646576737288818521558856418852996740221724443737774944357162656880299911930568247276969155478246602936273145517341883544712159606363192722286902577110434828994818315400440981037448292571339795932061431877526579255336826121336905000781045370293236495459058544203862754765523776771103614563672774147326401157159021424008670036588807670137170068969163081855613876543968282083111739215008853245792976814457097262762192903946201605630504747104232864890742193888474924577370931832034681818166241277587028583247594851573170853860658611333723178603965208044847464649323209476194096740818504866781181376539620595345977490226432928359031396740864847623163446279624230021105832246013900319990688174921996089777578684841469391719857295516260488847877880634880204700379444744623867421624012080902385735155461444984259414722827167089472241943180)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [766336932470757397026398769698147460309235656213546024,19148456727160570737860093254976556,5983563069550595765312897940685933710396527275351159063673,6155232501684810001286267584213644174398516899732125598966,50423664653801963530537104050365475849348125568142160218244362,2416724951359438644869994267955,262367748839148635733116253,31073909402544640094464521235318111,649570619803360764019097428997460480694083300722722147,34536232504494134936933,2535486183817751905401205376360,413070661334368220004811372306713229162242372988490590472702477735,34387469458659610215849,51428172648776948320934900284813860063971439455701463167911375,413070660843945685242427668770810705308709913916227200046769063418,309522055279468528287892988,1393952112272071365341276662581980935734783]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1066823339674214836402928435246700736413192014037002982493050561937749224552074476469150620207210549036727492406760944213371181592269169511063968455649920141083602321358631433705805038376411458523080375412749709165229850830336776113014994201555494168911111712914985495399124085989100147066877594831308300093688062279338689015963745486738840424613300440689761172861079651574194542321303452011158887541296843952155743685222592287742803969323384266947597666924511537055934972324447344251776142288344890710480771789646841984203531808615757499541369776783613138611276458305592673998448057147530579003288490790621173076199149434436587148996021429291429154336254775407343064823186624347159950559246688710797531028176043390947699696586518470081982715116079393452196596803590269812229142875807731416447065147705712776606319863989628469381261103001364677841945747981065205602069239510452867851055299959045885237219991147604063984144864725638297540451710872574989485113697521870779698126831732039422321769827019652974627158641172774804515790248711685652213587026497215710103505435794040797931395576117222601154566359042933005388912449165086317444744801741021875433272552929934879202181784358786544611911225206754941351945806345671164747059127963364924270641552266394202098482996398339153397072169194445564853552725328174012978914848501362918250350606025153148125291096959260814851921449592309226473396884914082232743545220419256238431855284331901659463990422739719870219280656004584446747971896665275041242837177373555255177577571683509899839455077922139421359524845515782987617357928085054661537964282883352657112443602198838841621211680516228650999684904963932595389171010921077523430203612859995328865502378954678167935442874013455621790104122590533592371746953290587097302826159889243675808194611746465808338468913373042438159582502072534843477771676297516175481000134572095832984296256384037977274430588522200851223015076187871408469846040148814111424671996142572419599597384649808408699423567820935154924254339117057348494864803168277184357832621528858691130199910516105561711884200476334902444577204787774598531487234158079584497360047123898334663632581536852689821425779941800380315323709355064327631539961404747142207316645962447878575308212461208018922760942178143419939140451829572683850025914741184436973469507842589910538464612934067008358813967532740816326955733731161121732525614097557341877686972327527413911258440374309212249188894089565189664463205729416161125250941970819078506759996057042942331216527808516625708895898578067845491972774137162830105547858025576980459044472396773355706784333109298177242295347301478167964196557573196030840460230140294081504690670918762220982208871038991075799925945245950001318176746521901599695547617715262162400725090840613153680)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [50423664653801963530537104050365535282559269480560445558310428,374782205260624452956702237,11419348277816655977073655408141682718521837088,208709727993247201168622592194142783012,2535530922338083682830466827813,29046718226213709979128291342665374,2486078603940798812155117848228,222458880821304818114905766,2535523668783165995058103535489,91720111693215519209001477756532020625603582347255,20771673512743251745297300070615032,3377247933536326666019334080507,170160494612290982733039075445945354238,243021393662101078970910719]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 7080965519572994992177406204813613854611354305134962432273547768381267562029466745026992924390259927404757846975690366417587230411733559804901705883082228634522906079379597804616041723551304499532731974989007480095321303696255679951701791405684518919812251619964348161326270721622278968046598272444822125524612987769223209930342639078441857665434113016015385500688039236831122496066955608697278803333124277209284405835644955858361586271512040225386321192381105084045609393519051630689227894709103320460898601726351264468458961465400727561936442667683645473898030328092904537678493455899088344517403297981893237888040858400622791016882801235645955416094354170605294251138296937300737970467088597255172947172765192376926252433077350207604210546536166282102293560531427865882356951481464709162043765620032064166221261209306315528810146418742147714491294847201029050962026656990611191008944936380915967372303833527532510992727679335833487483502735386455197654910277184789060650412275722061916673498025267216906396252831140953849848298906606871132269230936359005871298357532770666651605616110327310816033495505334973452868772593326426580222639110949013967342028681172091410371346873210212836409083525948288538842455309332032640413530252273038366582866761911561534475570607422443107932612621364903000984025020331937766914442241930464609155823139378326166518993275735887660159016004935756275254315396118646433490034022234683527626015070365176187722993797406584693215097183015580315783692185511593532757536133789721745886732602596945964887497846470091298389716640309878581126444131101325427365444377172878635775685037240362418761149518343178430550987344891963967254539390154942062738310771291764205957411799067324635860447208277628899284555103328951947932208926683830536506021920038068438799941063912212219754700382071720189980977739597321227406496971120515179409538749923433559537947789785178032572715186026531069657945765296858994360668749330418864132708401175827543402482112327124887822111796742473491728605347661402710124144992457884509919979725288496667144099226393759187659616442778945003558330832604281618827088358956665640928052828377193355406860171563976476449242203856321872410797449299440411990414828782336791958716836032753796336557892648901613019834736041668681325017825643652001814250446041739061526574626113618891113959639709856935597658844418532030838093526136417689570702086105566453530788314523553104130483718208141292393427340362025688160194926482020243113034295133583259357451875907185152453687089359836176825346500999102122299435747941801156982092307058539298572727418758204145977980922553043705193857003501684227151737856345614655507431402200919126059313071289246172160926775779823340004623410048321654852148986864976927581231000022776874547749475149232345713804965425345856108)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [29665697277200490481664,34536232504485276043266,2337458098200873861926482233348,262363025607921848188028934,2535523668782013073550811744264,1366736169058315742149971094079792805169161,2535586537648440792181858519072,149815113943941045239450671350436457871650554103844,170161549357012704612460995600067217480,20771366469766980655122606648739914,9367364112908084818180794351415832473468943456318674389099,32616077573839368636570,2486071357471340583834289391781,62275004414615770231234224137135550183585759618186781094660311,15543211442682074856538242655391489690502865523617212973154978632441664222569046657250,2486071356585842825117882861945,91720111693215521318758357352696230642925682149754,2535588959632709263450243615099,3109852876785516261938761746827,3050406367014830200567182576012,4278475537019274897607071058317,3451286244056567222080076149316973352956531696436354193531488876022206,50423664653801965359437807667127443821037852400656347087882735,1043087262344416773323144076277791058441113954612340231461220845249768101275057908765726591483,1897358344798446057820116020710600242274092164558099664165278580956561196894046719]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5530313521905546071857086342703395050620531175283010508647515835836767357083795409706449964171007213881412758333946263927943525305594932553472497563252619830199349048143436380316257417846255589628769903481954500031960109536665789560900373472810396212054355876969375398389137432245601315194534876200290664029522078301939826889448849458677229172234662283951903597258680892338235458119737384409035250581545238333593629894688569651380635737707691267485088067638595769674731398768354603626605422295077767353003937379218969513380137443872336208388044949728773325394633554213581638304480152399464702053943544473039041580254318087865563320880989893273737735323776410254172582863845102158488014754440882114941734008878984223661393635916458534503451565791323411280217261885092303097938736586886975002500650893818582580582040642118084021155134192727020299988429716426711660863268046325282156148806320404123469881872391240748796966826828655877522362443690197131333719554925357289668339844187268177886111728138012146110595529604606617205130370844959137276233722375377466066748348513179973698757420913683784614057190145792933573165404213499702754670093142215718167069784041744946499017771258330536743803441764666270214461638969161400203942605180028550612511294004845326946710437274844666322201456424746103124411341645224708775104348562007464545354778366398759494456677753487345753888919692497091958603717022384392159356368181065398041614109796330491005097769193165603222053239425459928331951972976883714463233628209058343258377296908278006534059911335384585876050486101389170859518214081066937995506374276371111297608461218461778092187429970949811912784313280796551000541019921363113610961035882792190705719053658495815725959446018929218432972069847647806418539511084828720664410482227628359070960662964713391100142971233667877149939408353704181992720291897167668995990903587704047932137133827535315487513589969510663528415364737810785446135975843795879754587969802093131196915134105638946862248321553983406799914247991510612539304963391602891368751078916198780242189070677099071765383139245666120835152938146827180555099480318756444614599081842018428783087033030339194576525652116632527178062027329619620348422492685642499056797162637200603071989928466050646431259979168114484000489946571992367782721200077328205709137939031398160068781279729896427253516372395505301849419179808542053405310685368165857625555046568170566997229155933215431489655449888653863708608658975462896991565377834788592337946952390060537741857697659180276692182372478443842897379840569554499293403372487318765689625937505234020729987910576311897945307178258304162593518287549093592259991864276008178881261016783071391765082818959450718006780915159511818895752911831041222954038712914232932721072260406986088279474144687253810510062482958551719474925717694932844651273808422988080041616079281373658908615709573152)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [751371154990821546653961695120391764337220679479708203,5068883044085360410473559270442704768347637832850777061630247377324592,85080409565421719069226891874026015284,3675291376528837173,18287651050789317727009681164145428804819962598,30587141486458532467913337511332593,751371154990821533360140085970840987613930469285350350,909331528361102399956594181550771258444759,413070660843945685242159956378599243579709630362285481349617208308,17606993620247615961272864394333175,30846685441210545884152,421299590338882548756228585576331956848969222504945853018802113534,2535528505667324304668365376511]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 702318600284684853077195067005561636432769378810837312841770643589399101897263990292419214038725018810191378679889380445745183642981677027568908807121905532973068972098433960181707903703501697217639339385210163679477851496351345678153507730940423908956228916164970575984097876670611111875456019068881372486700860555065795737958955345190061355204111796977920593394354509758786943075752338455104730754079729511451167573396017041542668879114741281110334396393070074770505603515899351422208786710628677257006021445045485461376728226490927674622641091105648742776274564234887584605067941791865196619639376856355303360668848677616152159652455830684299211902671357417346934511932363802092474183120270108645856037350345982772517235028826749251511067503733717624520697658773034649455362428665061054563136795609370205875983269860845188938547439325686117960450124062189173059523800962445441943596681015178735577164115948985533881118690673305606473616358475266590808331479693026740707807614790178253708923983613337766861049763929309205581342047539570532450128000470309166877390245731227598668413165720888247373166741840270227309081399937604161254919765226629472832819061879881835727551080027458998167372610639510749931614022705899349240403523368863815434949108840470736524471551257589537901045976620778571351564215478872340348305147152874259403535925491984478052402995497541722642970312837730633762545002242891691488981102386538493334031535717035682975328143836977086787823541343784759114013205289043797316220809951960291246009362971265052285766828426166413978237026249019810673034972938383102092397387277038422040821311471582812299452148557902941862688724676716758773340482274856475517514152412507823361111784340679858809602096965609105334422451055024075411968358860738773690897228399798831494958320175204957421581644395480339851122950470459601134856886606161307231655870625026658810569075149768960708505788188979624181869640305988801518830630455785434732460553121329942301965294950555829776034889431004723391992804113011593083844478573302323020953190863317535678384340322783764369833996519838558033442597485965613365690165130424464422681508345062402746580506650085396566119070345898091760155028854433259480358881039836677435968690449530712362915021112793429313872221401575915359331894965943745031037968651295094861493061853763196574389107528756034797473921024660109308613563498404113499657798326050804430675875196049646843086817601253804271434033825176159385075545207534559335866761836871233425073474070287919941601433054742604884433800871983565640236776130717492806501941953067114469179106505463918982281416579040187174277929949297186567890838135521964498050970830704603272876526041115567853436960115277475044319838769124326849153603556083213654419831927973548227841842676443117)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [19797771187444638489579602433461330,34125685224776603932299513058131681188890389157934561732383099988424969357,3119763660248158960297195818274,6277853106541671585381778771043566604362488965257976302889,751371154990821533360140085970840987613930469822221787,50423664653801963530537104050122126549400686652911178546073055,60292652222202772662652018578705527047759127465445,751371154990821546653961695120391764192999936944950781,5709649635920062280552762748528888461737250303]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 922977671176329218772862386458583057462317480712819616344307682793164685876031422094842766852575191536363592427412202460827656796584048865142317620960669579895730456726472113696282658072190158524810176848598861858265073292636816121842087649461065428347691298224654321329635358572572787090825383453633835992379602402645165771619087991056707044759496773326301988175182061041303661504759325741320037779244786744052874720797940028227425629896048230236284247661650756169414153392854211996738648714056690309067333850727131403757843929611242529925663690949588207233673989388666886850885696339693130583941059270327747054362087353904548831085192281106497187773855819081726659060889126429591150890859377168406340405824117445861881272816540754301292037599869053254921554323789593226654623357725719859335828542460347141813220328356158928785789572060072271554913256964163734997672415820233295077656365822918963379710429706212608509711105355729618280373037485255756969010682984380426896506172463754302763452316874433436642708641231164486110008959672253446054038789156265211431602202854296256322382516041675700709410448070372802652556014132570622166877771162107006839126940660691316563083003819850513680683634082428477915698414891379445108969584641467430969666518893700379545684262599625401722891993076037239655251171805453896432570878380804491376958214064503697695872967779342323302333887173650131382193879420909643182394744564099273743755115011397814800919183237109798855948084194852856095827874943135642038821282676580499120688566925622550891856802102551915968024622202438678023174686169135211326841156576485486937346079024432464952921342510857064354460751293748777461328519761016937957191160129790370385134264147552472805067383491650188221118798647177983254782918958414291516631646722393643753523152835414409907375896906606656477521161631442746529685952714621567978228029109102684350098904579090849209715909159502157811076383901236131298370765469372689414101436859117516709728766002585496982314501292248474957697810449269397957680054553733727398754964720138031263097496440917483660732361992216164998586193847660449793351933539083931857103781127164184904759290154827962799066398443607199444742326702028444925631011419197971880540010291067800696184613857989440471558267315716539483168131934372504131519429412625385769058118282269848838270068701943151565095060129648555462489566737183522766332288338393610825263217416946161463245222485643942858732636509858016241992878279414587126174463249473993370495661484774797909733830155774881523324765466444226846543566518569336545396371681388615457912587191744838959756227220578291092041608968411027440472963661041618290270097817251641106993360497440781550454800482600895101221169853814021867800271908374735433739886840664365981959897340220788044269920)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20771168360670493974001020767718917,11196302696925722559692562907499685698955235132,3765457927076237117,50423664653801963530537104050122047322447394112704728802676543,24339961183164980852353369560469313,3383874853633603053503774362653496304277230764217974587640615525175107,3188858610537910084,84415876716961412427884176111985217349,41525139201291085434795854940042922645518228621689675909261601185811320653,5068986718907603271362262562250231794857333833635712829350016938069840,28272936911311800761094002266174718371730489000237915633127050114893795218,696941492394576847197334719088890018090901,20771544757311301427809017472176024,9574297667064659878285155727265689,93547301091884010349360308985478109189415057215389,144231542195280531001880487384172187552,2357267555795653296298357346210,50423664653801963530537104050365475843303644116083595568730030,413070660843945694012017312131390010762214241733409907645422260161,3451286244056174903221613366519612235510927154817767929033642621292502,14006555869632711227569907245027196160460476375,139587234193852504062651179997772913559393695158237,628633164561354510066773469789822773038760539153819988599657844702,93546632004177224145041513880043073560875596599264,3451286244056567263987174990298343397110384394187388222249237749682158,696965418741909699177306970215297899220977,3138931043004267146539885868558419523968323892216165486590,3119763651097492908273139470335]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 16680360367061506485069848111040326394501893756626394036633522091103480205204026036509095637968172722085431629356804936969559859941037495235843467786552379769370913551928423697963304997671064129021234183736973534735488383027335825055196659291390539604643929709746967565254864585282671533370446225012276275515826707582654429196780308893597080885034597844898188416944166150686793293000195524548837398314587747463637915752536436846736695714259142258494293445617056492827568193458034464966104265820397731928975079043417813386954177108759588250003808764113872111564143923033173141663972830580505603881772189972807442574776280534212504639421639920340144098688909110160630931297826531566954362138730329506158909735545947528119078640435245090445307166452014322727640498971709658642898610055317613113677135054523181183725663022408583129368083974827234250234971267130750866261464083464441514130180409277657291608631074019648046113157476325643307974710512432281184722504962818481601828170537798442127993065569319340577518068890376889196564454515511236618076431556948626082165894558731318510861374073650574907407045443995855822422147379807550976796205031163019046674054703252246075839475218691144891342319014958500773600948711524841121553667518535644690552539632565119049589552602443944132545700063680290151988628299387995167657011796823827053678645088917789493208457582310663707663282977904505142519417364721132185946738297161557656752729298190319548423365196048312120935702468683887720855931285831665944563405948152175542338424129435569137251052568029612758652040046063381730857447422249490603149371402440292993475471834191795357022373249048083474285599531035183795096195705197631094838881761481867417486281094826997179735207474196956423849183876182128415081176698462411099692202328108172410705364004279125389886156034837508674773245457793257922971622375707904338067263777194745072510611001049567618644164474956995614222142699618410847028037841383713648918861095745601089935251555176794869421786771071966886197983922235398359061929671938092247927545894537546417069168967652007129097914508341730631695377281773585490580965806156703658579616559372319001827903798516519468577553371547180076204447696221570316528343321749935684540439385146102631349188624772888290907178688196030380929723997987110469347196052127214608188083867184557772914612563654394369726209727206304014135898379835370063992007990234987669594212948416650312059919548249884147890169139929904252157929661784078045930208477240287715378297655083370743901758210283615154677908954491935842344930655433460124490070021911065699596267088304754487106350211313849168968038868731227561195477539842636607427490780905753297326309464754807756856561909640437200281366473443974347794029759026796199637305885550938458191790308699798504962184507021682131731488830044813969397255606950169951471863349908)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [413070661358942028380034605633764488098025300579548328474594496551,1747775317402302949560148850773945526767666,25962752021863400093087530717990963,30507051718885703715301507660009526,227087997345517373147569517191461798060929112449960944686540606663105008554089,44215152809978762990677700075650505004337710256242,4327484510738521632729298081423031982441014856836980518381111257518230,2486078594495921704838399414424,50423664653801963530537104050203305721134229254996764567294106,5082371246348234483843489464518593961299839695195228974793324431790247,28272936911307783023640550355241467547899569959132742205138423553337544881,20364985302324879116143827939709110,2486013316338116806664812187839,50423664653801963530537104050446694620660094589173561711087862,6155232508992675244883216748748914405032965775911312904459,6155232501684810001289592195755442983888236683097298391312,20365847023458475323665484946034962,253892933046530587659297551529978941748,2416724952245134482810535301455,6155232501684810001286267584243407934571439667864610492824,131787672507960654454935961,2485960120798148683571973018012,4305881101839356317,63279340725199426909466043653517560518090891851624355854897571,2060145019929569766572106338724,91720111796666679316377893713180622636597147750822,284465176949553421768490617025504137647,25962752021863695313032711385403824,2486078595233881566167607955908,413070660843945685242159961827101796247960879114130889409232294354,2831225171172086716974350169990757843182763306147313640796962199265871682111984088,84370402556098674275954296115495319676194806829577252785279452,1676988607523698393455331857067281700606433,42186857546441175327812261491731593126146072183109577755000457966332334566,139581613736316991288566940601683959505286310285801,42186857546437559471911608499291891464472850823192994477444477826137739762,227087997345517376964513307821669395324800458654873905895536972873181927559676,340173387752429710237707899399778234220473300805336561514163910883558853104127]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 53528858583140310577169117345926174702262247503823774549697849387948775765302988460402782697094307832800522758808282290588545167082483494970839175396674327594391740489907085306612904493354489371513100083763243943456932501533138631011765318107704724768981523821957353408165089689741832811560175030705008315973741440471582810543774822808025232695960620953809889306665133444728076680114492465279962419281677613367977766485293520534363457289505663579163891841696892025720517814731905227149040617920956299036565060900283577290564172581930865326921747245021368570683859474415234964143113204746929087493181252125696897799575851086355914323032517647369688326089633607321870592740433273774281484939388604222774474674886868739102046745259477815884797762488546835164951141907831239421058167290376684295926419561767904834837917747992149321496153133581327174360327308052241575167836516919021684161067594733899643951314179367371399475567477969671369028726242502175784925822312192160840330110677055687228369971816486104853368604073265172541558836492710172580669435274063798980898741493738507142416789065135907979265265387431949266583238286251844481862111747337512259151017171809655406601262499714787855123986167493914671752451734594253252813331345840526410462724318356364951089179462476724989774349906927823575659475272078433873551349720416931192044401948608377502929820341229987514558639428100053487894867914429746717898146899598835432110530764627839110267381682251872533274572445156748448768898991424582684457154517184647314347120889612932773486655166743825628860646092012876264193399925863874946218830349830053434965655906170094109061392642676120409540591565421351901650612935018345685881014333325947751953373432290488755265847615003069929708707308267509766255654612497039831038166773335278175926055937289240954422266891858247366971312630561330707808609648510533616132046570930485483838482097842935347384343804780530741227285584304175582124893575636930794354293047585142493161886329806136534917072261510186336576580456588713258865869537891591393605038184049753127783624379908865238514268597060644590121985347569185483360723045368790576409478440812441691349006474744930803363875298559276379714646333569698235724243905639010622922584826024206980980261912263803224035773381476218722877162320808304529419306483744386739826347520112190359177123238605672783488401415266523048962066907137724287261830951263630604842624930530964500603219485242943184583014921587879830632829573730217261589236023264106093844153753609758862348892407967412520902452284604539896225539184072204363706950030148108659519689207025994153185431306770930839608334258321234427552695360083155256099202400212633508575677344602084414498833783047508180227783860030117595239682638973141090415630312664612595448082318972952892100490080850890904243173191115813181416428392826416477253684940303849094963931009012102714276120218243202659422332986878495064328617)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3383874853633603110380669054711899091672428758442538888428751302840984,1822460527073231583512345072281,170161549416392723167415882444688478881,6155232501684810104744736335691233909771421959451206112061,303467536960791357680997184,50423664653801964645781280913101484049849393381016271659619296,16414785903916173145128401536231366474374861795,14006065903569206590508691727107916129110774760,413070660843945685242159956380594708463300804565602407742771811326,199494308213377078044021759]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 64759490258972659978247229090163595635714398690239720333142213877660482076134971395180024539365909306840802862434193343997202982632060054180665241346750292290427508639309976917859541120118059754839744973013926663454498216488081644720619598305682975376720861923827002398516038561767764805159826688922423999755943517205171662123267690362248329333256968575214118853411600572349998315966698365603907841561655250178211883692415353550696998261556530809244996635355805235792869227979260871121343092031985538368322027244295307157525541905450374170601508940008561439920807301590975103375578533657398936868075193830540637618494713993390381305039490555558242618101673662019364214287697804496386584569033273052096667876319100375554610930427598740935547859976927931031988647738840038282106347374720961524672874105646297875797078820541421971986149606329178455308925555404448180155259561400953208748517595626061824621790332652171590843968886312792512957216456041482059943813720681687984120891326916628206603787417749286779356911547786356472118764381062965787499075224692219107597963279259453797884845401398263449405655256393307597167347132188116443710093633538848491075619919825856298646331408445296200537700534325223361512897809547773378157470018991671422491789994351276596106833909057214419049104332363679340180701955961857216838963271794903010657531525988161273375518688753137260454823031857978088211610083019113389460593093797392815598853619663260143585523083952447459913754023176656844451358660855639212907291263131435841304577361229371492398604821424417422747527409470389155292088791728136871109790386107019479904673749545616363757275343731744418707500109491987484848516965478937864357737137546614189194343835370586525843386236412097288116711856635280330782850129168432141761187553543513660035684160309084583475313148309405007976863620168175112903550526067956639892452639002336449669946428748942910943884957755488775891696878059194633579498235176615943615005641092012840518651712497068791666929212731662265598515884784892440539990489595759829767128627149020179325508995494376080609746691599990179997389676689277951099381493668164909083495292430974075555684404406545891588174192023955648488328869015276944026073600735157175825020398586681030546952328461614143334419960502506964354624861275224491917417287251803156485503628681132394150189829745550334091780443489899106973721132854963958370548216154353553865468446402108993258654323358562441958274161049852881511993672417929735112845437451108919339258642574260754086854646559402664673020482081955339180480509459539456194475268010308975535069375862128525886151754882544671190610129561295906483838361501325543450510468803832128993286656918339900499572458780374962562565654008215680617529870666232227577924398727244569337770435676540)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [41524289897145665348260995041865872779742524237974595059037866162689922060,2486078603940924939338065138703,751361288337970401864191416772006182164723877077308441,12756848472799268104856097680498198143243408418,3525939771655803766276352988196,50423664653801964378068880061982588256552942472521510617601086,2971186667866800910915966489663,3038616033486354434186538199712820328258281227921156200133609059416310775408448607,5163251086349686460100365314180838969035390028901225225177419354133626,115098963622114290957009255160314224250896265270455,413070660843945685242159956378600622932116692758715456143160759588,309519841021538180491892005,6155232501684810001286267584273140250570547033068212245877,2486078603940870887344564229494,50423664698702218839787629838628597048329308175632459510502793,696982703330798934585419080196375429764492,696982703006072368314323423970137694262669,91720111693215520750652795071769265965125621700014,2379059769288769436154989885538669726839711849373814534723571823344881583124338126,50423664653801963530537104715222714092156795139109313615681005,91720111693215520750652795071769266055287185790446,116931326962450228073839133145853710897406769288691,2486006067507006824011059385844,104451903322981202520160782381735989143853630431994066995852045431230759330074701988746218419111548415]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 58326334251359743995436031046732125033061799682919257763436017543625953041571449469779564786387008345176812316396758253125954097527145963405384462841808703427422242778553072016864571777854661762378665546226668330035093165561284085550952926356213553758961495185612545519234712538315387731841906565438863339550485520817060082545219164155636935167336175122873889593389787002968167681023941495876972859208237008498458026592505009538809311387658272223575601774685864898711721707842240156759629968001880436940554440678263988105678435993173208470679908846465173229065204950931484412597635757481541713352644043324024052162079425439708458168249603835533181595363030078706388507201951705076796813197061232500190273165141832610605198405852335091689463174379215837905110075739111780060619620019103570017836913676005735669149612831970137059085605025019523570747499516453724574988752255919016321651159682852824938423993721628003372861874988409583076839826882311210323864992066615419002373452235494927242845188821659847903332296841928685384937007673586489437791829680840861481862835845462576477549574345567020372895666222905381282410483911875006530610808341630739828685041279574731840095680515931293874919892315356527260576029990834364537458923341033026359422171738596440422782587406057968297758941586672100808851638053545927848560018312804389568308260409916078032993027408143668096433850625642114598017247726338593019945933948650669838308779478223079324066047955083817147154934943396015558122377899593703406090219825753743832793352341297186403754823357613666953107734243454124919015984440810661716027057925633823818594565968329581306101620679863015132455437340248209977873123367386997077076689086053136689751275204823888999464390392019312752845470247745506422081511639163575901615222892951953180578541034104646583096684631083289326234847742901953325686412658260050900712646095544483990042646768251657089639407312501147465364736774731635539098807393898179641380108380853171777534245826487573776477573663657851605928597820516612700395025200837024141223467961770723600061563653099025332375666836260115378482382682086959446622039442768371197317329594790162648118085296734879126537016796183026652864713193660778634703127522566385564260387698432623020165926293279723485380552870858847089455832137948925181483808612383698200171104979736451269778950037215541010762156369507215086306260614110272806552568331654522613497593172167311345500542827008886339292618323716693884537353572437424465660710489312365697591503785723421415284733274204018748516671830686407365209128680796919996150457207593180551721134437127694209382842662130977527554367088485086569815502813065174212665699916250417156093524850983438946040577397348040789550927129495122007480901105311339366022586280878647136449009746406085984059085395913766)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [93912676501207438217334632923294593347117924144811,4327492739668016614490142270348144646269931428507323530246412190045990,13793682690168294627246068441503530,91720111693215520750652795071769266048690116024279,2838635858367931999513104938604340597019940821930084114913960426259558338598459363,1531978384191671972147612514016232931122237700787595624040147476200959963718349376681518487543,262355646477944606484846584,309520136673916886854195193,17619695805711796457163214510032649675967387647]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1971005824557119730860411216568919778744426191684954816815866214267841705487157725118988493369529612542151648915773591059467371538570451435148524709630091007381665074172738369008727333543155590800911143409834074992759574497318289470439812527376707464384041013901045011515304158826227103293404126956172950851931737992589129440105656302817188732384836624471936629896242217104889540618178237420738391983691611664128210045816943586782722893906206173639745509679244201227116266913317330162332795319163292745959464522229850517020394644431078008662050049527558366362983436277739028928723671458187538664677894463693166650685028393775193217882227963544582306581370412537188429293166253388996735276538016561169307527636551877128916376989365897302041746867525540608611539888763471714692569328662337359524675644195596289798693464523861931982815958065550170074833400698046223220793442549561496155650260849041750029257581013478830289426155611159230323858351889410424429441988804436523239275235611323252110047606232595661304072570966103360827585574115656553800148416000341821783386615711281991463933402834935581223772260312002766387790944621543695573136391765932388399005406401085816606479007205066040030979274533373247288063810594452447476921947745347983632273666297118269511162314881584333611771084905975732441622207223004248493278614372639059826127288962979022332385647973894479464067012474875041865382363036520660626700234899374903251512594065219254970327300606470748174214701162629111020655120721124383410684055443933318291188340629947179146266825626689423561347234667822653601651141690959341432510534990963687930355701036010666548395605515436491642794869691204358874930232772515720381936822420987664011279552141146086982718224080879591268321796432535931889814438464926280808345493333619122241389345219607464338180993459556477035746636013270761516454813355639593172709544622468810819913882748647657875884952074218228547353355001547918217039599620266242186989730677764348218899533453563233747931100717426399357528695755019323672909795323254890689151082026003057803037291149897410614406541669591841954576070131071703781349000269626413848030675679886560668121895599600341902704641692192851153389509963405006543685868431626464437134637414537494099367675520147192487458061447693000738994450255899533689345623784255030561783340402681649850914799165717691352520310309938593491096021325905940348549068204673096851207832597346799101158070271676301358337403662580901539814497443809549872967651503393953133124301590163131859693922136001932254071259195389020004692177539284294174221392652978557042222527663036708403427784771146488268114520239103807377482750195071458795873506327621846881426770655809914724416463248372338499014616750674937529498638797286694263895104616)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [5662001870762478302565315328230501042086375915067744440148688301381657,5709682303023148663088691133232748903168727067,3451286244056591742008728888289085705902312038915712136002884013611204,24352332545592215099591,2486013321947350344867052673225,309517774986151357418854603,1897364678061776715886015949108547072144134379805609446694798006555150356817139989,231611899177433357323944808101541286708903169465378234209528086597822881683770,11419282936956310804562614545572070960961378620,91720111693215520750652795071769266101466674157982,8544970857104837329818276680832890381097183938696642997836644136777157600389809567368627518101939,6155232501684810001286267584243413979643331590402048416180,127329988138453368463966407855696872903063691219836247250429255417278738704263291782912444,3383874853633603053503774362653496304277072307892946058965428437801406,20771247559810670703081429056575937,231611899177462978013429681287664437517594528784864434410986084758175973497287,2347403937116210759795708221896,8544970857104958739213347078291307480379861138224342244203704193217107427648394882366043222661592,691522233020094975777054662766507060025818,91720111693215520750652795071769265965123473725948,18778594153451757506019443285721999501986322943]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 127134132607057721894197155630056433971617045317695081055673169017207179887851698258912427203779422595701072520510041672612921356460921504455194028671765574998703829877529999327502854708736015227931704364010966409968463452969817831557320683090468130950002730908125461041730996707656184466519217526773796574064695768930781118339575987462670441995120190063196200867353347621252380072652943506772240997718071755540223937872587881624035190307167830337714649224141497944867051144864335450355811048347596458550937105102777430390640591094649543470093823974004542609899281692154010460299691398497955611264308424884583300801712071891706437992724031506807300811605297047441035356221003266681989219651913093524416570441636332819429326409181641309757290097036683246947988937083312982508096698882571648538390472085977525577093943591587473256841110782783434686072634384219916423877979275135716488480386297326646760850636461025539016447130074459736722314668838977049931307643715711180200865452590052455338573933430346971517666731451045387529617581197746160101577244819230681522027734135475518023371437507393939704552427203245484219333237001176819274912597461763839273348924255139377603539441963741196833046601593041637435155601204556065725413006378486619183423611820045538214541123243663394903975628907393115509979889557386002778037023449444764293840100390282906494570945758100895442235110076787174648966616740010121072860597278093952536885659921908726149483575547860306263382439489834614855350742715262195783461060269724278430411482201396642149666127673751268526493740580945780177974275817380657338869151330660305666497151611591109493790915791432712845336215141477109752772216975758720219560313687422981624521390452986682172204640953187263722488984276526123813914415584907371885414810751999807348637505605572893177023137885443352376852588910012082139427659794927877407601536898347457363332989947326261625913711476151352158961494415641960110725756688928019075255467567718654965582691022333857996734040255638753304576195370079419291915593578198459922396678865275170868563971485358008265547812116834253566061996912199318976617169935976983640683626491474093875523221296873528335605869927891832160163364975352561275257004180779997789629564587653320794122461460038593175065800434237599611794543003125244030296869936225397493612456568859563229289954392107173146156942087634645658532690774369604406990760375212151075354001497056160949039137322130408016223939252087054122181993169861200278055581409371516511561213199665543065147870700152426053117984099840227277868023065765841158551829600757081786633689238939679653387070301967160305209821100397566257854926655584184129089955267523707556643989600745226728178326676151184266348302549694040160122920190929672760191611729975966708443084745894009114473283157606557073358236863737041699078497)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [11196302696925722747882421273409334224258259519,2535586537500866821995699329600,124239058521404564703290234869743010130531000965698,2535596213186131580211036052040,528257386564760941495275666495659269963299348408230272074264631914,41524357308536088312429571344410620019459308358550341391782896697347627665,3451286244056125839403717064854656875915747336820540929538346842020517,3909573130186840824,170161549416373376665385631989655165876,91720111693215519209001475338236470456328081333238,84415876716961412427884176114132704247,413070661309896190242607851734557136297351356222350627666293873660,1260210122582611068901474186119746511763558507054980095]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 660316546417327166276891726524140759553424414225120852078606968937028255364632829077187300099264606812018773632004412629329524498453046594930948549868225515128434966456624579000569196651808696178084789755364615767956918689167516498288230918257039722025960265980661610628362570669874481081422722930640007663534891164979368201262593904759506101389072319208242118940330560421038354636081314964831953298985405577509793462135987622586472846605243707586299156191044713016740256250067720183340398359118491017858427987171884503913624460547727434282304615041774721098754429482522235041528122288161343422387152784754216163138672010758397382361162728585212681873433993262194366183199988651175023305750018200625248140542874124389052805421661148789276997294768559024391238870937836312134870143431074678700078473029249439889662346683107379153983410163639440267330149466265090985727744214345446736339323114991862129392117740080558620452874084867773638309616897210854820099221399639393943620513053177455040088252671009198941094763390151636971452807066875687800221268772210466126837767984815092189098940882561650833847567410683621552837394741230786364306243019433221776496585320279765902361431494598671124460983481507466254404863640957655937023101694210340692835553763148584510958302308854581086872847613837223314373659363802600238367968127651893941316819618984497145531953479912532030909211511064483604403463431006700331813573551603277335069689738591295717077282686540913543242099696035993306971024198478240447136104731458690663973708271468752367564224808058908856104356612815334818097732030246081945810803038296570305877534735869385664934190960408494173920741703113704881885992017099767211585318848029127425570625004974950688097549963143312834979427332150133613202634305876249707284801862714833324562989406184109139257362272889640445855653608026599583785055179790102905730696481050877916092732233987669885367403388144922100541672859548958498321242351890740692348960435703453787265909393055305601674350075080949550160541938551427842809502625194709368742196478288274530474182097092235732988671279054967036250166289519515511829681954145295839237911372411554612741121967130711312798066356653933711113473307386504365611035412346361621507188039597504295086419536078714938627456349091310148026399872406154653093864142944604819439894692426204540840275021360945092921178960630635436327271272076372396280807337478456919544962951648547035999252331680366615446117317443724297329218001878949575049657196481763922480828976763659361157759022031317322527527284959866834873557167342328966292086848522261979336141496020674341274364138110654052576645020938969289565704596750973339201800176969023456732222290776883287363655115157183152679415571164060731346750506393077210421368362017486546857040)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11196302696925722559692562907499569147501010057,19392301272049318647697512009784461,25475964284228668315065507451952322,229718043531108428878306598,103972638541730896039992630,2486013321061636316594328526135,2485960117108799849035362950458,2486037495445417489327027019108,11196302696925722559692562907499652712263769445,11196302696925722559692562907499705488821902762,20364985302328716777598255707413934,11196302696925722559692562907499569145621470702,573443287133420116718855322019358407710554053011186122784042734642308608673941635569914742317315154501119]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 24230200984443492146618512343253149638090391902172905705191714498306178173893895028405360817569294510167087288365198438589073332147558051446235716035555573893832112647252791494216366671433216475186333642393258840364280918795539559186945733987353444694674741036849408964941204157753620167902284064592898187041663013356071552981289937779799390911655824639547396915822870406497959525733232651358427377370384709363816510778379894130917325537312907091640458209288292844816490417777023245749698705165522010008268591911597204516010233068751065984849284641837130885341758216749405491284150209572961007653343445197954283785847852301239222879498142102736218738310337803280719110553603884103525211878101817102270352405690301351467482451729130142922763593664682988562579603521741214155039041005501897931267754426371734146991982479386731157795567141635819394561019652329338990680820468586713498505984309919934472784776062323932833468745129575345165775697268474861627435367444102062353110644259731327423853128197034092299719666003969965164574614642722802539150165161550674517700827442517504603567578303908563843000316292856774592761334078378582407916208166722782970011607831459203564624921578957771514951501272169639970632378385175258123396925338572034087786721521617581060337293604077481566286023559203481163490498849555924158677095934615217694292261631925393365622223161481479777027867537853442618306231563968736434341675031354056807854024001284908376268325232128852974834508561007598267426097493592371132072616800989921760379682948066328062922373513992404234155438572764467613888648842020448468340534368736913409271596569818677044609383422747320640713857072026192984172524684527499144915050923186062039789019257472017883678525245281170155274328082997240182957567082928834120275240136719286028079808633308469266460961298794219975742767627541478130240828455898125367093440734926881752128268539035420522898820195576961037595042407820349453239741786223016885297274110236067693805679449403861262519663317546456370340977771867767482523494769930007235948542277238260809149310410713127929800740687950929299880232018939640812517840016529493865304184555605948131228134236829529219337663077292023898767838412282140896610125634036761032582573051880380334466980825299116025687603455500679146757861112076839557551325880362509670152596734035455490647895278047499263922488054225315513866062320293030138849439498827781081824089332595494877360081104810379095957875875018808471663021674672330187536847459429531973802032087526317118302813536859943037965847536180666161517451558406762558101999547452428133086489899917738714133067925833762403835605706922473503084357856338017661298828565858086699704475709564211609039177898868222024511631323702883725334927344565485449893450800192923125748103905910451165158268618436)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1366736169058315742149971058044380999245396,25962752060549764298607204380892761,64484544258393669616122515222773392849851935554286431593520738,25962752060549764298613802255965795,2972641867286863698,10304424834978504948729881152905045,11196302696925722559692562907499705499022909417,227087997345517373147569520185348035937768225882493648768193659650702354341887]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 48824324735815151516171620961317426012878169107138536757318907323060188058296303878898097251039261780968149150967755352182002400431966338560991479239440222706163043898947790871484278881986206484228293556865822661822564055110082760735680182219855975390576356805636561600822948647407850034814803786975940896127729901453361283623975028409269951525149990791300434768824058973473667855416019732648722615674659063946428367174732684260697509735742912507468780430786833775397514601565458318815275062238372833657412036826767291670206146686939703998578422522381283902092604142599662542768387716900885018092938647293988883560938373431526690587988822347666901664817513543867398898636870186182049949659250390870548719974915861029821726535530266204864323314541272124053339921864489088440398865224927291667515710026032211572185705814018667451300673919031020139185048064466390587102531791667375856906393783533444685183806483976785121084054659448124401393001052657365753565287877910236376544738026380411071631809810099624580442589022373861555052528893324404453466330040436376384698598047664762047856707022801875643768224757470543532153202382339094925923589575657364755514506274059935282945970938094610409909022797249900479184798761321339748842303067150527326862580298638116880133909909615404199876915232325081061472786143115544922752243754872848673026674338410088041478731897911496584448897338825676690367479284050216293942262219686285568772545676661986632198342108213495453473593885707759613203124618265221403503460427829449415540969533014320275974816096991706416809810742916601891841345636166650803757551465822240357953465201666822910232257113291808957256689044104402690788224166005006025553843334581298719141951056366782168472433784327770018753554325183265981253872611087809149702147891022258715151994926434097004646346465452496485956433105117780884827824336406557047011201170603653893067956172826702541580950342826498910469106575258729898446557230161314065225435310209204839283058404975243201122216444726528082157911392802439046234150186839386311255148106516614697989019957177420447386774538164741381134838289144683292607451542130095328079007828797659691658705082408597680426562211146764767569470078701361526478767521959375765124427839982801941674884105272202591856602878814241094470773293136762656682067101830676635949651084223904679840983782190196495898758878367514330731431685329374297094414453120344728839574913710592549341655564689031038839238372852011225961622712700092765246474729443837745072467111728845860971905543984574278068262778898169444440972812635766949892442917662795324677725160812997641210202628327992467465231098598663798872683183466141672437970238776595996543407309457855784242196329814076422568609335046954928024083454250322305319623810656287671773962948952759353108626757551466283670043127703724900524)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [254564767592143044953957139038564442114,1366736169058315742149971058044380999475203,6277853106541671585385768321062139417272809222696754176065,3383874853633603113373825032489903654726308401811758873688344462581831,6155232501684810104744736335691233918036049713028077084760,2485960120798761175321392570618,51428172648789373627469309762735834576290188384192137906544898,751371154990821533360140085970841873652132155152425226,31074285733891204236638040637399311,303475507503649804814606608,15968700279707142912728423009716597944811741464,1146424908415172569414543294023179694298453340359057691,6302373035195525807102883115728042204914249748713572163934,93546721228936756879639400771981725055321122627997,1897364678061534063201371969022858919946774902466299098875367760718300284116230572,6155232501684810001286267584273136631763036488904461803995,139584602134175581084944268396354205688554280935923,2416724952245134482810535305716,27720702800966476704758369550054115426271920274934298470668237139577102847]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8770735975232551602289272023516111067314008471131026128521122789628762744681740353083342247945787984013962351075778917757382181607925766214087057922224977665322630993770287380048143645331452844256854005629399384524801299518291029290675608742082257770294275804189388352640161459268725868260303605239481943982882528455189216841788575836070062238019033345665825285638161453372206645475252172894108475899534090708628796541060714741547235445206805382564342456006389140027834269881394377388887696415544836372222978339647728130442373494883581976394643650074756716899017497385628337506775227769380750239165744989960189141912927336231772684776533244711212523982105469563610105526058888702062296791540118283366812486291751613842268524655152799266210963984967007180059797715510988309030325175693874379084711022672276538489799378947163647744387887054844139371658330853997538891706646853015491900909443269877005981948912851457716452303010557262224039361740143304317134824342801440617778275524340523894649335032750985771256198908533754998580629572637236503933214814782813021945927613669497947339001708913334436359938852824046722346150292779199262216816663959365260201196992650729767520801810027633802327284698163398916612836893870691067377540646344430991989835669004962155910667534239404758119690457819118971109405260886999605292461488687164299882363778530442773364850819555994644590371542819975090631419483115497064803411312794820323854922081276368120394863689055844456951143591405460354214822597910220435995451164566282668285756811553429536403375918367297425751473777138326334557153024502733186060724989569881907012503270094491629003779908536807934911636215054430422338217027214341551972698433057068299390478842060891928365743885275390938298771124808538208198754509376752933072080058670245851453218537293500569738223555039275727150383059365554663865972986932386353133086327070945075136774554199925805811891732723492244882410222149354782662634037552695863716362400356220016021325144429468219969932733002086922584134522334493934755660685087201372065712435183720007934702734338426469251356507459951263090222353037972754774718241787699940802806072746735851233421112162696173160920221810436922086340872267269574104072260662066855271814142163092710185588494600444600164042732848133976530304975131828991956626209594735260653555894777593440130062749890732261805423516746838468414337669692704847523365677952144880824320269914184520576155983439336039035063186349037018554553403531890372588586653664626711855490129962632771764621858265658375993447972743914684574039146730619114313124045970178746846807155430059947126218342846497796291148209190238141200261369575139622988913926965762579132566009497755081780268556087867117503834921173078254057435049928921627317627668640076013293662885271189814144292023199460663364716)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [31073919300012798323253779356967434,91720111693215519209001475338237569481989703983673,751371154990821533360140085970842021226084744827953740,50423664653801963530537104050365555077514624491342457897640534,11196302696925722559692562907499652712264131283,2079972656580431993912608821055411503981443,91720111693215519209001475338237533404799945335720,139584602341079223306055699405809498556143316460460,91720111693215519209001475338237533437795495699411,1709659700647402259153704159668426920420314,31650637064807403802924137687714801636490338280278856150869772408156631676962704418578685621315509713652259380675179843576831]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1549773407690157896589215975360951653802509201496071433872839551105559533555941034603895828180840958194995474067789699545879170916265011846581815828991609461354137840138946754213695926175334697812813243574339480966423931287325839169357162001012425286918255833016944877141053096249624969439227183172720724880643078514787923138325342711278185495828131740382046279997726589241532292467950119145283992030096644336819262479963054654857166308251714304916274187703455296992881174708489991734854152806158687759438297608876284112918907909207629574254696668592866105919484774827929882417579215521526718508252052043963945736606924912710419693034761887096981293113169757268463245719581853705456152296798376112861350481284361691194577644480924944229197390115227252132308635011130388235997164416766438856496916357005441043287944647350105255423127568830344499766820357577648404874860374709775311695379820747988477165451851739484520470373036770304904968088620817248471228930839778340167525518037097891222988281588478207273466791331487469853806739643680742108861258837814717093963106987734873455797406731338018284633328980975225557225451419107491587132347784735257581248445472854843775967059560621311198885510560168257503758434292330542223429169086097892167347795337749161655850443121669759846362669776966820463084332111808284062415349469510583891920092743316364007487902924191845421975652160139656265537317837552529249455994915295687346873137945587682127042003343304719887877217522357899842705129155709959391321016542186473600476088130773338589429143624457036400853226512577257913037187521433393008008254876683267141884324143537250632649470943348329250999270373259906920158768692381993857986555522260228428856384154498320148177624126355021710738124240727500685404982622046015826564231732979190762504768934527268718447440123103296236783736234260337420379305155642296176846766443345677584083349894719536652193390539537616037424980218736898409165341257821533183948745937722547276871867950349531445660790127077922430389955224235992981086615361601398898432821226835384832991317859271331411846992977432505099707007949836747788873024510501580431849078541008922455186516399939294139745034401510518829416236371236743394177991619863792290251879811576346709108465072370158229026027734932709431100307658056375853813857520342778904585443540535473991793591721193091300069868743956576690513180092006673897946597369120973298427072148695434555583131794430461053745342265382342871974687601501465207608131894642119372520131512682613943719861222289585998595543405891149175857163588715072375225511448569105972364858202250450214104897974156805871797814528993394497831841200385233366908388456600707204510262488893784877309702863859909398395926139383922126762687065581361433576)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3387146614605051960187308074011,57454190135155918414050031648475184956838252426073270188500003,75109252228188723651690083224048460844,166833042770542746706322928008757699788,1366736169058315742149971058044391200253197,199494307204553168790119694,2486078608663237370201323037968,6277853106541671585384437227035136436108296579376388990226,751371154990821533360140085970841873057646008148649299,3383874853633603122353290467726657791682932351215073405228344606123361,6155232501684810110189254206426249333598193834282158351716,27720702800966476778378025561662081834388883683329647449276394337796580716,50423664710674840252818732727859807045957312246767170117133686,124842946864173678688254489204765900298960217452888196561953811539498844240416279807747465,413063829150215558079986601740526243406091960816003355314860156299,20771495222786540019899435695793549,27720702800966476778378025561662081834388883663458525930671074761193219583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1466968767916655729475370240306335035836582856615820368496047265843585354530527928385182054290180672594112329600009989645615153069312479561855427697654248206711073066096363851263238412379825654503463916870994058450190538742840720180950149408175475326379768918963190430438544255504172949509194006163579515166509526994157160180745073588245131002789374559210944453206229711459449594187528924528116068463930399523548734250963662955958691940807571308136400478828931905197934939915189113810368859135285059707580927478657736849472068278511493698383818182912895265648323721154395163029978452700672378240639834835922768975003287039348478756773646117452145521079824408142680666526889815946118910567480808301255309068469733195488478653706653917612547892121384660759252987624942537143060605857862819539155345334262488985165798503139043892846254857439298952197147778809364852113976165522135296936775941359685047105779524999378291928585802537575314708724684382164857300584172283455419026158439357089325128775938406256925418111793444653739233059353652810982927918926932065728787370595466696008560406942699141966719525380677401823254752691342117795381372275575943196336119818662503353638199474385086793744735062663969574253236815885025748737124448244832483667794371136229133608039085109353770526401373403051139699206684578089277897898632681338103049434299108987563759166617121976767171300621877680319390586438732886638708999257007369153299995521490020971509512917706574968766645741084458945369907842982994092101675876948781315500293020688124191807939087665712472826267703237497990039926114795033597066075091945005974459774366008173701627156723062124455969043740409779224851496640593782840616269818469432620065554938165165958512069230801477158794486082313163044025130897092634145462376352732551179040329949512812230128816256565986214443448326876580347271893917417529326937729481940744989207893102998906765130582391007035652377737943747044472013116185625212877930402484390067777556374925818411183114046140146622096998340119372911932132690851422028081529385618721291867582910856874353234865975681106156905572674822481899967455160750133735007080827817901523749064021811629274662846560500299933038293648728653952042666725584407582583050096566220738308616041062135060568604646320871485259296207199820600971469713020786039088631976187154625139620010881708695131654207266787645369077651257226343127000480062213398797807627577517490181651314860244919782595771097060387274582153954704048358381023688806304132470032327246022011691010946919893822398130681501508574793883843919021176804799300227993103526656512662615269162950965362222953551666808830496499283114597991601645489182520650166659353153490548553800368317852952022457646499262274854754078804447489935130567957294886341122359455839789605180790340506877780285496422461)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [51428172648789373627469322391943584505636279357279875281970898,1393963412819128787761618205780136670160628,84412874365696993871337987966879328028,1239246707223031920645917187036550863073040644107560817,91720111693215519209001475338237425316209865156470,11196302696925722559692562907499698891752466384,50423664653801963530537104050365565000374505171183154945255399,3383874853633603053503774362658942816152307864309871234300496552814574,628633164561354510066728764841623115825496571361748477713528645624,15543211442680087045714370565835111194090680037473715147693188802551928588763025729535]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 2638149626689609812638223024253503919078492215381808756071517452524723893454599085780416762640509988416809764010795120199862691104341082242883553084433554425420114637160823592837490892554816732565977298363361755223381348197855206255096109079582147747043161534206750242658466788696085524507841869097800260688837539372766953675998158766240012884410577662361155721063216957936809712228148797034970504410100532599058939831469525699630214665092234869444571176911309743662463540388983594031225114050380665625199594715948521222261631521726493368533730632515174404885791249692465798346848430097105500000980003269320714000168966890397411256954627347498196066997318827730839248889192874803605232714752094614848673212054223306731952626344651829444677116352660228950538798238521886919123454038073270573048214057002273441168105069227853410447326803183872499237845958351228879926388087555749179217915968425962811975575945146983108157347255799994632389208435453346982509024045779920301595445656241202649727168450724264109585018310812183371030836261982113803584671862195363463638730079953329539819190200915353245634644818135116536519813716445023665866243435854858486339234836208410485414601887562814000168803358711836933249936491966578713690266163112726873518326118122004510416989381633674017361583821748331151430656280515844390270524200521403351555250140153509546377210204093370541298001933774310514086428794075027390637810574497544155543176932024185340579364418464175766656502949901439011767601862506898320709662217995903177394147813636795307963863886289988719073051648978145875624347309276295693384837967085179632872007503310770914566462753300791158575301137253027567861506911183024965839717810335890767105590309818125304887464683990796855189935753266926872672382272182943941548681667804193963305605239360685312472489533185715157055877208651376141991432465505383511541240693101179069685360625269715118651650499407134519999195952814950311885536952666575572974583600042036169459680643774405559771146122930286192295003384232337361015343690270651775588390849191941235346625636014754665313116407738485626567114604178236100364743047635494561828402974623827276632286095714772096001300929913016885606492182807233259150421470766531480364448788842743616545424688512594048027663456135256788503574375410793402698242712335007659195169146989749501306451916218672225322969093100078132571460920387704142945015024441288264760908171778462454732831232507994191762434252894007182479584335109248131921017424603674367235582997664262985194379765589883923449481318271315326288083426334849437354439587441132607409975962962397853548076734778647851684458051461678898433111268656435010589568912410470297088119465992878319188973180703453123716634155760724253494017834038993000672026364599760855167411511776435922853653484877)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3109852876785516261933929293842,85080896363065286210822361660052203601,1257216964106806548954146539709330510457168763915528348,11196302696925722559692562907499705504660056340,10304305952843871322184807883925781,2535604676849406111160065550694,85080896363033853696772495933120113020,3098044531815073008828396691368605437064451376112952249131332538782720902191573378,91720111693215521075171348730195992878025624447404,6155232501684810001286267584273139046662331891676601018800,91720111693215521075171348730195992878025625332185,91720111693215521075171348730195992878025625004543]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 47908525984681529681830233150571787599834692214137483227766627842701233962555612289014808118006320509169303341551154435673231092573473340085887677224895833512796340917816630688182902321868679676654184296124627584511652796407458509736078145670567560167189543689754476374412862073403755580899992964167709161251931588184955996558598922879188750940710820874484969973969740508006799940073128732354587793481461177423408133935765410520077928687283288668140266845848306805391732279507274078163143381054098281118852466001784412530917345268865558514723120860801535064194339307162028170403881175996641255168441824767086589898704712024525369666933040264353353010309136563737461731266404116743381582820987616835251441124131349131181125248068066384423161158646888651135454239220225177727452137183118404392204087291839087132516129335829239588153196058160450259671332655608788577433847861846109333872373274436130842378553099921592185069029155417424492763464661591489232493191874976417467908796249240575537354412069430081814087294192060754161585611569677216246068197343732299081791935197551042880225641268255559757389507723825752002676986502885082399878652775483306208705306755710865791073846146219973103973877963028145034525411558628126964319656329595860988805805506631450120239325796460263211056059378825303393617056803377749721985042953270293795310284264390202302322876374773338585274420404401478437145152013891700306586702429135195253187376994583442690222856882439472167773236412226625801403359512591853639145167119411653502712239540301414816654151537875818252123102624624630587225295286640025375706574049549958636344179716048930267075208174714269839263999401356768562160972084898540462505545617002707419663237030863871638894450347799214483251178494388425842471325888396759400794865296433909469524877417617694445632143934923908935581831368880452088438233028807304967019953972048617190898308797886596500853890339378530924611809663741271284228670967277854090266532273100271935854849669691152800005033628997268232620466792124440383630491669717995899489407384534679260901544733044615875540799454335914728555317112587949331532065507999637796590332866014657452551881354492891931060327950931773326889535040739379450128100827566037234211448333665556190150563982944779405510226981842263912902237585702283371754432891400647574594819409187513380466350186173147980059721378356884183520473798170435714495370659218658643011762179909686468390959313709654030675476619015938440582077038785595871945122972337125854443274096611507959826475945434504077262564238152652667945249410434647040458374971337919117649308308449669390484885026140328896499171290756130280832223496850247868599908957848054204175169138432439194677296300990663387040881450745649893256426182888707462890745985002031933972426944311486259729336180279608828955244731504)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [309516889542451198296058443,3169280050826692272139925973735,166837911262001433367916388921433254680,19797810801525452917984199697132314,103893625627,2416724951358573955940830997276,166837911262001433367916388904521820957,166837911262001433367916393320285072158,166837911450177997387021289628863687487,9342844188273449302085843617594251995336379493166803020626,9220244545004178193417175855422227260646880365591138102107,17039136027963772376227502368783144608671165280,91720111693215520182745326169521413230689869228897,50423664653801963530537104050121938335360852925985657514290034,138853851849132702951909751670954350526422067309436,628633164561354510066728764840957365755115543100084716148408413072,50423664653801963530537104050203067974984385427296077841623973,6155232507165798198216263408035712576685204196624463719339,318455966105453419206372630413354735239351755087294782238472197029683797191600,625342155446712097983266358251855174442072429219597837940074408892,93912676501207438217146443064928197193282215668728,42188542704370331133410963307697915568899498909153950945402620780102773759]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 49741836077550994949816097305211561682632682526495211469222798214622824515790048090708737212502575426061905533430546360718447640712483728659108703927629543394313198832866483732967855911296797376830051373727549514339667817279257182442358339011536493765290553671008261016703731684266479142174017617772446323140074114764028069043016453005715746686794741695895016705889711158821482449168316427652281854629401697813586648220693005674945668188005611078899250446905692188552487370062388861755395334497404902726649711471284595274096480214251536523943594671361974915188575679946122652806797864846597288377275930055307498720182396595346858811793141325027305400195926129403622597992577614256477007479496807607938843137230465115347230251790944290874033200089801722797780755877534635890855050220094054946980220000282993030796784885155582986213497428591310869585965723151552327224958246370960395232337210971898474476062990428788970009914028026946663179669745072170197339361131327204627389268122168593818647069082785476414430247805615077256124377948811207756470087582151962691341230969602840390736817637181270839536275041666155647638394007313688879696610521763350209039725302327476038627306071564616955449916748579828358868582924588488154878708079437887208392544746232055430539895560578206521892260855658783659643534408325453807017248980862973423667861398772269856645584092547380840680727335325708095545135449821012631436805077734067605255483002902991288089868902993213559647978967500197612473546019190963459580559972380740518422634303979621763011156551951530335618273398663669054603909040746518877202133737309647228621786899596191174709253324451231075185373424292000567366465999709357592521900991810437431976211463756726453164735088335849391425219468027417828849501831629906913271486923623363512451860079454910213149709153813164237606243331183184425731242709528790378825569654524232864758397022382023176371429792821789007908505696998766248429032726379370128941628040120819109075093674709412159252137540509633840961864741346251634362469014046741588405953447006904189560162339460251484469568734359693613343937574311175233937736149375515102322057234357378221347930571015568326620502819445339796859698220020937932055129671138412361991786696115149874729281972727326484322066355685788595750418677041576357115983567362862043817826341725461757792597328784926220850145097141892238633499977137686822229152633241512232157433250998430818760743228733628999259476722932356846774361666265723465860914483315904110433478014333206410488428350117897772258723941716075098741363819847476394365807105886282327222412805343432936496846790729918450397838097770839645848833539400719871025091640844121094959530485193907303337626941168802750021427439517650909508617381137064956469502934961714210240019667659831137053076130049799027185150)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [6155232501684810104744736335691230287863993631814328445971,2486052012296755011861819124779,20365678656347328001414658696113197,1366736168896056488290938437013945415855190,11463949768213798610491509163199242821444758682,3109852876785516261934466264219,139219227258465428681460672879133403148180621356201,1366736169058315742149971058037799499197619,166837911262001433367916388921164819636,11196302696925722559692562907013255163394518197,8631766257311676871807570596996479519475396391937258843318,9220244545004178193417175855422227263746870173672417291447,1143477065054602480935006978763263934851036666270706872,138853851849132702951909751670954350533023432043707,1366736169058315742149971058028999111208124,11196302696925722559692562907229445530714565821,11196302696925722559692562907301520728213286078,7552889396542091115523294289882684818632639791921076792511,11196302696925722559692562907013255156414213312,166837911262001433367916388921164819649,9220244545004178193417175855422227263746870208856789380290,11196302696925722559692562907013255161247034563,11196302696925722559692562907013255165005130948,11196302696925722559692562906941193171310079173,11196302696925722559692562906941179970190240966,11196302696925722559692562906941193164329774279,9024085115773344419547307435946978015656378948278403230920,9024085115773344419547307435946978015656378895501845097673,7356729967311257341653425870407435571722740134465767894218,9024085115773344419547307435946978015361158932728454343883,8631766257311676871807570596996479519475324316751034870988,8631766257311676871807570596996479519475396374345072798925,1143477065054602480935006978763263934851071859232730318,957901433152873751993175893444272769423024080181816528,957901433152873751993175893444272769423024078034332882,8631766257311676871807570596996479519180176411571682045139,957901433152873751993175893444272769423024080182340821,1366736169058315742149971058028987836722390,1366736169058315742149971058028994816240855,11196302696925722559692562907229458724854099160,11196302696925722559692562907229458736128847065,939942501033351616934289014219863495392789591038979290,16949933087052331903309295858270763950031105245,138853851849132702951909751670954350533019137076448,114739074833172804801548951931134545667433358617826,68301022113508771520534675192083604479390821288383706309782755,3451286244056493662294113471402150771530305241193922679707170254548197,1143477065054602480935006978763263934472718904408796390,7552889396542091115523294289882647341932231738416660671719,413070660843945685242159956378600622803370928673035914152064249066,139584602667798154411011594087312419972050872823020,6155232501684810001286267584253327172839947196689010257135,50423664653801963530537104050203305692113368125813607378218226,9367364116927303523819577170028658154299746406686788676851,64283677002861295831679769961230192862113081465673346353523956,625353605051994768829306656198615910906894989411634018731976748279,138853851849132702951909751670954350464840556801274,939942501033351616934289014219863495392789585401081083,11463949768213798610491509163199256015585045756,138853851849132702951909751670954350526424483228926,93912676501207438217146443064928629657604974308607,50423664653801963530537104050203276010573286603980172080966916,93912676501207438217146443064928485507223936429317,7700008968465216445925695604489049218265581375097307852038,957901433152873751993175893444279853026791580178574600,1137490754348111441456219895792881373767526116448169230,628633164561354510067576296616969875471852195134384805241543159055,939942501033351616934289162795638538693364028490378514,9220244545004178231558710122123799795838049282069341433107,751371154990854230376536052524332069103048085963468052,138853851849132702951909751670954350533015110544662,1137490754348198553742151656039527997558977442426023195,166837911262001433367916388919554207004,91720111693215521156300987144801611594558587989277,516738854663512499200190860427058261592936337716896355531033865502,921983568913829481875402134995444924149492162099768607,1897364678061534074720506594670473257477390813368171040544480907777598108661148961,9220244545004178193417175855422227263746527897901713878306,7847128540388341776328096919095482526670637361689659895076,620406646282743467266050960024242426916484336759332639339423067429,3451286244056125857377996869536311956530639896466008753451046490041638,6155232501684810001286267584243407934128123268972728511783,3383874853633603110380669054711899090212422115791577383700272394530116,7724528897119070667659429156923525500533953899335826107717,7847128540388341776328096919095482527113413245061494238535,6155232501684810001286267583678854076836792677832441392457,42186857546437559471911608499291891465137464949871111494345070477581380938,413070660843945692185140265467761119588919526177049712206344514891,628633164561354510067576296616969875471852196020422995930414542156,751371154990821533360140085963587580288209683496824142,957901433152873751993175893444279853026791580178574671,5149859970262206428456431452604446287362047953948358390233081337965909,628645820816867127321312808739793678287053646089175197507927371121,751371154990821533360140085938193054418485177964490186,91720111693215519209001475336466267587791171808745,3451286244056125839402620091094891991624852749478612458127717531839993,6155232501684810001286267584253333215107663788651790953983]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 17670346748105956437851455509539367683088019161644244064955122362836624862192340175158267355929239356165736990463761718940726685993665411186207434645999447779815559094283900853406149883357636320612544247927108569570128090678673405779064371921720721005037787024115238572470672875504654804519117431742672575455313077228113515244744538460990988764139335590201720721597771579101789011111061248623072430588712179082876297913016600283438026946843374384507864604280328286598740376693514472521948152053214769024332429186051205347186195836194803273411479588281765719225179806788107235879132739225745651894574355762280762137785641719664620130906731434353484432072866949056940031877623201960315799113925213931773189052108457919760096621058416211074754408592635041672773855693098025587167809722798795664412023066192391636042840728556659100464896871842105952585380547626307539939653658012010626093442455119832368625444795223179229445664049869529838874518511186055698232466855797647550148979872791487624933329459343859853152517021965874511894841828677195299075503043680151876578902366589452036536408649630321126370592515643685695716218819350000416575682771149376729632975911015380064490279808214839484254342867497682362475221222675040375152047330190930264705361470717129991699023374344773142227963290816156236244411569053843166957375007548209242476247087468448689529663769673488444580143083394782312345933095013643001296517651521993221417274997443695886158377433714231713905167195680200285395851436766819871699036192885407922572160106264516738483585878782572170618830005306400637834322553594763467297740820958877232334135019297618840719868214871034405207710345391069125391642905746723657880106878757203710489528643763498957253964765378689789089834749735014389330830325555656841813091558057674836969850844765456952856661089097810683092481666078978951767493648876373437914342163267324518927547934650023812945234217973474628218497345323372879138042051157186678872285394798497773996098801832755247225041909953484847770698344833329371864284946345279851911598047534556052135731694692958357150978300580349094677188660324285849084163101840319031051094416033400318456308055848417923768512260801220441271723733491227059927608359437693153372944684440771061556607654967027347501043240040285582497426846269929683968250408432990313877259006384489602949218357714009231980656455964227266360014930812560300708680434530988989241331474224112689143563350041742352623294835681186128104684074828758473571479946332822912208070164508096185621899677681400244804904186333263160284400339206449714046294096856180845262334307547395197614216416616869903949397288532481584415840954491661915105175167113119873917560998549341562509750980055504422935401256413592163279274705205396568406530600781289296540712625384603944560690867068878460806504031696809710229532065376820794834535540163867077526982248579149951337277277673609740463456650646205126188362328387770903074583298718488039132241998037786637879445072081019717293732142118779227953922497602540912928271605959284726095830151155523512276741047517008489539674439143326519751109593252133006270458205)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [11196302696925722559692562907373584917978803721,303468423089243179796098570,303468423089278364168187403,303468422764984006625422860,303461928808442526015811085,1125518132935080345876120099538846101531573974718082575,1125518132935080345876120099538846101531538782561267216,139584602667798154411011594087312419936866500734481,921983568913829481875402134995436512380144757140254226,921983568913829481875402134995436512326094960783420948,1125518132935080345876120099538846101531573966933356055,921983568913829481875402134995436512380144757139729945,139584602667798154411011594087312275821678424878620,114739074833172804801548951931134599719427932778014,114739074833172804801548951931134599719430080261664,114739074833172804801548951931134545656441195032098,114739074833172804801548951931134599719430080785955,139584602667798154411011594087312329884665162624549,139584602667798154411011594087312041619104638823974,114739074833172804801548951931134599719424442887719,139584602667798154411011594087312329787906259938858,229723061964382549497835051,11196302696925722559692562907445525952778137133,1125518132935080345876120099538846101261351392221359664,2486006065735759104964752797233,8729845971927093758742504806734112606886913134151513304626,8729845971927093758742504806734112606886913068180815638067,939942501033351616934289014219854640901577819444047412,139584602667798154411011594087312419978647136890422,939942501033351616934289014219854640901577819981016631,374782205314667648484765240,8337527113465426211002767967783609274855078116124848483897,751371154990821533360140085967211996960135501282307644,413466503845205005954575933,372364058473490014717537854,2486078603941231175314753744447,751371155659887475368196216801234445396026538417352256,939942501033351616934289014219854640901577815685525057,114739074833172804801548951931134545663039607598659,303461928069707047027830340,9220244545004847259359183911553061282505362807805936692807,6155232501684810001286267584243388589544031925240467549769,939942501033351616934289014219854198017572867884904011,7577409325196302192766256469723948338347226344625912081996,3545741970973353268924210736719,20365955904144933698328273771064912,2535552680640950998165506453073,18904463642770898426850956665155154,76737446845868470467233434645626205497096279487922883102731859,19311151821751001351771730061258324,506865827319585262947261045331712373374267856050112724312506756694,628633164561354510066773469789822773038760539153819988599657852503,4583612233005947647644707402580489830680856287113026952459815073279576,11419348277817872357099647092845782159238098524,4165733059665112784704530402603964988878221274726949261765373242830429,11196302696925722678562617580953876720550538847,139584602667798154411011594087312041557530107702881,1143477065054602480937116537551900008017001527570296419,6155232501684810001286267584243416397494970819660397899369,939942501033351616934289014219854640901571218615758442,875220383133291,58145434444992562622060,58735730255351268273773,58736342854866250919534,59326638665224956571247,107115245168,107117276785,3951620676003615913322891603571,108191542900,3832797777406804747994717908598,864225266855544,106041503353,106042027642,4090301396164705704361229643388,4129915477421837873158001618558,4169529558678970041954773593728,20365955877543842723739648568225409,751371154990821533360140085963585219104968246526209668,751371154990821533360140085963585219104968248673693319,91720111693215519209001475332776234212705319186058,170161549416369745164695490942620561035,117296702698501884908405400388388040954036706864783,751371154990821533360140085967213915601718127751884433,2485960119913047325167135977106,7700008968465216445925695604489068563587704622364215996053,83566933533969179138183315069324698719740705507720905346346648,3793247770250391142167729598105,4192693006332263424499197417750886945337426165335990668044749214871196,28272936911311398683279990391560600282909488337438520006722526983778758302,8631766257311676871807571814129258892764345964802170810082,76737446845868470467233434645626205501932868804572088672939874,1366736169058315742149971057985007370825635,6155232501684810110189254206426245703277987350722888298427,9342844188273449302085843617594250781540529357890545217472,1140483909701348791758525832225860839274460386544021443,2486013316338405107411855568837,6155232501684810137425137381710475958344445500410110635997,751371154990821546653961695120391321200928389297074156,9342844188273449302102460509192867456078468222913713500155,528257386564760941495275644704959552908179337631015720788615065599]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 72872783575624084141237314421439136690827842483772195159729011088551831213841427524619992050142627138803529058827502340364772829967559917881305459985175997615992434171160495488506058631175711700392276533224739560964076224716365891440498561991219686768248162450040085023021782194830181802993637884110198767765328451156475127706504420268861915663182498016233948308941974935667096055114765436958004643137597187613648426527467556043885336478093987820039287742229697907526269998025583410833810816724618561446525980643235555262957568247247844879660326931852879139057035823077947378826259414565872906957025598906870046058840130566145200968725318735270335828802361611930476842257286850580757748727570468351278087342139168782804657842897238418974435813281095743402957500445042598644190685645097840249157394844534457949287480209612490341009885306027486489626610079076532919986934014595942420962291629010128403948673876417530913345589580445247629209543189042470338437064782535311913296202929089352178416209367493035760074972816815623711452797945640692487714676593642176612532704533252263735166924425936937246621889253534433128372592271699487217942350048482925691633682930726350383859125994130507902743760420134090860789416043892035972436984272534726916420461289045652622775319215544525005999455570935106033441819752597755054650993639988538806377827093915247798017665856888677211200767873015360962656002776801766349133030985915251732755763296200882596424889307282716309400366281868176433612239926370773071562446631903623163099417601445252049961693043819189376269669799668229890938008988001011487605527331512639108891574893159942764495131984204411854175385941447212643472454906066322226051741241404110594796695581482302749774960632878901659096457050757377797681561081177972572572585518361518983427376169646920456885428299165014566407742385192165160693162842572368035962038883929308826111170283178061277986946021380446053185263985887739636327908663007373957796394679059557450158349135954322432809393426250027744444060539960570941109231676666115785282180580730656734653388508944998844782286295566638233106189922011185847850926414546227788380009415777821841096855199959063829448608418695290796328389400379283463419307815768560710147732369526422350339841066808834929761151064477216739691738242901210584202404424640201866709447972462810979954959633000568279819387181445011559934365383645274189801656648931586317998454517913548713024978230733001369250020432107589056593982953039135771590957538671076432954534568658924317355868592884640964697688324425508361698089427865454399975550654057967905190264238896693764328549530700209569607434922957613748191896698569674378823670703865214146493897487410555029404717030106806105167778236916714107986283818369779629635054774306020512694219964022963130456652001429295100726533061594038043656563599973177007136869354101346139476754262450322043873890223178858739146495616429963989822038983809272544922678537903619907537550869921346360014170614258113713437270933208468783947300170245694773763461493412174374599178044287365959761259841680028125802890991200081876281899769165596084882372884248907570598794118692126448078564202676484673174036961040020235613185072151494017461160358656)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [50423664653801963530537104050040808732005537734974085312507923,1260210123831496358817771693721978744623029525721935904,343792443449173588358236908021956789572670769837482783701798570175814909325379,138853851849132702951909751670954350491235816173695,76536579590336096682687230915331874622622156585386564215861424,76335712334803722898244485653789467020480493007752191229784259,76338777517459456189444565077322694875298955243050567944892757,34236814124938598428150453039377403643885262766694864186478192153158644061,1366736169058315766331291697716347296149916,751371154990821533360140085938192906844532588288111096,42188542658296204852595124429264399683006002531989923606896305070633579007]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1286326663660308657889624899368476725411832437119623711985289972257776344541088627726329924209979386009915953134296718910589343793386343936260976613067329321595767894579499568274258071149289487492736323770793924206478051893889534819989297678485654204016688114938387216628611071843703169801499334715659869827615470764912983924543846073998737922543077379113312889042620393862390831408839965810629474495653343472980059436230006709588535951941419225521838333710977786439891227317443254756053502942566183049588058542573469120278763971703690914380126733116505416587730939977565005061789351835206286954788658163817563130574483436302389049063195456522102656120576485919968019746181581324725919487789623966375790965322650515099387340914398141881275937169551619229583586948572833838760365454450694199062196461874302636689750666109850286360587008223082995662959178721664278870280093022771438016563393736429274969199125260253689705296061622474491248099872565862196217743357110153608500086658606013211028639202625811476504599745791415354918528008305572221989075009472751126074139617859218192226856290812646271603272422803908171844250488877168030652792677480005246060382219128062319197629366723251663535084595915641900808983666200432410536503151428032763665990583063365702344120452155044873651766603048928042526908869439485096843958009069234313040982654212319583407706369240364220933099627059110627626188921702520055590146601300720742940971126438593345483617493883445722381818289371639181531603680005984316868692141580293955822140985450893457528775413435528857769675270614788864649437104356644038619847451749568296855379519702410980352792578440624739513956351255605651449265535621983478990030288871535717193311548077121744940698106329347919177624743532250050856865935464137773179730951721603427346550464942389720619302597572812017317796458558163989244124818494667107122429384122708020389155195433677412553292098848355247317300926327145742148584455821951938955338667385594392171578168652666320027148589144412398994717834813105374511574456779136489209037344919013357751754203930965352840176261039731073271977681103650549040096172248662810824885807407095351913173584707974020189032400752158896531152387124936135904593528442330212738415946125592360289631835727886199538628447866859926045661327295951010015612069395167794520056603519193981440882301598900186390895559007439750793594200725728399645221242204141438859943084053632034514667776901681387404006426006628616594826554770463397461393534468096180324487553484377521951226141676500488929602887784238710777112859472581457055272524981524380583836245561237966672121321458566254339293827077993964358746622753360605511452509605291853850168315960801979775120665131154949728997372208658792844152166334934515373233099313662969383143106148085390)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [138853851849132702951909751670954350500024929415780,1366736169058315742149971057985007370859200,2416681420583181816690237141717,9318324259619595080364739272771107769934671169291829048027,1366736169058315742149971057985007371678475,1366736169058315742149971057985008713986921,2074528146661302874706099523292973202535335,17039136067846454395875438731361333204651733941,23071520311756515915861182852265679678258044519793667267235239489376791273425087755204,91720111693215521075171348730195506372717635957759]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 7574497243164139818348907794656737894740866373643615493869624008582148983301286204754713916590839043395270914015150418857092478186146066064804399336284423036239424331057199707658114139084125189688441115191408766025202962523005044512914246079684860917742677518307432031428788328568350602572777465530103010856796160935574166006515759184521180677286796817879837227584685538725674683012943922084287718497441761463106001215989076654477484506353554329870991870177151055090540070859625520503106050244183516886377904811421794354890764552832327238644683933858551087102478077907069121650527186382134444276927012051942201353891585297978603022100970669972518199189690722864436588181954628610081826719283810445541809282435269148847252055711346837843821318974839917451220481407310894826543563619142137951780573648561049102862364530136025116354843455289967962639192014686028093209499929351938034404421018186187711307324717982459938043069561358840493793164415415637771607621870842936686863489219984586888306193690724726326061606841487398689246499071669128024485941903440925730888957064426843029747133809079406248493462805586306452277756312972244021572644047441379711808115046170280875424642634193525668444343329785307755506986059783264140168833426122488423435953520311587440835437436140764823361245748603817709396656351753130720976900666246828235618051175426199904261014346495643332622721362635396338857707118429856463356464961644923515845468212587944729625539142817155047052283655392082480611034004309880976340028293480832747999539669083422408741107308614650025829479714797595012302018829593531905862572956960282594381785571416972436378336352436539980870280285866989552010545331376903232988598614602033779227303324667995809575296043815272031648923777634519587837540203152110659501674069468091208048349046675607328102820109980649912155961648811901534772255662467207074665283275392152540925937020045452393069740827929064858176601247092253049501364737605875549328991088572897108398592630245423653799533695637466807263156647606306343696622479570365686554938286877848780790338076190778838727534979925394074423277811802465449002263702728134232913211575795515096659396433801551707535242083907378416957806074136534427314311317721599266594542669677462656442789287036543947704354088679441903199666775354293170766782142314166255696251964805834939404777826760352525597646446317464420505693995098696383866496801746201647044727185836410169070886565078139953832645312895147087085216129860013687464258413617329983373031316679298136813348502663141101792177156785618145018578051626910696766955365151906256980269670713444050549383538385317992090589161812878248741891059821550142703345674773663915117549878784106883822149956467555957399716997596441401162852295105861612414960010330047654706622359975210513687799362520375137207171696380)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [166837911262001433367916388914185499674,3451286244056616315817104111582315084163888823506277783439631888282656,332930529494195369625643025045044028930063617637483075394275425749641660363814,6155232501684810001286267583688761224961714383628006781994,6155232501684810001286267583688761224961714379229960270893,41966851006979197797636341311274022164632662373291178876980627070455837744,227087997345517381785817896050804518525040473462169210915697689198393242186838,152372741994443554945293836373579968464840808068191,91720111693215519209001475337794721483834462598469,303468423089234359006754230,11196302696925722559692562907445536948968125911,9342844188273449302085843617594248363393742223452843013600,64484544258393669616122515222773392784565956690281345062467045,626987660004033304024573795658400664544732861185083416604585162232,751371154990821533360140085967206388591468745793140222,7079788370289325567]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 13587918917401274521370411391718159806221612535418590193071432069151406972866657558981376978031841306408033053788904897507191839854661751479033381048042465474685406414619362088109735639411508335625918044308908765349194164483027713901505167248023546902099088663279615417647890510340645569367936411905978316898187150911173717089167747959655435484998677275297388909289011014865102331918074766036463948865643024235330569547899808420199129638174270622057202183588699331904947732505295348281134013551377039480723410025525828396355341525224725689384462901794127899142569965966054657085930947107989489612535410778072654991127501725983418959295129901980255636743881928650273624580522853328331419171927627595876988554254644289291203131667680223307679781663034077986878047071518037553874972598611623928118200423492987256596731240177010362998762754473960754893180141533811204989926159896612164476939511709465298501212494902872708562698334260702968274501465893476219550249653668220897334160470125441560783999612817835371414266853129757029800649092221626451356496681324358537855402859850937875654883943429336397185694254995377569512992473857131291431623383193800565965178654265746780434246446028742660108691887481201311123752773118422631053892033346442443936661589094030885114637691036550019928254216951484716876969059034365625885729141591690194430893760223738185865292948866291433376721662486261448987375358076435490571234310899873254353711032572728862026899639309003407673256959853438334507217014908793523754518236147606484247758399005100581568637578958364363504303011716503192140828240617989301940292445853586718425396079192332476919848908549210357197649368622570301748858960763233908634108774393786045886176706632139280588318685384831554211022616985079922851491551827203019852129538741378908292095441595761378444676598951581269666413855002119660006906649653174609823535559749659690966724128841557153317339599881182157741913253642479205666415053279510177433115890619409611400865109391548921419175496485336034926669518783233935060412497323153363467746011063910442735485734941141937424062042480019607417050254826663510175857072939468446959758121258384154574720400404012800993748167956781975814649376022334044446647825700688841766607092482969202763979155070865734168800346098997371345969149337239417149916709799845557880806594615931906326688529086112473043285700470244540141688537027541936708226370294503539567858094805920710240921869897627654433015237636534665648584239156480585093514899804113621437980046971683469731371479373402820400413155335399783905787701127501541449313010900939586019392287092601358208067118024174372541649768139051471709095600733583309405750066356420986624131976273868635311224949925219423285595646451857537483033780523976845340206006733471939974666163726684989973919276991526885298327224220403163977946619934167542587978539341934448871461449930415786753)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [9342844188273449302085843617594251990613922925106711918105,1143477065054602480935006978763263344284939960372950554,150911240357112652027090151540863613374384350033615,3951620676298763822900827879156,5149762884086616146466642041577126064715505934690531763992139706824538,114739074833172804801548951931134599719429275252572,76737446845868470467233434645626205497091557031350425502087008,114739074833172804801548951931134599719424979760994,1366736169058315742149971058037783929714531,751371154990821562606320425497530377344937948427810662,303467536960791357681006456,91720111693215519209001475337794703467236928976866,41524357308536087871046909600030532949992233877110408787078912323501193194,127329988138435273078182053020245784448789229445864594056113763957781302642897481922148345,28272936911310595214275820559293170111679801259955226349828701823937509373,112443235918492122596702207]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 288606866077426885061623352874575190618912065766644885999134552077570613788869993438663040149568300421583291417985514054553143021800459984010786599559464966805072685243488843084797570881747319735408297804907475988539997947740087517504915322558249860351924836440168026933207539094746409564978189557968406265115944550403391222598868230216011533664134214393554754865636868354938460140083866789936218046939654427227988454491156875923958159666934034180616523756579281640049355359793913840956241082439554808372013335112711049401020876639305969532991826759099872065326236466667462176350185627595366949197848434166139471772412896002729378825616164769415020277624501618005925305924600351379254863728213254751078139326796927892560755592567118237394244785961762803582958978428955869079342466712819728271839305409135796555421129137255242706535954767461802703155682341872694796887134449966893153752483895045014170086631728581341454805988134727458259892460145828572420219003697189022964312305130276739930602848357091328259978676530632450259792654524097342869385834740095651181881983055786696729346348830044463575631880705543203040746916044918567063353852281014272761288073319577342106853988503284901855892774877564648380485953831965900003575525459553946973986855373374167339857254966763269897920660998564969431054619500365568617022461296224555166859757619717377152848093855590299235573908759839036522733946530598046616887588534631065862069898692414104207712399837581437118343345327149186427964268620112380787177808625000795394216836533639171308187586802195042666783909091378874434925495275054744856922307216221324343522374829544589518078604335810944412976621309970377827424602300898899798156505806931497576949352380712120664796239518002730841853423668026216076189101554557335227878171250752554217842381794566959884360595545082283415897119820649030561470925939937390663465567110169926580644278693764280533036792331146419487416749519262898600364762579705767187871773124912783173758180910268588844986263259735480243463620168653946866199207269749479584745881056927911647583943743040625890906915083856583849957481380563561125282803092393047262527893695467797140983867137969749475914290865730470025741021960515640192714749871804264266935454430705696445950837269399451062627949742639823045214682835128846845960026189469137882945131181900277407085048755048198770852740485620787836168416994903411426859472444834819943279988528483777953797039613562918354546016498506123729024927911342198440687260233634369757195912567192313025504975982901512949579434010314124121510182878707753205088136861972936739799411188860139159044855418482385483244080267698640274553790141189612699836461013418386221242081240569555153200607392490181958961974437895421258378987763988952727155902141237410740834307269069187622059252240087918944633718995600727549710929768891820)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [91720111693215519209001475332481086314128941709496,6155232501684810104744736335691206104477570820783581100279,76536579590336096682687230915332082640070528811306959454796104,139949978077143508456005260699674907292460776290730,280467981311496998323408511298579690650718706408730606742612580616943355296171,166837911262001433367916388920627952058,751371154990821533360140085956332106891123844146002382,139219227258465428681460672879132376327465580886482,3383874853633603053503774362648048462038352842507288549395049766943231]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 218295083699264197012836754859633024376171940048124361044005262359792497521359383696783916459997289245169078486378122162607310659598757571241196320447340056460278731266040589618581100260905091964546641581011466476935323492327446232107794903749726992378091630950078025992686127642004471522935512012186963882358357575248608153275869267434418895416850922674189919976838880329966174405744394803404039906974703281835331318740091116267405128254390142939689790601372221677279667274752810150747473442189262973141668710350512389508863468464607078787314387098561696956194809787582363448323840706193063251592762355405439605349969950137521186379837858089425771085906692592210217111711886811374444989134559906221343027053778396014002621541684795284749500754126946324676629974750249576182846112246181758195458762660787073480394793609946639957681542783615730082984150070606852292256175339918236981461015940345402055594841806665168230887091593087164716274459936797223597409591476532165769344162167623827359703881556603088850578965351991771676947722904659634865195010867131672232216848377746049789112139618922411003893462204525926085975300446095404722271955945567316132352734070083260710162238851503201462594189257081098861570732359080720394201153279895954748423454521378585171770864569647024836017894277606372632363894602129830877469388548934558529075986734382225042792013242159415396742008942260847724322915347763156308529103134750017040643713556562775069758896993020523696162231494792055103181124933778401809918972466936675110802452024039042195057121092642969128333160610920313896787279677637158508125662008121009080381413045619042839236912693353799137052208197848087437842887692204483154047164688427283005157715763487699276999103281552255596015618760404737950333156524386162813657834227579971396665499400526652231037392790585429279845447870600716938143452313713141484966729838515631987899391254001821657828921687741496621476755921400801197708358295186698970892150450958341794457143756333648655694723316435575257610495702512584975397252772894271790831336099519646722428748179493726697351276830594943509367090943427325959922702436939095459817811415419714698743592865829830659491750894551995648826718730930316787647287587762976911305531052831759567831290399600577947816357328718861311362072727651291289966655383274180750866308162713037025218663005121997575304273148764029287767589872867481684592527754618332570612084165213168360089355753055542987510313981560778860849289295935316482885887707187060130278688526559550638227920368879601633761733930043276787540261768856142304610054408918602963399239982141762335524637911472467380493237637464293475861519988623559528355080368537423896187399438460986439448819209606754977917520518414817785404945512988483917992915293993312703354739978180387628890336)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [751371154990821533360140085968423135974701211473050410,11196302696925722559692562907283396365924334397,91720111693215519209001475336466321630986432314187,11196302696925722559692562907391599306556078972,11196302696925722559692562907427630302598298623]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 2116489058442420966849846352416226668545597229206083375689892016064053194568962548453750894272980093593217329567704347878420785938769269462711479678896016828357365993725788982401696552095413898043654293514438626596248642039101281742134511595857640199784075469965382163918884670240152602251982597603735946912139900584370721906796008696454601589666452551150271553411008853168621586472920889399294887861469071380395743821375897976178232566346596791310945638119083620906290791537357569098705757425416482616973604115021500538345858073574984358951396109999265955398711561564083030517771110224188148177724157408116424076917022398576272285460537740321322738907804352482607737739568169481982950654655737359458480934897779065962360329593954659977404311376582995973516899177039483063242210216833707362857424679732917800503393859655614729480063251808101398675571509403600243430723073970922000129794929328461691776025943701283841885304483459589873260340253731817891952522841611778229117214655372877574749172772908236870867436166589737792031365589068626849652397051232916246262816385184662303798293558181001043431275251245547927644698116988775062720244190438774958926657243186683183715962394361712076555506635714886828705557508022246362472190830748600267934062650219877592752996814372106187253739139176568072529068587407047811938797186161999460885658513844278215535326357575180049978372155763651196943606022771557961771588753249887997875849178109656537775715361982427205101658221411475677721203530998761966402284270304091200018578437594192626490581660809184881531714541321769239087533775692144162856885659610379546461055014135760142092476561554330815898742316554398522189845279762740245295781350604099563598639510487375784228746341415778286947665248261962287552025881835376273733247926501078124162178646813638755970161874233857575855919095891449092613947105885371948412880070661160523393019344058163042968209733233754041131682424331933675258581846211107650256688703704920833871089281231610534442173022013265714753926325752656873233066778243800196912947569633396592247592736422110674783326518650679500433892357044493307286665493521750008708777737701618912600599964214959275979390356203365216858723601306761357188612033021337337911974620996551819146869366035721925933299882769523388210885046018382471074562229371844604522470424905027203535737617593603426567154511704018483759870107720497941759884168972953485296707056027320181026493607042894462848894916752953382205317876056024238769164878610170305029932931749874990702975500282398034766658952072527803759435969500307588052739959224591997859913982655810010765108493906642303616990272482336827296370357730707337430564744568564255865689364164839751979988839881830915997884780408224557810567016786578181843045846944299620187779676490424848779993969292848508074196748369315378091169155771160835558798789)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [20365955964599784346669481067412956]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 477 s54 31744 (Replay.Compact.unpack 477 31744 10464399893689087897719685347480110347256633092855952664184633101699682885198289795900107112807831204859277950804485485826377127501852219434179898060137240931915577607903833509721485507607439938525044060685842296061006115081789114514346934334243847564604391421807977015453422311938077329123479765203376357019503479831399354420497538836968885180564481936841443745459093418706202743863576351363324859884654763270804105139968456038638776955446135025504348770814650940953490911336642326556304792041974595245375030034439429656384511636048275317953278123955114820930895775963599769031688265142299191957070701076555598835094628506255387973213689629092584295701200423107100854795191941634431211053540994261369644083558380551098193015465221767081100940048591561461914829029110880391490692525280701065860217277986160729060946451078144497810765242038349645162657309572130326820935726254679807431575653765904660189686331132146336629389748237454088690412152348857015379047800981855335428173615260428221467944561476335302055217784619282587117531501410112241711692641302371401722454957991963623522242745568066809679784239478294949289481985317636642256025467102124438951835269359720010423268275364952532482272424659251940027351978257854276594419803848100890270711347699380966938592539145367954904804651207399252397218770496595229393994459174597667260240119864890285437709351567343769973162562649562522159782584979968566799500530620341937786189352030066905786563824113439742547889845159366525820586079052225333671355714619434825770737622616121049768199860045381694419483573263068430668997291776006541237622276316059998367845846344062631996877062926679670358298634275523306451826626727299333190316152098946489361486605545440011199781105910539375079230038408972359543311664256973051765884003327204069908238705261973060941170824773331147931151958857077081446546016985099728964799053367229766621005948173290479420785260038819582490860038913635778939412081792216822545878180791886947907972066442497374767817964901654055667951936841808705458002239517681775469277197198963633249298116723420209632317645068092875180746382289062695761296239679211835342348139426908023286739939027120139379917672037733281782543758791841772999696590173599706595348660211429289721577674181057143408525827082768326958405901071023704522284705940662478140847660125579026430263970294676841649933444544701289323902480191394316495780410240572930161013139826283104755869906344601109193242915503422926143923358145514063630475097368751913210372015758489635358480186100256343906918311295359745341505491024281611803147002511817278366442759869818600)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 3646772342125479927491476041135352494324994531402790668557236211252612562944 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32220
  rw [show get s55 32220 = 3646772342125479927491476041135352494324994531402790668557236211252612562944 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have bit4 : assign z 125 = true := by
    have eq : assign z 125 = true ↔ Seen z 60 1 := cell (x:=60) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 82 = true := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (3646772342125479927491476041135352494324994531402790668557236211252612562944 : Nat).testBit i → i=59 ∨ i=127 ∨ i=146 ∨ i=165 ∨ i=210 ∨ i=218 ∨ i=244 ∨ i=251 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (3646772342125479927491476041135352494324994531402790668557236211252612562944 : Nat) < 2^k := lt_of_lt_of_le (show (3646772342125479927491476041135352494324994531402790668557236211252612562944 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (3646772342125479927491476041135352494324994531402790668557236211252612562944 : Nat).testBit i.val → i.val=59 ∨ i.val=127 ∨ i.val=146 ∨ i.val=165 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 ∨ i.val=251 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
