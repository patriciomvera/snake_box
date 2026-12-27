import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
def a0 : List Nat := [43759800321,6711447554,41075380228,45370347525,53960282118,45370609671,53960544264,53961068553,107756703420427,178125447532556,107760998453261,178129742630926,178134037598223,318896762949648,354081671974929,389266044063762,459634788241427,354081671909396,389266043998229,459634788175894,389270339096599,459639083274264,459643378241561,50583172648986,59379265671195,182524567982108,59379802542109,182525104853022,332092513292319,340888606314528,340889143185441,54981756096546,72574479077411,195719781388324,125353184759845,195721928937510,336491096739879,354083819720744,354083819655209,406860377788458,477229121966123,406862525403180,477237712031789,85771840229422,94567933251631,94568470122544,217713772433457,367281180872754,376077273894963,499222576205876,376077810765877,499223113076790,90170423676983,230908448968760,230908448903225,125357480251450,230910596517947,230912744001596,371679764320317,389272487301182,406864673345599,512417789612096,389272487235649,406864673280066,512417789546563,406866820894788,512419937161285,512422084644934,178140481818695,230917039951944,230917039886409,195734815412298,230919187501131,230921334984780,442057099481165,459649822462030,477242008506447,512426380595280,459649822396497,477242008440914,512426380529747,477244156055636,512428528144469,512430675628118,24430153815,28725579864,55572861017,63089053786,63089119323,178141555495005,239715280654430,178141553659999,239718501879904,459650896138337,486040249208930,459650894303331,486039175204964,521223547293797,450852653797478,521227842523239,486039173369960,208928955142249,244113327231082,178142090596459,244117085327468,459651433074797,490438295785582,525622667874415,459651431239792,490437758652529,525622130741362,525626425970803,490437756817524,525622128906357,208932176760950,204533593116791,208931639627896,244120844341369,239722260697210,239722258862203,244120307208316,525630184984701,521231599505534,525629647851647,552019000922240,525629646016641,33021399170,31409672323,31408623748,33021464709,31945494662,33020809351,33020285064,33019236489,26577834122,26576785547,22281818252,3664450022650534889795930886285,67385397390,66311000207,66309427344,67384742033,67383169170,302267762492004626020765843,274910391472276,266113223659669,266113222611094,274909316681879,274909315633304,257308539654297,279308438048922,266113761120411,266113760596124,266113759547549,279307900653726,279307900129439,279307899080864,261711418069153,261707123101858,560817778692259,547623101763748,547623101239461,560817241297062,560817240772775,560817239724200,543220759761065,543220758712490,543216463745195,279309511921836,274910928015533,274910927491246,274910926442671,279308972953776,270508584964273,270504289996978,560818852565171,556420268658868,556420267086005,560818315169974,560818313597111,552017925607608,398071264022713,402469310533818,3279016385394282684,3224900622098403518,27008753821368175268034,3050464403865959064571037159619,411265403556036,2476177510334592010144664064198,2525657627678480807669109723337,2287973139692965937119448633547,302259497341767509328105677,2535607095586705459667439325390,25475914766627096899847910121705679,208704455230429975258958239301586817235,1393966072005861603024280109615997102526682,113022570715,35568925878272918294751,3070233960267881539989504987363,103893209316,567357127332073,38960820608334628917483,3603249178610241773,39551188485081317937391,3098819629918097649,3675280382221521139,3675315569814835445,39846372423455736303863,39846372423459494400249,3711313577287061755,3711348761659150589,3711348765417246975,333675923362456689726525696,31288920883831541240065,336089347386791491111817474,336094069753274360757031171,336094070185619924984598788,340930363831959589640278277,353021097515452191936155910,26566410312165589324039,33649960036470057144584,355432160788891122726408457,355439244338615427194229002,26861594246142497984779,33945143970446965805324,33945288085635041661197,27451890065298370400527,34535439789602838221072,34535655962384952004881,34535655966782998515986,120960507810067,129756600832276,116561923903765,116561923379478,129757137703191,120959970414872,120959969890585,129756063437082,129756062912795,47815762246051203027229,3819501138447864095,3855534333513404705,4143764709665116451,4143782301851160869,4143782303461773607,48701314078768254816554,4215848693592887596,191337842970925,200133935993134,200134472864047,191337304002864,408630210234900743977505073,427975384820241810414702898,508035851194675,516831944216884,516832481087797,4305826106662457655,288959098653731884241523000,3070233959382329738058779529530,113023684923,295012141214655439283818812,4169644408107663073605275881791,114095001920,128159419940173982030434627,3477198968454582596,2416735828444972180940004954437,2446464529325809719336397869383,313127430947922561951928650,128152926073697919178445131,104429883724,155537931874323529341201828037962338647,102821106009,3119762450584397507533415059802,691532202960220174630412454347890863542622,115169988959,3060328026086924428792954491233,84567101795,3119741889989765757008772010340,664304292800071915311991110453095818269029,110876397926,206039913664162661956565979142877581672,2846466294286094697,113021522282,2476109802223759500190706930027,298632719882923624488341869,102822351214,170161711705452658319556149254280450423,19311171596153290128352630305919354,102823268732,35569376273417611514238,87048562582899218348249472,2535607095586705494856106381697,3070233959825051595829419381123,4341894499788001668,20771693323419513955017337266344325,554187955736966,4341991270772511111,3793190947490656690368984846730,27747505066844585657975383476113803,58441194949686898069900,25151356648453666738968737533628813,295012731618624773455778190,20771554662043051476821303970763155,83493556629,3793228427437187229510511694234,110874169755,84567298460,111947911582,84566577567,3050464403865959057973161628064,309521907705524744099860897,309521907705489559727772066,170161711170590016205490883751681823144,2535607095143983637077412975018,2535607095143983575504761295277,27585225980556892053241351174525358,27585315141253940271372244104417711,110338150832,298632719882923621263282609,2446396823280976503628763992499,112487010740,642530209001119204771914347996292357755317,2476109802223759500190706930102,110339330487,102823137720,3793203040733890052310565654969,101211738555,3733781915305984538622387294652,696978715322273219143025261026268733772221,84415795587345972134682132478004564416,4558164052885901761,2535573240645593304058561532354,105503625667,3477185780220891588,111950074309,295012731618618159744029126,36453054331591537136073,30506011840789780536677430304969162,2535573241236033231813224665547,111413072332,102286266829,3773396000105323967912179667406,2535609513438236562946138280399,673539249555000254979021396260738522069370804247171559,298632719882923621803987432,11062351207135056663171888255168006804626772464,4449958882895696372,2535609513438236602528556880373,298632719882923624488342008,696982703330828670541331043375582245818876,11017265110777458660589186157821760148980109823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 35438181851649576558958587256731079361757804561594835953578387874273805063239342944910498312346509971085564668097211927539015641316192211083807486026262033061616332861363509566832766537185312208667261349821898443771808288951026198346895614177896362105161907911063647940979525332530645137698413873225822717032187715868949170836356122786936783319472867751702931145454972519118657895354588180070406953927346915954413855117441420351705859626809862189846864170099254432745148291683466335965893790335764716724515096309915757664755697081837443667645395997520860058913816051296160099596384292960064712767048915938714283821588471678706333795282790036973442664079720017497096554162055065938038491298010595538764970178998241709018697109200996436938199196043062669258731444725622790605938193729144752072067184257306305783856607878689084637626567333862500505003272711771799284812088091523143085562260836192464784008744076549663953148645772883444172028532034230564811061536416625719745391161933148774403442040703593913159927052141139915956554797166893032590709584600268368336590333576971098319053044646540166644886201852908534411163433724515821024924198409960933674650388431919416100155740396258999547805952556766073133601830407466795002948413538950500641044451845505320416894473424651709889741852328509168027045311521161792620418802341630282026311562989186710965726080014630227351869770729778269995642717578256931391490023431665815298778314750114112396874818809720050821074703960229019383076465336351719256512158426808889565747166515407285460511073392160837431529233030216545136606057734095401298158705704995295711403613889433577202442079691608525208359232841558701839033865406537387527336286825719008494329964964428303316928160693484749293301831164912753276492917759581628474076341555535652261517677060063690123958219600867763140967538962662849029558341313287116937632570373463500575793811780775656098946625551632004765055846036121384990406211548143500317236539806492214594832134411284055701824606464732127880341060197421794942319930244975014519241403779380542478005782155877210884195289694733922340746009068790054955458938849110190473828892965328951501988436119698171513233575741125286714636659984762434358937105900981942034544018765514851520690821765596078797171076413895144123238099613846610827068699548892984390219973939815085746105135691993966958502498007969203828364037684169269092435864260448947481039679984935615769432185414145069232521175853045070498936545878016744392229376407932150508727840595564872907363365215737127535701383821052095744137057819110083998039857570768600595382286559874601964012739095165636275065536665042452255899720489828806414416333882611747203441156120847359692676641941057164507463169189986995526814314999969983752227442788740578811231921964315594728493535713157210220557569934815101393281059500424722946735393963691527513512020464885014016951195413509067486890730328821978074719649859043753265848983758036303284750549752779652295071590731005463027432082088173855594722215962265545991370977895004319387461553978975974591123682041803948832944781490161590421442756544489081568510088969699985251201932728271172516379003841042276578067128857630917078882689621688334068886726577311347871361788395537727561938215585859213145645273416188108123239171668520651602397616943449759252351529718400807679972594180764785268200548273081273707612560984125943487731911815687294229120156372264103855699716960295970476683933266814806169407433553942858353740653026939073327718481534357853212294373227016149691131051881473398801817972906517299092399679525642529010570884502934071603975034009368131653381075812868306150344527692841386760156145160640451033681985102788068837022087561092973260331595303784639921776442870010547364219704735685802985960912825777386109712731268181298146489331851143808034439241000371493847069286398704847719811160921186677464813633262251474791040263256999233879729268498571313224636048665957365388344479058056516894466773762434883852731479756866553780102959467195384572298877563692394883035393448952504243661227750795066584105001405374687654293927104327763768947790016357532017892262016038044052243233573437442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161873994432793887581054965124141575,287752387290192760381084169,3783443383625320935505759408656,4558164021478560273,101210362386,48848779914178937917973,295005647204097173703234070,3837394576446460439,2684468666815910426,27585225986601521151314490605310491,1010230405321830141081739137568,168166328030740151380266563952244789799,3477185746129523240,3477185747471667754,543192568762924,4449694986146386478,3070233965875637697401241178671,139590177222473227047883006925876923121614013043275,164169799882636229055569761697606832738,3329954955277130055888478480600083083552139555766108762920756520063663,10053910126881663160460827010351974620823389091240582124229,3333026603089924806,30830530399284500837729454481380166,3367337155829698741366789116743,24989077542822864908519858592715691,30993968198658628869399034602165173,2505892906980899719448264315830,739398532462649733347087772032579885969079385694573496,110873252793,34535439789602837730234,20041338341885045609676095286252477,11017896750625060136931252084828715743296721858,110874039235,3733769820882015423174544135108,113021457349,82955899846,2535592580064145896618587558856,20041437374661628856685563049284559,34535439789602838320080,3783443383625320961880615785432,25475914766626949073676149126501338,49620195556835547239202333088156947115957836015179403984016358,2069037098102696488767364440357910082393065,6228801257246225988810509802979494547650343873609506657265,421299389471695864436200237477668293463407033133153740020131664895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5788774901864454686190559507489478193836061917842919722895047656912422035155337597224372619651657721693291806520819033394218784205254715085173643157947297694774003483605527994308682313449393905640550996355627291069868318282970234801640728733001866436769808757871243065183293601453905856653153794040573738071715767819257280420876618280917762424206508845026746063524835528072861094397019706728990325790533028559269582602009956066342083254154736397999194037827984180906549418899128841332220487176337330861479051759469353153151332055021285575848300696983938133244289131417618124058139463443815137589108211680933259770646920335701890500706707794925058277331341374519183578963393797062315123446811063716551564336342941020813037651782285648184583581459830792316983638038284026832150445529646922212353833012022718621487084604142392965725788347857060158859399867275586688315296789323607544977520661484338516980742627013740624410750485989765684367953475088393020948822328286096170805223173482535017425048167713885477585505006169478161806782469026021839895109713348274828359534152698396898087115693006428273736988014783431793411091153861733658994585804388105005940264489450012368926018857323178375856137454340738662669135114549841078879965237833731144604932591037559966834676715691569632691537270367290348397668641013014800275128291978235705559810777065314586428299064773954731976217766831464476440970672099726383447641939410798442429449735407717055938972394447081313509436594913775722853463696031893055925710050184594852583383795365617028781496814882486877967564600264001554395361450101418585431985897294421650620035548065330684756098286585963935261854230721825406495910738022545000416185119604621682292062687126086565349626491472178558968354467346961359706765910228282113170421264091404432839016034360453403678380924791094260132279425074912950347798396071541965456084208435124722602970663161275135435507383172897789952422155471165262129859671018198635326993773634018477864709873259036454449448085164948057937365698902645086883629389212814659211785232275742899724447525575007909460460145493659498028119638335132785669569704831283156646728156309229032967565365322957322406366549595452085213370660316677603687178176788905663553228898196024697209063691725480672575249023958254588465316885143186762880208726329776278279503990688171331616706116598939914447836695192858613410531804103186794661914334207134275629623916809687868014474403475526689544900049752365939936188195070554307293449950190908754961451048636043909970605889596236562823537165913967158074870253141652281793877389726312732758787999050253684756286138192228458436061907031453696423213873835355864788429494974085084981299740376573013607345017937361295330108367893314304338957432964065091284192409705651149787529811923457833685689090899694147461861365799330554482460324522127078974105873160996001769785093168574708946572051584171699094208)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3387146614605051960202877408324,110875087953,85080896392781895029846871741784101977,24989404407358533174847019681223771,543207871157505,3477198972749944066,30830530399284500837703066202313987,2535592586410600569467410289985,170160738040834823332775934248253658436,3477185776999667013,3783443398825456104031044736326,406488642786324323337335683453439305286080748483182177590954595782,308311358446291260796278216,302259497341747723753035209,302259497341747719458067914,4233768524702356939,112486946252,4594197233455863245,33945288092232380028366,164175317331953521120513328541959886288,231612340970127118383937367855124117652190926810795723821902649996036342715867,1039011201584499032359327789985506487551277292617359052750311296329434187037233952434986849791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 14977691427419509398267799401726553058687820371450033992733835588291073919981445318957049165205749230092796340084551032057036248880107950683199468714517207480806136951500642230448409382056248071070712456957833490031722923175320103898148727839953776442655198989515176881563927646284293557552691721197269709570397292251145805946843875641265105635595463565140784831254339921962371861698368731735755805227533187443735718485442604321830329289295488830117558862700886040407775549791106869851290516741122410949989616204742142549625155369570067298140143466979601715375391591973812002285721132603281905971719939793372400835985139843067909329897549647810005162215029026202551088280035432397104645766416709389387985430605899992597835124251199329371666313327942660614459145755556323859267396773334183931520924637587581677763051747959321605501472331823976682342553499770311537732214241374572824044818346716499887406025665299955848077790093027024118398836892914918246764860008778388476428166035167895197316552140400699572879797401038694014130144644448534521781513627455273011054221578589091110593468269941721214125043217832384514183544786511832487062163947358236652901287691460401384444141731025728901147091793485368805552153935327694075855324027867386033248025892678953016514816914675557717821125568785416871985645184074219878418655012832334845436257414656349319797713455992451894882958737417042196430611439613316101191529092782800207953048516477600555971804683576319932388128151169429402111848608299772333798343106876819110913018212062258913077250480104978544416305966210809735770651327667478778790460784441890838148450455989710933031569108965726177197832739642790951515456625871567779059973103668188279471838634896112992342504737224636941535206233364364987874247351600180570128122312557462526805444125696706978668565503855356457923137664184005886921894618500579363198215057361462099566711871081839691875596720256135007687040558852926001115996028434698006132273423886830202144661160549553438322577097155309609164350870674917316753079305257790699336204063512481248611907809895910495714987135073115215596987323097530057559455541550022074046684985884511476191978332821484901031596419514555603916622212328272308031292503629553855651292587314460942493159077612195448308841804200849762368003935529744186043807238832894180535531084086029844614317549436865149646230935987421894656698191976129604747202001827927160537789484933934632144312875806710054100837742541767260192762296593528817596416553330261576289984084774882861744028948665353798541082014660700580944373484780617330417487062678200521968249953775338059685711409601225142804522417356369510187192153850649872550088139983445793673253316661911119538098060058571366632929540458559354566613393091295230254753084332090750297461727661917331834281507333609222892584255819699355382110406914114611263033370982207826076846438240336236806242758249973549565)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3837508939079095850,20040258774735867804634979870610987,2535609513438290639127016085036,4594201648680080991,3109856503267827205040684045923,84567365260,49620195631672469641836538495854685582924656948532025538549493,169496610394875521007324708149417383694,302259497341683945904609041,419653282312539213219158978113881885899195836329311037305647961941,30830530399284500837729454481381206,4630230433353570145,1904771753269933633574561506561179919168303683142043488868326036555031132739671994,49618871465708210964287701359407283032287625766663925399230430,25475914766627096899847914417199071,315253630784980037552942987850135764797962046232419767732154159873542541897106115065794245314583168374139033393764347,114739119467311698110541048986241823406283313027071]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 35056972793342511520794523963639254889740078456037010349737520454534189149285659801871533039852544315323987283022755131122821412790473605453329949979346525215209214890736820187161014249799836951565878068457487847806266888598251559381946183929699169470304469477816996462234497347186992404237506482506206452704291178924608861450606407781237053273470521411588873454243914739123236407621622797735891637143671129335044170521099929740077806877277758713766191618697136342677017539174647605117645945341370736671341246623513351805244292819865988186203724997143201074445745737992455287996929074214868006733115375069992074810678770299326880240638392177298713772768379524551142874742607978304399345487118383112450295929611278065220671020345023448096044348448820576179048889539825009420277877163248954271074779622534219464724748921899961400648735028010704899812427955510806683864653758891544976118910780691954568830801499263931901872997347793920011356714827798667085106823110187774279634312576525854836099978712561567810065588727289945241025307072474018432335179351798183808543797550308824414798257589828168985463077902374212393647883623648211761748212802228997807017917550968557489593357466508947756783488691670081558958423313649409874988066030414502066294123909920128040055028239974547873292344453001792635260472465407468206462285697160449073495150702734898790238127252833348997499104944775969054364073613803185185209693588161739124464619388028208116335454577568892365278113721241726642664908614259095218245040908822978442276485167793592001360221284687769502799050801571263534180709739500994908109435045276234946750021368460347777282668651201037342136995647284773032786552056701285955322701023094895903393707046848450287954411092981729701970897263375612745644382551441283343119856191209669984275739322091996823714586966777882044333522864790711027437563303636776108279329752337051097349380913992328580011605149971070304086598801281102339365823543177543379216998675525960149195796183067138283338845750795679312199366219052616443710299036151117443700921104544007892921516708648626663242536564917873458306352895066421583334562180594427035157476429697673538783433391321995307411129761897543662429306171938768906061718259309396263300520184747709689911871532584557568560550112762832105161572295384149145964644476389507777427202849557804214814424019668938829306140046368813338642850955823201661786022826859169732160887904363692188275599112128074714071051119448767836062071991266237147075661570088229754853700172720275998010146129598366403910807512363022480115580818081537471747898744575442549877690572861192369585159983130163628273679260825527935656245050785011742423818388760783751203190378379681334421263496170426643572296036795274752389503315311846869384935415246050502025480952914746006962675002265015689517566900558596914814717)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3477198975970777138,30993433484724132335349618262874168,2446464531097345688535568324669,85080409585238428742427960376222750784,23204007592449161826801109162465345,23204037341696174111842369117296706,3070237594866759871129879517391,25475914766626949163754738743679185,60064508428173338614032,4100212171067032228439365916945,25151406184192814905302504451316021,20041308556360812868133967560153477,2505889280203440895351949498759,20041437427869123558122467543914889,3070233965875691740596769233291,6057152787069393266825749328107261423696857537648910047735,36601673306234560223737,19311131982071885530319834742987260,93547479530516701859788999249923973735639375419903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 100108762992102616496850498065629332910488333778587429587151092128036043006452555915724419981608035470599331219217043408794237195828025563827897829761383467065813140386483033428004550990550727239949698979474447504870495125120265567884724648651300642123682526466409488738637185461669341466897586463376161730109862856710355879210482838790719979417747521964355138087900200299143050153447995670072271514141012926204068841951982341665871828007016043979566367641219551242148120051748232286029722397024765682301553213821931147793422074857114381034970766261947534553500332437561927685312162543051798616234434073905761730950444112836039226311362538390825791346246025152261746561097888199511250894767523989285861977933553730959647493822971248579326628030405341592674780580624373165559167052754239833299744328108187979265169839201149498656796075771701134194638943430537870569481939862727927174935902897800875997811897475762138361961494929459446990885734030117570181921295953987334776729020586845134019237385961325387875659883031321048827339386728782818866162083174301899083156545054016809261525730131521627018771748742467859775393009050146247433487109416131975228768684739249278976594410355915393123191531875823861351407525715992431639796971023311755205806723811147176793952664559118246681251640636464968736660824948706204709063768228285251066057070151501504639921824757992316036965563911138265141087319108107890729682166672934866282996122317171230693482637494199294367694199044730491080760459371762576952723708092141260462985221064847405524269754762863924281860205427009340640965729227738179414248867987712065434816583329835437279511328625755762675112949513162724480080461654701227915402155142822967042085406541949199027529423347078537998349190459339084491536506910563106095871087171600931705514989497090045716507312001236919601005084808906046072996346758846058213313787863189310107976101861254196868287387175432952116501643271458142896424999996982974728913920118730772757491118890534268127852499471441730995638898718564797158916969000895245201298236410912500658736675455132503215818740103371679672816898542180243291402547951056004954344550363071691922251936464916346339704309899362169903194135525405487780268653269034497819890309353119992011886356823669676729347785062043202345853097408398574551960862144582767774158765118733608245879319142368336405909320885552527347971592122707324048064857495907573471850428370725122044932544634341802431339005825742720932088920907446481096694227564423934527741451660238916756399171171323119912958195133645824797855981301554253506548525058621740577406200645839478982131125727089211402303977992303413100662268942403959856990956500626137731869680309593845357696006488563299713625625113675102931592617925703112643623781697219965682546256186224471165644422381795184597795628)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1709746774412153686617185782105441393613332,30505942512520507714423794463152662,3119751561396466806824578521627,3437799688704321234691350214713889761289292383449334991213414669261418,230706831768500629951213903547298489048650201166649586806987796614485174557312,1125519960302901315495755351495924477449901168597408399,3329954960299301857737042273179677503754091521977624512584944442055312,3477194561013029522,3477194560209853076,5709682305685905000865890118023479454730721943,18554916987880809282425836801972385876824103580,3733781919733707576651456387741,921985396192463806251208749225414397803166146776439457,696982703330828670541331277584759812528804,3545662180540912968527198100133,268409573888073368427502247,268409573888082166668008104,1911609140029440985001831635626,472702687369727457498831533,114741705684033830130734413679283952974391093238452,3405128177592965813,302259497341767512012462774,305886274782583806887566009,229723504920526464594123453,110337497790,102821305023,3793203032468739777818263034560,36601799413621734382274,115708041923,3179184781248341435964895009477,63079919986804681733871673931985397869485385559955565582326482,2232416505401050035355406680532455640767192,2436495720376259463441191377625,297423793991242605182687962,297422907880871151198378719,305894538869810857854868216,2535607095586705483859917183737,50825472802477636857281376255003376673730430084014942186281722,866424290089723,873021359856380,2684468656881670910,2684468666815912704,2232337407897719323949993558984027379047175,3109852876785516261938224765705,245917078204851665446804386282645035786,383170293290869440673397396374247520719503084033055529,253892933046530587659531738717314325290,2505862676308218966950254975788,107114896173,10973213581825627339207550286550650432956930866,33208048929988852325172,309517775130387494726540085,37339615137756255918905,3441152579250166586,166173459246060642724182800826098096956,27893711090961402862399,1393966072005861603025018141508533948980037,308313424643772492255566664,101210692425,4268572015819476077871829359434,3179184781248341435960600042315,1393966072005861603025017943288547356842829,297422907880734811756534608,25475914766627096899854511486966609,4594091676042730328,25477232090789476877842319741459296,37635375470912281025378,163513786309909755584467315408288717671,11419370049242648361624268570009117486297684846,30507269711186178832010646824688498,374784861645812063100148595,4594091650541493109,25477232093217513443796211951639416,57112416776864827710330,2535573237251068084749592992635,101210299260,3134643893879937917,3350816675993721726,3733781910583005487027845077887,3855347388884228992,86178110338,696941492394576847197334737096691457792900,24502240312974299003035039470787461,27747505077725803496247984981842822,20771693327046291377819240342887310,297427483448143740028951440,102284434321,4594091650541362067,25151356629111296455078831629245332,25152713539559085437913798896753562,20771693327046290999479480192474011,2846488287203335068,170161873994442465294372205366151093151,393664624466848,116243078049,298632423996159799636761509,208707051418449154710689428108804529063,5841918321912274603036713589152680,25477232093217512236695176133122990,9367181509603309132287339497766227332822846697238322682802,149812393067934484545755346517851862398563823557573,939944328311675563910648229450047211933729727422831561,3783299521305122741461758974923,3050387024349290319090063154124,18287661981695822283105577121369513093571714005,25476618072538994457226647624915931,3477198938120854492,2436525944407211570102243269598,295012731510465797989473247,36749823792141086235617,30993433484731068329155527873436648,3477198975971040233,1881891328335399011481569401836,1881891329073827319744087923694,3070293210325411401241468673007,2505820363165887938671947783155,1049894059179024959331641760756,302259497341767508787403765,34388316188174704974838,297430878405763610013015031,2416739461273719753917286456314,39109007160439287979003,8600633083084024581014113005083644,5709682303026799843446604505635451901894958079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1899792210139713962895673212740951356902999841162293415023471896879438811834369122892315131966171451224482442729407972977138413749547246956107658343315890070208215855253318614785521607109857258233441586605602927576436524227922316758944407994516250294475674865824440314586073311151651901505206821465530560600523850994842462805554892821785262234968267596119580835997070685887906895812919928141156625493756105536807629928833698733729785372161853969891157242689746373555858468316021419848541839110318761611486581316770947703591458223037224585956353663217662080086860614468805999624915329956440288741467967170288497565077023214316689156445057247899160187675936781381601126402074758430173453157798353230470071349446108356524839488612988420565350362215753711692806064571593875966604143453623853556468492390266204823224725340629758065631257879856543404588395175657063739496306030869707447200276348116098273684662619851224193513109186721409541385244887020843621923961710159772024712592851879502257361208207896833212317476923106877364456129726134833614084012780288263169032040084891148404713914207969645132259129653170112842136279667822019820759970285568442366836944530520902204431437465592273654561336167536665683183560329838463481079245578286685402255450931265947977128726345919642005410898410768364890013762400779042099902373669021562302031431218751425331836990904688686637807066279764150797538487761410926312968326351475250376330632582712094908805692522218756170856952414690116468789736920643203449255894436541520612329830202700847953999212376735364730866954538990050895265495457326262474003680305806440619208648297317464270921527215607497079438386239878737567815338631394561882786946911537907349172590631982740842871318315245299003678241430804622380411447719250791490385031324498743166187261796392560384259504200694228898704411893992479229372252356552658659840498423096144195976411291193698609206699054514657654645067910140997835719357593081397733646184193601255184439777561382381791800959423743700119905116054694880666095453466575728261256264568231497494415622062680753706083869114627092736181466188720463798015254326534008799122810035254732131123299084476502893990113597028801515131870511218718674331041036412119969359551285441855853881959399800008972560514163942630144279029928214669837919766751194268681477177208800376083369115812234306812622471131619448534373944298993803421213918415841931133359961116421808722389512638046303274025684229016886516035148364072301881019633230427440008512192853644681858070241376560832762412452933868770214034677186670875554268192996264719066515215578009282900473971918320012724805175407859336000478328651707432708277932596904465468746654092303944825543885903612374203224423004999513131716867588475018179021169549216073331128874018633282569023920885970930036069277835536713871712519155756036924056275739988364621791531941208540259310563720245971671642407395269470012880911508034142641419865419685232022870497929371864850714778402887595666853213822411631521044654302478460768663623490904634677075350476810863979253014024774477139723240098282269358276992819311366358320382789290139324155819557297128371297329566625557672660691454665655423545169360938620724)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [696982703006201152764478089066827624717312,297422907880871151735381000,3179184782133857213492353768457,696982703330798934585419080196373282266124,393664624532493,2436495720818999346603846376463,3441161381785050128,6277865082452712311009648246244630455131629139576640248857,138255939232545334245889767746384043035,61873392569053578320676551531716297163178808853264000042834972,170161874024157863711621393336489614370,102284041251,115170384932,26566410312165588835365,2991152077334816495582800190502,308310620360366529175755815,3070196483567473486485089393704,39699302970797993630761,28558900523671824005096054492929066,3773395996563116707419159272492,115168156717,3109854085711353904159242656814,23205196053572945155724280219900975,163513705120849009428325977455107611698,642515589602803595958675721652855070465078,3387117599499919468162947456055,4594091680337697848,2436495720376259463441191377977,111947717690,47857481859109981452440282353535556667,921985396192463806251207996538528289527985093959654483,14005918903577455218296457596034950816995384405,1388480343035991466508737271181790590442612,4575940928966794361,170161711646019445847478137870106500321,1393964742615557007960996494420223915990246,766340221607830099074268491983114377874826180414151920,3279003203606322418,308312391536045576582012147,307100218765186205999897844,29518267666326742801654,3855428741468232951,20771574454575832301632840857820408,26947356717651407690295621316805550382858366390769140631992820611062603225,421300394028667856910047553572855914895489327596432053282775408103,19311062657428357257337145840868840,516739859269593178401133923793386183763947697667266266569487850997,208704454953063711630667060735558721014,82361092329968778992204462280064626890948036653697672426724863]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29161281238971698035945132769247138313790116091235144506223374724063190212719965826901787491503869186026652736527256058511634417553746496045152462527684945758548278582420936382416517141501044563801226270868877894333839186347601918553323785536601452912171747151470610844666723239174208822852760182336408268850439032629792573310196694058554508747290239475382791334348543983844395732519305418927479741156516450847946417006876770224212830475124957140111124357325443506000104443168510353868014329748459478357693082199567275782885454974173498552370058904250741824888118651379159377645329297219488258417366341122613663129841584389085316654895979192590012363083292577317064501779057517111064401360379702336336483840591839789094524454227292143120390428836279048317092401619366641140537695338741967804529840302955152618702196595496283346625351617835538798303799141320857574153453428065416312766376346689539950836584342733390220162925401178685318241927727801435702847105198885422760869840847629839083105660214217841792424115912368632649594138147409391881886290464270762413577914517249559802507233513021590787669915713568151611270707968906486684187437091571719272657819147502799641205741860911877378921357458732746412579875847452158163543587164790797045053919597834643572692877449153796808003427545591701455175134084788494384009545483606056199761319997886523292995325637881932730981816478499594082899817954821321988235219267010264327031178958102095397466556955255415760123614377525478225332296962248746246747985769386517384736946929796989819705087744488393681804768312478111216432558622087371804854468764230625215347043074923903521540117072151754289095312220912057401874093576787510230200647636094130321554795477407951896949343123656336466889397024562815862728807435999256528682437185173950018818654612835709106128751085416786274175453376043432075115759596662711262266891483061564169204174524187585023558238681070222481226825955038954072806141930262883966922285071083356941214356286181710891229354020200318986888377798609274082929630519873696390524527300721464476769071061004235188714532586787752183915842418610451384728411105123838504531584595566527206167898922840894134814387720971198147009938400907603422560449231425162517068239603314729826265216155100477768476801477152073827605177621236335673955125450464378048633465632164414796829840108849868740294660353656556983758890152194507092257113878119955138141329445480346547078063034518484630206877741604036791795615948836621120017347244154871994911668469188373402771448748508184924958282336142945322119552991338659779663029629029956244114765846701944293445380698117197328818593599566506855910388603988461025154056949825942904543742786846073207567615996012093177390811977398979096002215269541526575415960370392449919730033167347662531096821971842333334244994081524833701942768786135635634830852239861919512237639329690160465190014804552507748216180947414172352363495926887052237282708654643023840098338515337426253974501854992)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10053844278560641966815183577941297965078200855231376301568,4080430517289265216235490582019,2525695109101813856376252472837,20771713137713992640713695520759304,1393956766030518872744609354706095440666121,11419293827322010605523841900147991065182084618,20771574454571847336582508207611406,170161873954822339850827792395515403841,3119751561396466806824579046978,1227286875599762311500907668148751079717304770826772073,4053716906638188138,2525695111463248951900774833773,190100293683600364851111315795809738351,1393966071437904609267349888834054372466316,20771713129250330969517005964517007,20771713129250773691374776335933075,1393966071437904593549247964258858303397530,115708173979,3289472255572558892428540816339892116108547336321705259453428056104803,20771713137713992640713696326033254,904026463938826826590348542637734860861516634381295467,127330231016538106419259218185445138641752175337965851804197136574877820893106002799271811,33207742636835680067508,127330231016534485928524964658651008661340186929317487338115892007409840696493673735430086,26947356717651809449326614718228657607115004115822299973763881435912904685,305892768721132872779898862,11151701217160700645567091172454114123173175282,162181475397772231453370286584762605564,34535439789602837733373,229723652998886617562095615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 143237654092487710675831355735447905806093824735035604164818372136792895706139538291712853018407607180802261432492751417851326831653487660073931751254236663077884476169887954870028314040275685023272638705201099946450225471200554634208727334853203493605026486352156272440663838833674687005484316769792292443679358113252368743147558512760490668409456708608651349939728998554105160666326647716157108320620911848899849007498416574861786085922227640510827431994461695245366472652954317799945072754793715036518996808342340688821519997081015622797669558212757357683618662726466738997450529052821025817574398702271118882324641168390580041798008559644034815124976716298017270986273289917580924824336496349849489300167441385814593181108465556665888020662341917525921688472198805372715652536836348455039457246472977426198649135628133223750966460568055341327121510865187431885650185699805483377864001335820212567097978453746317808117088299995661706827391092088587780047963433442383373094991495511721449792277127862765184483381793089535399358484304870447231625908438105245850660634923878681413586493843089900719777560879054826321949576931110433244364397149782380208875077073538018412864761713232892963870261450383746416983765472532636551573472757217254565268870981931974993222395264408088371685086226678974658539477016096601405769865482140728236972862440685481449143714535165528950065057042550423905585069431431188689863963816942646591098717151589302948473421307689378481302215046638919909735952608796255779542626150185509979713786698267317656533816040498391585844558285896147093557727839183307382051983418200401356946170147802273562491384105487520686102757910253075777700813571437198956733853443610598997241432414164873155011045107929291012063894914669440193529191844765387451566704745539234646371495668325109389806903236208241813515230321941232834684084519936895014882963828632475499689235512510838066130717894722246621241075443817732559441495706662115103874178545954780719093026458106950366399348319511517570757011993756651907950113587129636912968719309051452169837613125464675767072434336375761019586321181187975277870369626873777199794176349196459482821856337688043327919196705716715350322464555700337144166864624282456434446219786873838070469156998204410755141952590050991057558337518973835865039741475232523753233267094401951288285725675390359331348717851124789598157582399934978002524858027217973696580180204250062893655322981135041481271229284755008746319721136571289898442626703212707813791530652799539736728027079457500087725682923396481185327004693050291141600580732259370539832559749622719505832688773531039718792475623283276086400001381172962734513702981427849231688232624328553899986889235661685372731510868919266416040882091827125802489845624239674470955813503103273321033437006822972807444167569300045045435495634715328)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [128285918076720293340186056508516900865,401546906197711382943781785815362637533589152974479440946008072212,27585315141253940307407638193152021,20284846099372637051291845802958870,4522025277860913178,19960169089388443691848181800869918,49016956322978893603118890917890843582133420518002841644605528,1393964742534427373173167217498737822539866,51428270740486842351680002423391612552267563007062326234587251,299847991904976554378928244,2446464523275115526973859963001,3733781910583041524623104548988,49620195670575450573677652625413177982553413781682989936058505,3278886627989823626,3440877671008903317,3793203037191682791817545261206,212686864998865912905658788873795641497,25962752060549764298605005357621456,20203726429768160349068166264692951,696982703006131824495057818981187177652444,30507190393561383028759410719334624,26045060280758015535491015436411107,25963376018602061139228494931075306,5149929095313528188463321588075937926985683509796691454264682839974154,2476109802223038812074905936141,36454063190685164282211,763344873689594163498636123627167514817014491595579780,25151356648453666738968736727507333,206051029296172733480382612589713793427,92816371867251659007390195036301124967016413700599,3437799688703585558993617190446218370131879311562623218363741189874175]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 119551187565146105846549796160977638210077085315649648236310051531420560703263549874182116233110723688831102670092266033609575161735986255338662807493628099008732233576139573004440889777800542372000587547044146385379514784431601878549484063562062798948293022808602443711529795420878562207073268912863819070158180210886018249917054469810992765231231778407093762374537941523353898148597692576254253526970166524214544044543249531447279858951779809769395355085960023231045931636562579632777869736761203418126063060950231293453857740168928402195522095879768943539595614265121497899163554476764707135674413818971592531022719821118067188599473373161663303683267582460980317657519383861797562398729426027900446144791820950754106606761307301844904710223464604770303556202215947667501092418359496232962629036146521871377665098435167608360212194165133423421285592194966763427980611209138772132001944523481986865194232148471394379651855772104761415190112357559313189621410080778995718781910578875895331996025585937804335546618864455794806488565573757270575846055313360602139973432654340549902751931888930632002234742518344225110948455840286306254350192947216282373436434859430326432187828323079387321862182084713737858022733723611774436604469904379718455735673334314799219559700208207656486870359752999062497855053945105228617527974207135290918485415857816518184441391618139363936173513508559276378694971990769583720454037693106761097118175244862582190520322035048213693611272480154983845504590170172757431248776153443195650513564098615299648887449553526429517285172489604305538147364735078245419682104734462328733428834505441366262258480781069646338615763093690664927893782946482098461289250045519325013725240850699680342497272535299307899901939984755057567303928750113980727330725506751224537542800531192456924833839542537781891738929793252943184790343689833715295556001992481739219932216878570607526045933289204988356803705369399481860463941362277940221133429998935652614559431858361532218727790078888838821191279798807400315791702715306744395060112662470293041556283168186262153626196646492534361937531502944459705720169329232348839868464369300046001582122784726079758340312884156361756871866804075765365443150853392753305258946998680520132064782545102524628161823581973691824696239185890562603896619560578752138088513816873489480303200211125076531620533177683375786844305804266674761942956091309175867812450372505287761023272877214926529726687284582072251168760383720477292311708290720440686921547249873715693258644576582449639657281555705707329732686727754400507502122069921064085359485664865148400776589129922584131017845016413494868504352036748330853551028239909629102102484963156480454563892149836005866366723521141889371864675387694143968240639881092963895581713432229751465074358168809297876195723848787735289565899261464725184091476941436409412665199396770887224648169157566380)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3070399609965988300788579672597,3783443396465443939236560544296,2446464524012985289922242028078,3050464403865959057973161632316,298632719882923624488346274,2476109802223759500195002753699,1687964715001827585640003143300299516519084,25135168743536217412181098763949755922553101565362159897691994326463038430047072330444,49620195631672469641836561760103296865932034658138465435034318,6057152789262002627302086837435498291563492716038555870038,113277929338022908812024056171721091163050648085337,1388518230091056512478610488508904948212577,739379898182974754279513786796353710925935678638171037,4659352216733573243840550605932368407233989408187833295811,696978715322273208258412699375977609831364,8430699930191354468898913707746744608578511818,383169562540061668909003976271445498949475916745974740,6253321185534838643787022582714085789187812514978327340025,25962752060549764298616001279206394,1029098958465320573541146370605619597976575]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 68745004740912149424092576286025602251421463722994278700898546550562564675286518816166585073016697807015071168843168059813293101995801503164362155561717993021104026420012822518205887249917560179070054065247574147362228684028210291274907859509177489508531214963137794855917752129785542225620750203788193908560452916922388636960305452292501393723870572020780890892536618546578982664762283459779223621619481191071383301083703369595202511938983721953802931169808281921630783976919733145268090313442783865438562123870067474840479574459804241170584606611111495238585924467243610294820343279506811985659351027222647702529144395762149766391284109781198782007242836359683719858661883073547333491996914084529253286355249402372758626901791311988457419757192425164379024388226451904569267615769271490105139021183750732767879062533733588409537973603173635680619612534115479058170387302387577821861323849214416629970025306112112645964845796164911836398254180459460621081560701167380816645360947054641191230489458629738373398267110388462463629619674311264371400750892332615589914346861674611761801463759976584418635771863053322454973274022980637512103774102795288120678596720228127486564548492338519236368987015295323455733436071783401890338070298979401553366652615729692518752246209036221781497618726739162499268231520650457726090631523354203647185635699640231803629683909347046454381563197119609459837179168401918095203443447805218345078586041638516043792350059991789895027242290537486388765279409793794362677285900638228562924079447173948406020196599542974480667628887745987413785327738160557367348237454088131978412387607765235076450455864209859812103622225985138026086367998918005663098361545197441034303626683419693464946183032628705542770000631317693443879017549358200994571726047972177202938962523139326018489894708295775312877371538151264828740057443699201480119592090254198549110801990404265640325404055774671571259754437487167769389858684025342142440588573669019384922712326515636893373913496905562135151610382614445938384176095092723590269788627961636640299123916168605551949736018541118527385190298014496176179612483656598702607167254050254343697910653061259911618412211050646150924172636504672403397256583906139162211231096232665717234229170028764676527829541979663316715265274001267391001430112712669287924492311893925066597846431033925519729619534413261605078920523430928524690555534014260105464134520908255696160821618816026233571926765089026140929562925252559996643200422405215505472344506819235487803417740186416609143513592447383126696632941799949498056662165224453381915846290451271694118658083375918547508673844850794235632961435902452236124691610615685289093108646281285674103527065868612325312093404687880195199028808333536548237544408653332804858922847840111014981354204589716)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [125622350026499861663170639254025839617,3329922049806420919560123485689659365516255562139029855209796735509563,57850286539813209777212,696981374102832854185859927442766586455104,2416744297419774144179768566849,92450996169336223827591486604006211478171939677285,696981374102832860230489025515912459887719,3783403489073273679131273274472,3477194576313590889,401546906197831121581568022071801963801197989703622093672381588588,30831174205483708178605316191986933,28162455049867004954335050998269463725381273094997255030950904434269267295,2816287079746086723948912276026636532353136508151075921916977503220420422325413218,23071023757279942442589489364278443190937549957253358809556878084765668439728579323271,1830662100072400937932165399594861408632721325992726198408129766060648001541416336,36454639629449380996497,30587141486454842164229919065679253,11017787827698395048163269214509322702680925631,49620195649634325790587417150472547948211908055046277078885861,5709682305686148469074583907332776355587433958,2446390768911096703298257462767,577748045776644948089121682169250011581248559001806335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 208143748438609005031267393988511560119680808633813003442562543259981248307650043196051286385809339410358785514829325571592784140675901076441914922564867096519905692308145249277197910100435991412859960663659035546650293140886874541104351228204126696770902938236334792221449058645502518979668973276814271583141054130553408306824932691947386626765480824562923365516343430558550775433106978604627886533866722155189038200246848672582302153627504309456120950423985693325698462172733201531351840713347708303405694449488700637106905676457641915594877408298105710320275366239959406645112694538565071852440399151945862672638242386519807365228142990982293817153045080111998235525678448315574403728623704186303935646731642535126191322967240336924903984722287331513175561523725872196060777747568854997807682704837181330505334144379611726227902676268586355582453287778777236457961927157365910300626040196133046388638437396244250162737630806528238787235847707913306676932889242300129761095096143314687995466057866709956362642799786158504439782456712319975707622467857029523625195334164101421232976096677865597248506061073239335867861493933716967396517575917950755534084302256503214981448589729923085463373023500798363811930612320623740094472886413471177122394598503676108021822159407756015061381527132981909686595928107451738002076623837213883363175319993523039715752810321608784907738934688030087799753532572424214171106132240047519969751462812025728866106459143737330455163605400340667188829240749119887916196800978619617335565657468118250214107469204225104001210620810066516013005057169039804519549926493017660069815629900237966604755116150087556136925136014730163284024326270417592121849289039961667830686190361751602731614013499578775367542267456091891564690477935952032481852863279157483708843123697920979783996506517049562138130019203416722352872876335566673484811848042344511740046069984191702550192801790474995549351167387142163258597479211005612252392592438876736847128057847900402759627883657638197657905499208786843285996656486254943570301560430852689925737985079004882874326132680554607927780476627116274627053643897849681773127525379672570211482870624892761354622605130278316858482126394577373039429280336430892997875720858192901121497560031086208279752626370497683284219408316470093520212469952919745148944228968706924363533979115309124894835570618675836236270608385255475857451052628143443697152984216727754790663396406006137268615717200271877287099124321688047361267573499315723590195112128991827136174153636872459924464347553279592319637645656724798547528267188811801853170996858378297999998370790831960467032891904879095267337561197579590286255384027550312445953102355386309788595861178931613967671241019730056527333014597296356397847860788257259347550261646631689040953964)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2416750342048872217323494319625,309520579395704286870808075,223469494556851246862402541387189102348608090928724152814402866627062889621042,16816106801233380054107985592297706166676268657,8430699930191922445722685432637479895910229623,5841967860068536845107952072795771,3114405127674331008090423922740340088298338960077605185168,90258609897975652163217431152712020502713782412983,6057152789262002659983815569799224858649396907151387961193,4558164037853521770,168167382904216097907103506284344420208,164179455448717945135124649621332862835,25962752060549764298607202233395061,27747505077726246326192145067976566,305885831952626452661905271,20609374604912247876558289133938553,3188933404174854010,25963187852925015581056733406996347,2446402867024847078016340043647,2446402867024630861236579051394,298633162604781393517586307,298632719882923621803992966,2416750342048872217325642098567,223469494556859478603548645153485991275075429966714341182972771892285424969622,2565253571358393237405417875353,38872361070713936705207913507909768136058534299449815845155493769277843371,46408074408124424391568101048736890941339315447750,272502124987514570634266953187492833228,5068996585708135869797197352407351160606380290694996587367729262929874,2416739461273719685723133978580,628657069383164924878578850292094674254980077682243969675523205119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 77632957267742100616889400439634143004518927158644795864150607078246662151810304904174269972719248233184829909128963539561917672878933150823294776003467810424661668569105582848700109386431139372337690547154255807728951189594582028255844463147379688865422663415841596944539190565185835352890042579002323736256477192887497464704777984098206336273517249049407719175322596803795166397110257559575583981670283182563543234824240288759820698090542663203464564826162984944923498201079318549620819405153501512660964461979202205090294461464133808130730492105275366893239889695327274693216175353896425501077494919022978595150988076580219752726153815092632644331187186351225698089601450823487545833862433182930788901286718839320774543669853558468063742950870044284770119408107213635595314348170345477015171480894055057955465689074380845078452287591444913379369680772950082991317060325075074895419606581338797875536691510292453641123166316858105345688639065864703145798209868989619766496998457775155781763249290511325853531733837730023958555636936083400299226949256337078117538713804109148332099505953881912796617597837660557285209292186209169184645796905422054280267114324018707356521455694221868174549617401559603304083309561648989462030443975431952855224705271644123640295667300311505990871418884424804265208680536701801131314847191199535955822641606820698574738200363416146467309414304622581778281096655839150105118210552038137089869895645163554233341407595675956379105817086728946052533075645914623161808382474195797297159942999647826414345092438608180890207377692969316341457019369158092803447534216658022416822217531443983985412059445837567710409708261872189261343876702142123382678175560667666161075788955603724097821171581678408020998896607624787243146704494590280753685695443302453188824260499991492227127744810563041119756889740140078876120652124302865960093869722996642496162143547519997712879553589476574081185574316480570967367232364536994707575235342011381540704856528610490307480594430045742835736026202070057595590795187059699932552255757516423950061685587886653185691200248367169155200643921218958116878084720376387612216314057457770749299782195348002569343579172320576524652937881701508913205174631413385525930275578395471051758704727673411428370699944661455132159482938025808556196889894536582215998555486767855129981345055977810142088126587048112801927587925600014641274285279327160413486955095344363416225375704597931259807788157572991285185539970566185343689649764368385068986681866746956352547361975578612933766189920283451168717587295321524186509926585671389538450504907807346907374867788022655900737295621737261879074526522749573817223503005816785840400976303143855595954158325667640219292609220098609471081948019191582173520916316939207426103194166361219702112508981016457611198784760976381)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [76740364914937124618967143480277184921618638768307143212738560,3329954960299449028192604976564200871266919766943198616221943067486612,1029138175072186824816761927208580103973270,3437799688704321234689157783851931818667041341623877952845318953281999,93181881064726010073611766569117683844752595724756,30830530399284500837729454212950485,8511579763379791017898561247148823355619208921734640048190477984254195954891311202940687362206204,421298786869929264758200309371301990035371256765593262676700473855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 81070355196982093148595070447585804214122258478465222986761927991444093017622459521354415430146558686021067489901167644323705150552504131913640372528312780940861405715329395425799072633792362650898029531758786750746812551811303066883800858910332120854315365428823539462301684032639031753588781029579378660440782831638597223779521327159053652014241960025645857048084826528535522302401984821695181684369509224006862457089576455735850054855986404563010695781034656288371210308189992572816121801974836279150551036185902050938448068640992797101184213811461446039047934096840869290068708758112040113782782798921388935876796097548465635648784854144224959982840118544440633492896076371313706323222691135228884287004413132208530503566859988060978388599327411526218629444846702307746102205535447121884466927412484628692817107883698639365549594667073855903234142946456011644011299803533941122141134276783547726667587319678264804095401825348332256214947988072110127240876719406385139784866490598978126827124507391682355925020933692897290853355082633379224859910129588341433630679408788990821907052422552897477397598400700159998314436842263750632679101553143403675837608696749240563003313744095521439810626667142151278896456852749670670125849804039580824668026899668811477248200005740653788876222333112583827543128840045207661814806273141962124107651949333636809536710366187656001380432174909827807675642180120198587133760776206157123051893578455018842379314149838464214477588377640068879875555169389782871790670254948144869866666490356486776906854244368595901627101101647367654002565952661986269779025743505816424614466576931359225456710218166394193258585778248223914207876848180811165253986895185117462588335338185749182290448113958167535984144355227503582826906772254382947495357463525112804468503601458236487358319938029706082103282550297593550006932527690499690217303283434207657452373516910689829450953207816160788806308290369401894737842160326260093525268627185687504420548730501686176216506081944443486599819090882130012171060883131563726128721034596922284608470601643864174962763396430241683601363984645932958279670379811309292012415687173628775895458229150367085313949434726222899217921969423748302333471462966553634806874930870544391513161941092302989077321633221643482247533648496297280870236788144038797349970781879752509021582958470573175983092591782058354814739958814929205012519206368616100708652519954847054504733421540136169674163317337335859105792806761370627031924867040709092209402964217700079575497643484401389234154560506903946716681757224080433395629350536618976003615948914749236670996309442338882381908890892621259757641645075423179949944501807509035461762370705792569676733540664031012390541446993976297586807940819161578301513640184460)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6057152789262002659983812730242041873387441853472569207388,93547122685928412636895042010002187753076885564109,1233270264150701024643830110311480784444346035626126116,305894687524834084006570789,298640689831139785914067750,406488642001551884459376548954516934741342241609165807648545352505,208702750844343544993996754340237454139,49620195649634325790587393886142876362312898905567260566268815,302259202175821545871092624,49620195649634325790587422464707233190183160035551128325106639,2297538519962910168451314287710650398732823469305084934850162002225470900676766675,51227207313544577035560025506104800005732416825618705127746540,1383072383479311506881892242318220659239919,2476113429001218344082526874608,30992789678530975436446940519181297,568963524376267919930168457602829333153434297491932972152672368083490332332635088116317036888882083179516,1830662100072400937932165399594861408632721325992726198408129766114695597263858687]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 533980451263832769430180507900598878839423988585430611271956535498696079168012675511590714990489737241791584096917282225871368088101507131595343300308058276011469387284766662970177953501923957846402212805666659854788688811948408014220899508829182662742279882382163424806237724894659184048598460317749204570085601424506727301360690993866843808959114023646351961002726235078809128737632823885956387531262247880672079751864115136928332567143782490734316366426639853086599526209651781114656933839607262776044797943039210141469079253842146165817601925653675842032129458033263199780224211705757837298460656323679944567542314299151641236038157169898290784662217257103595110701136472306095012090561928584385155035747784798155219162192591355137272492640916052226848668447852579161819070418410724811129052096750611402280770549593049484794391272732465622440034484297426757437929708057970714637050875819587657188132922723240538755609919023026473575468635708431912403353651420634785522599908503881394352913057322151620022874406640112687539105224661211867323574534562049089015032373369208989070447038907468287675455929821236849452367124333716717493020489511765986605300763900011743606580429515091619846854681188101108049816064876210637798848386589495776985997919234203474849839550347381771073852030235878163861230271597739884235573552293901625932052556709102928852674407611922704298794063313838442275282308150933610353355752945664328374385800028524707473831807548724874295586233624882207640387775540173238979495501095180870884667357650655920506139646509204178802560818817449949107858590778111206457041701338451702417841410258019571579724993689788015702630462057241155917030566236343389509401006914670889491014940676399515406087515258683605171667796976039214784156423798657226090204630525762765365108702031477708148391669374378495010716699486685818980312993609739819788849030950346156101970768689466793168050078673065886304402296404216492819503677467828564136469954457475284798992179112309934984117512786776696119123118781100773196979587790105919224396207154011532242635491358128322463207706393976826162417599905984027335341098834983178300632470050573313269219272847804638090686904563881026085152035446677722805560397669410529092632756164128236362691873126327244779890530935619511702478158552616554681213839766923746167190805668449733347665319817843895215618796486694045401175665706864257352734212260219202933298928553146260733937444443364442991262623338822839355596419921551363611374698920907221370582695666910873951285119738409215399059638523778179784654262708844562844921894159666815867873321590213607788108377879382046973346039399432399423970945414598499329284762707988200546023661073307451660267282920789290442913009571132312641289188399969321469422391404416950362490017789)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [739398533845459309080055264922124252122490460628233313,20041437374668122506916277362240741,3114405127674331008090423922700724794130872431336231972135,2753283836166603112553646894380,298632719882923628784168352,739398533845459305090992073714328319822240866699750870,406488642761804394682589219574236718612427961001124871508304244216,298632424716995254828838393,618759333748423106175791293113678316419789919393626885059830001151]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 59834847833161092979289239708670226058852776882080822281866909223341550800223317975574928300724304371125246543124975127858436295824158263354175724496497321924256114303522081988899866686825769377503863550636439390354154132414715190647439726605390646417525221825152450816678729828987050335127193869602931601270502896230994684315057583038145798482618931991793960602453058668776867157441923570647046797627284211340819715189051770396274898018259304013992797994640320269427879995368782525562686510906000476840637708569607609728896566100436127550115164811268155444585888535055565567602506270492762438589523665180931157975478022868457395413106822032083168301935848138366783015573240728589202317196111364265730084402392099814767101685475552539739247026292635339747462722109418538724316556440299566488581494455392665863164100519609080558791008943961069572447341918589361026323641859136782591181638879208225382956832332793513966472201603053007413503230819435078763047470680412069952613652574317044637380879864616226664531741725998869192223473780717193427650131687631802064481178649952990378439076965806135546489181171103917097451858020373575495729676324494652119895318062264658346806773044725014413818679930911950221733446756936912778336539249477441925098795047556256038375032615589581297092000873107515986282807706775378199260571601427378398907413802136323370442580264359213398334884394258656601550835373215812775427660458764985822559305848939080727881148094683689286426127440930922388056634105960201574216952046323545773352783273716840656904490572433534915701779886203329806702468483191390442055836810123400817685592564934269726122420960859704096003275973401904916518351016178274931005027567779677340632992904072310542957115535076819054071272855847270054087640737319625666238586381488330730348091164693148820392446556753506977072751983541983432124862928834294881758430937717463615637044219365654972621991974429177672885611935996191419533909347433065736037273012245265230793557490917863617883153244921642973722827924989590643662029181775832711342622031525437320072504211257743872426467645053772171895046048862882014741896868649367053088938591069579675903804642830056282369150393229774912641745000520013804165467257442467565313159146323409513198831166806425776228330622512718767108769756062563815651267039457247304582050574556585116281807814473994746818997229972253753141777077508107219302533683375269170938888295539894199209680514874365098036406146013790459519590944927116880344713749397866065047949316075335316525694859917753200635168130396920412157007879912380061730047500472097036926457610033770981192187860838280535772533311309183504791786779813831367922457034401988611739996955529033135744944402718194311075242385765606531945356879971561360746236701872705992961596)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2080011867345974157466462842796447872036365,302259202175759942882897539,302259201455140027139862148,85080896432399607639446655659763576454,20690504260255800439366060631797388,37635807732898591452859,739398533845459305090586425522255286413761921674030827,6057152791819898145144313866733040989956833105492929588977,6057152789262002649094779909458832442428091165123810340601,249905248999749881418699834699969441530,739398533845459305087422349785612335655751034839412585,168167382904219727045763605998756966253,49620195649634325522831449521265483912145126561467424331181992,1012765404853105649166312539454739117256618,242366093081612226563100362540986600533257819969297085536789065987331426921896712100920267566103983824566505747439022515011104759,16816106760021956965041500454312758503595061247]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 578553507410548941030441981755714730464178746745530043322315700614902803113378072584962434985821497802242428941385385015495088767620176577838137872166992640374726024736652652523739033665374559660340014744239013966781364356317620801327246108505916721670975293047777752740654472769664926152988074573965235981901652437068053926682577598903904349890178426926322370726791785134006775233391399957360879975789979380463633802563838571864882519703543959305004943904262104763185163254449740499939928770576859858361952161247321800163012472547599092540615648704036068185031041085290578522628858778000263473850626989080706867195275620995767497845324186169887506859372501695851396763004154520444463288287934931000949398387713523403940431198908529173084292477530453820189305243134888450217537461215023057880071896762929270954125220774656368941050536998275471391472347613413741768072339250965410828635905763742966037389657812753647662460095999706161645976999564189825011696543854059191669806931660496489018007322696265814188196677997905974139282930493182661131630094396550558758840312725794550033425130662253993208687320408734999566186099174832328528164898256324408298074352713223796558059467259507162633020854629086716088752562814540801074722964873109751622914571838281600561650635084358533316482151212415347303251033396970083281019018936403619954961344265899198092972270799770887712343075130687538329304371766934622850764676824213988081495605045601606965251723198492755203062392733339527042754626004387418639220268761334481927046673485107925957789254195448645859020896210646230731309795557423573655570860785170054620095648705645531500671075827488316221161096138888428661826042699219594644918292140912603108464488779226965875611975424797416460412653851629379017836638494525475064920738403202385629902649821117980835611429589481869963397573196685708627967006318250665956380582253500940003709748486758360915514226809020263716427913881778544694749231269338292291600819223873406501527450010543946072357924604552418347367474943334474719658212522565725651119037426749508848679442308434461691048460748044384849907797766458785719134869758464784591112726177223303970737631083684910086759922402386098134227578982026025429778227171232614356967225021362606224816191776042441756955334589623735848921228186717503155257954790668325977654577835504124209704881374662117904565445559131628970237512719863143990797969134812726733323469213515566674871292246588261081875825072287374428113272076722077085333310508867367699699756031384122465804653146859856663258309380298854137450454177554706370767771576683050714761317429065518303958441148577096990537106891807966331704186124700250302724321707036333403218091539441102630285673359554067541203394719821244967520921332692571238010060123136133531505964888)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69064293539572116587848361849604149212712532881538,90258610088557044078054486057813915738760385835182,4070501601268664959395666342063,204711253635235128333522956478534037681,4080430516551395453287108522163,3763604910925408868346533654714,291384330485970442934988998,152007945772857442984475133914417482723233639608633,1245242880389322186357504486359539926188499116819198338,10053910102033458893395727403383364992814758609892006113680,42188461771849475629841406348748643212188407848073631765522164019568718245,1830662099409725414289167780553327813952476621979604423305044673942673135783293379,2535592586705766489045004104133,4053725705953751494,10053910126150867587858478109423440476635765447972141904335,56965455423790133948880,45499641873003695788615661909959015703561628249958748293833653844601385425,24989404407358533336978805289988563,2693854249143674278552602620374,4907263237595190588675001036110683806376184680414055832363521295299033,16771597827093312231742960391860971021061861852,3783299521305176830842949808605,51227207313542384426134191696307598744993354359963784533946852,2446464529769180157029519602149,20041437380712751244714648259801575,25962752021863695313052503131992552,3070273862641348312204681228777,2505892906980899754641226346986,2505892906980683557659922149868,23071564801247860854176948656445711985185139154716061381441059409417456257517447197180,20771574470293639006201277164827133,3723985993964926174641589596670,3109852876785534289530068251135]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 353148012997233191844274736263783606474063043212402208767841331611073172065752823522721634905622490657011448307098799016947467612881572810650884362365975846100996595150090361633246059415068064679120383612147143250133597063485467638440279906989482162980918729799968910904405208075967151479215442812996377714818331574180131924587816403961541480350217595707364218349385876230413667897365313676051003007236116973275218023774875058521385572306003429613835984775270775324155844722940799716714954379421521492821934128250456807808649691749894767171419562415706628831243644592975517313204056142692122289232114280782072775364868843424773190772771945782813660366489746888316884989463270858052411195582437679715365291471504617162135924395472773741236422812450150572649832102428043468091121143212279831014378269307583854366172285480804917985168307241345968555829159963453448034896557927447259827485084595363270316825251740551811141689819455916136389545085989753740150414161767997636897447191458180149491437890319695256568225621385412388313815067393840112378805895485475968675646958995316766968840206885531187052330150196837540471107930159417247940389288042803485019234849878067682717446831418162039487817970754697487733596632290148115455124078490379277493687700485944774922496928297283865437335456135020748671051535124793283200607809507184842075839247955516643287169679030315404062171994000502172389868846177831441707770632868369398234120830520601851416578594530231306259198941103233306881765087056572381627359678321922221630274419100445831016987572663292924852363641830551164977615217937667403767628568206491312057544544351112421030448406700416801167318750291084027580681947295627992828039580350737615840509008224788435856093884430858536920999319904436198546789976890824250591664376879316714319455148640714810996936477278232859921031977417523277484013248786813519560766690586489032691111978857151756147223670172850749473551712408115459170047199184242579712794259850965127347493636467880999542580980606517052964293745793521179044868132234819126533265726874309208168036898395073173950407693933609018424549030848147572880711713355263384560357361076265628360513028610706060550578997237466780914091099771310055754155798177285840728766002487085329177983272352162891918620681488627071153809133370003825692015192982648616777549390947495114474960143983517873223963685127561334845967587252580246870166797993960459542286169381110542994564756102642822296722257170303956657021346062322473554832947001829291053866810418663831059295956819057941843953940965902428562187436845500886201433756320820145805024779328797790344187595573655439661977389215416792951996024293157560931307646657013551269364261743968584568123482172556371582624499003320185493716369218799263306965969264790232623075519032215700910599204536626999378782224811246386563107606022129389399694870069288729)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2505892906980899730442037932571,3038616033928106650171149343189530134152175007292225408537837405306377918995149362,20771415987368700346638795004621366,51227207313542384425927281404944434434436438397068704589197881,41634771763529385087041122633256733458216359231184292383975186242984653392,51227354442103273728805468224668631897180162107708939957088876,3367348040441701879318389076591,302259201454988289433875125,83570145842181679585315450663196524257572748719100260104352456,3109852876785534289526578066122,137392171805815618068635831792293706556071181300547,760353910722894945827624218216425515696742255284597584,78660088657,111948772306,739398533577806791943177206597526506478482131151401944,113022514137,5709671416650406979207696755332937343472120796,82763366432125068583612529321239192726718019471495711966540779,1682711585680925662976737262612944896857577448433707088892503320914524788477156301220572967935]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 54268152048906977144520179440103193921233422217585637895620014498429983202573701388059779229631350060774916085646799469444002561808279152323790706278488722869185799193480493414222414192436950097747490092307197311041116158287205248832192184909706071333006665548630825883441523105614461935086481424288776198400823522991958631102610743454026935485199607451802219725495621842837301162274013438472008935978171501520079065947196752080345791753272953933307146192128740320944076147461746286014264595449146713040521131772196682470418136553737370740976023918160625445384254076127061529155114450200145904998409689592457296073840642262537777071723085809661442589243185329726883720605467894729212006397546984896714365484828060335098299832407700730652855349308118950101246707590093470227130087242929831252469358304475686194717221188144700842095265752169343628367013551288874155403598261776165840264708006511243732243053232271565024246647276141177183739610609839851138154691473075286534695107503113482947096974645349237585476807248030049745192853198853460892427120107114653587260677088016101779112945384261381632905042005635551830264650543940023504923638285229786334838244665093406137067188493490634674861955929776331073279304089399263450962748293995185025530342719310751381426785630452041689087934246438673300956260836516363508263898956281317718668810729305503712797491317224744777672183706962132576549995509744308155550980487621262566265895559231982618915279797844446165292593749364939607621481244661646963875718047292486140873211977848883395830508554167279177298088338438923666091924431417349899579824240230397849933486915737046988599805388960634512062951105950090630381643239254260640145895861893297300989132044243445382688202057556011682159606476633827375395972627578291624494708215002915768995203757597188413429985458845263711864528484732155751339309217539174520349944870556374035008561563853058018427819150943471287406505356840888853659932616569965778483981399777523463229310696293024365767104306027818238804737114876712710308068185891062452137366904501318839713707439087802213226013235396997525362018197559058312927539629157703044786034966152583774612001863412258670565616634530305572942459911467568346894014539109849834713777926861396865329729625262319118897171088798996150181437180829113624723091619613141016322389344931559180365122109642793557663316428596859612187258697155870852826261022241747666570963099560216454679159667456785430834078544856505134001763714159510526318322046870551942622793622393106300803915496122475776420390801146503136056244352754944464973710460236646018048619333101918857651919663445353015027744233076547249465393199656036042201808883597045833207810811307471725837500611462301975006993599655144662793088833563614606810882213563483623843019804697974569817608004706096)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [27278991034771880720394369670053240864760825365477866281644175557085017112,16815458861065705349108223685051515636670182437,3329954960299301845751265828863921004242513100529483731398043726951496,985556774016048415103608289409010223723620,19554471412359263558652876796736628,19554580369218378979874963997865077,696981374102832885623687071989062169441402,2535592580064073812629827597469,3763492480381408725488492262666,416362273197965653940225017289466592282181614281435799873993487636,419654487589710026790990266393057838559689651858732805351623537948,33207742581858219570524,90258610055884617588901739878244569019188366980487,419653282312608058716045340169470833591508449668674095068461577665,51428270746471326047363473196551479732645628886227761761301964,1012763410280301421068990009204427572590035,6394118512648786499894474576851250901110309139945516786707258330083594718455586581241227505650134958515255475851221422966895979712579047443955135994,2582563900405018287081268478001387782174564487848274830308888023040994486192395478919250243842708401781699233214800770559]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 455923693876425199453608034559836343440685056834872414294132449171112039925687527173147955325355202091940363641395284548895914465633209995530347137144878137204458885063407239286950473476291458224875468998983777783527541466065734130261254917808164347607488262396347933188589172355828884877062669432340809727527689551223883175462273020164707583434204585847114472599734152993538965287976417805705870371790865903915019731172505594350068957678648346549073082102980203481107887693693144122900811319274298324343719388073147426586896176483861074392492222045351160026510042164475042537446059329808798466419110812051694809362135668679798934822970274952368788232012730947358593576918728077275746059370221808056477710050525336949385315071744367995618114681109809415261097733914936443822808163659224882167916752859519714570253853082521533449148924365236310995640452846965049972249369217577684897311326508696391317825346455833710974437132925287009111232358273137765445687892309194947625372374075807931561676060523315640536678034830580220978887383909451408029431986597932719932129485391417039022358377977639077029011336527340225912026113442630085792394540731645145534492958615627786188849843489840137352859522616930824765647117638409392195107160302322673926101715838496268359046339871063288701955210318022459485106548655489528376941797712840787183912678192064074994915435046705303017813085117523085058497178208559571104315130561876152263496924006678547327951461214043298108326176851768949108149378958984888010554219166580608377784206606747419778641843843065966030527658698982432043624854167382345077138083028787405105691866606543390622591511336036137496009195948035635794553967877430181749948339682879879377800737851818937649796072334489369733757288969163459685361329599416227606239467044742852637387631006023998951849112006692424264855707640862347768224331078311671007302187968459789590781716769377813789254497918012739786055002999597491821818655256611157780168953044992662640072132834135505373448296140454700369751660244441248497881102053815356443127228023210410671471415355939878655985536330998304263588512810713038289901215307842069632889658834482735010781709405404492294690117019877192845647454825203595175424730878646052253975671809775607930415134728486560709168287084074513612558821778735779157209010771546356086630900285176506916205580299820841568814287411654790462599593538750459256389794610545489637500288245029506372711778814398047005321611697395551224388561656881177264569917294826579568584454318400313341167673013967720718769266731355694088980481634184390011257039065307109356423544928207416774034263476133079368898949980435416154916646734281466051139584963849535484867505204283098354608958385965652217287147256071764523816643166232353887532531989597241639490101413604452903982229428059710179299245)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [116933868942495901367742894009619241693907814627036,374779844185467209630332715,25151356648454109460826506562877228,93181747276580398512901013245835992046407114471268,674706488697326149751216512565694135159227366801978662667519178751]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 47617375928587394076831748774237409617082198544605036887100199532568267804214240484180564961762023092243155647695961115396337365833048716845009635150936446792697273864101369582121489357941523467572315138310549622403072420950800943403938853896422273147323891203005611151741802126795215962126408199282521612319205112435873707730078640363797850373031316669076764677680739937610294222340912253594147316108105967182109214277637291484295357928321730007425291775477076483633427776861639706036934230207701166182208486694221473445354868731842286365070167704827490071087013685831389004482814148257781816613221547658938270824358487632262555710081356738231689878926503291859448636107765211637565305623163500068148058632547468110234892045395127994765827041487067070875261662496169380286953750076449303533944525639348308401344224519745900509659343951829162372007182497218871265915342888758614157373381291028687023581113748865576655729006165847666061946641744939470199401998576365218183598609609193363396736811157002215566114276408529344505469973439730291714971946849304705290406696623239355946370292521512562878626258625574897140480505844919090089471738972698102485875674264817475621037460885867111214301423142655095271921490193899982449131475711312770391496274920357607626769676347861223458655904453099352258788028218390623026387259498228163985554476941563819606816857529210205442455358330511961066080272340532945646498324652799030182428721622164345110578419585611784588158846805983806866450405318508606471291052735320701627382281902120140903646803741038007720895538359491096518049816513540882246604883174847383046646109602947203075779557140617912026492445818337257097802025779492784023987487257964334792222524145889315174460389496546041632822262127131577318528233890335034346515748725298937111366303498681491617989899082786014376158535979697755584681357910237141279162994002979794644119054286938948520810590405948165571599938999482738774066324145413687340159118793786354698413974498336818709044210736521915982877023547172564525272967246624382503397208066537588532895433740309284597782847223633120196343172914435661104544819981306731982345589826891122386113558576815030832657116662345949261343468342073333212098667665229373881981960373208232777805786249929560492380604822216622612933171045264071405946313564823055012732274043313976464539671579243862370083752952394939240071290778801353975444437731760550906332492474896906016120070812259914277386812227967614478474913501191527954344996620749406607075465540668792084113122206667676282985862107142462299068689623299751361242706019172496476013030465419543846099670080703570131639430389487831143195769272354454815211578573596278513334762630544885771991555620676718060778774929967420021017982839499022008617909713794016862270176214679633)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [50825472802486040848600509593636642441034603875276720629004334,757358562983239246267886883171726240277493222950746202,1099418915043443793822948604103,305886716783746862508914891,4152248149014396425179855172228411100976445335962183130931523620878544,6204281347958695905429855581007980293724165836904109881568,739398533577806766020472603744687382961173612448364864,25962128096456822802563098969946434,20771693327046291413852403729578309,628632361092332380572393837033905163612726072597866852583646083408,49620195631672467679147719839614304342668291840836840798992853,678023409761569848980190802671680337179373730761368152819922549221,56520723611974482889583476239013078807364882070279269561206961169680842501229652640148803095679017248680557066751]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 764835096772614083495906883279860676381465846729903083587537096994308237545353039359302114695316193351311427728707955702903592136940954494839116195750225259071823308216805318864162636135796712500631717781253784520668622259489296628552627930030100933500381162311996737864096265536578422988606457874372744709609762723526035775220022587789324953706262534993179479987084934575118723392397944666875212014802143407264531763015702970252245946599969985285617244172835526283333233144641289029826704050128168510798797417774009590242136679324913361686710268978304879662943041944005009658716506639656491300325869661727982289246610066320917446275043920975278311980909916531011488932331008462212312275033670546857274979549957706922826512204081447839209799953719516412293199393566406168368607846050761047642128210718124207935469148905666732816676533667590435197960394294314300457300021589606888186189204746645720954781426963428862733772054939623515534686545471880857291292502549659797391648810796903269071166210150489953930793521742543170899060087487432795341990958212164341701421892166493103626460711139802719676339030947585518541371939917850357045450407560581389767351926301740849799444666400292667685490488347336599034400876088127656095899311438139922137442432790986550062865860013489196891875258479983263975614601529927786905148111927426045130135322392436477240894275175736958202209867143247367091925953316604371110079986133621619529397305243514348144592961274385402912130966451964900610568836139796216726867782630059575439751675061473855471329575015599506291674181387484447872813540268594117989436944787075040591192089933291267569965524532314075664679742585661905135863652981952678523627011662188330777765780334633474890944768144012912929150886341013712513690166047679139754846923869154878424655962647941211199876970370742190883536634966939152812414550720548096547032556151885346747823971717024636111993149216157549241867782210608361362464962576550629280812423534306776532546426328045084853621538395769816519204822388807008938102259292812385825217603853695619726962069472702185650985270759539712770449185143528918350048209316519968114635684159737931763953528281215112959222652297148606297225549270458722296763087964857792036307937500713360388319124745041436451735170743169003992159865678251036307001542687974535611605659556504609514551789371906778120784772253632810446072554485882394421039753519701592943328374240309963747572005909008776386938971280609512048744636148326003110187934983125009588012848884627442118029722340764956700675456821302141158226013862441619765637052418523809930656326884502618921020318601127677100342853661487330017051018590391661165556337626779180469762541376159579674189647468839470719966161470520650224150310517613197694315933122219387123827328982474605262)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [739398533577806766020472643369649415353958184698952525,25475964356764069755843485191027535,2535607095586705494853691030352,2535607094258377719380438399826,6057152787069393266799829219682590727104793853418560994259,2535607091896960290760428534741,223469494866805055043280230524927259728097227501313684522196977915812784978921,8244569160182820964857602780464963705564537462719327102295548249149433259688061612091726973811711]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 75504288127973525977150361159542650169031207899575295195027098611469253500242406106138541680843524490138270330175212552987882281817020786017667697528012884220760122169678619463894500809579142318654646710754953017600713728177739253000009075788882292881612060199120530581413128400173693738287919510887754079920717131656198723244604641839385648599138589420205598422296426170472731984927279015328532938948388279111898608874969493822517400901819301213288158454658884450832281154128613192499950199065895636645534743899523872454196977020574534002448727241121588042775251396934451848762406290737772703284425071480072505469376084724569607580012607645405243227861580932517862992403312301352947373495739769934180429359511345932179407023181369569095038326528942042202007332914497561428192193204324430049386540684825861399858127202603427290538529839711636632991814161940456539381532179327495186675581098859739329730551018268718037776955838871798505781482179270257029244361900464134307773277357957588189036199436102762351190047325788513631097102353622934764136592242336286753335755960258661706774945606555063381706927399896180384557136301454993849025616175149462775956020335573055218497436013897444063897883899292965096413144563191072315156316782823048724821279247538156485103374411584916147752513940896723729860567676654036373398293291298553115771302800312104182834467075753486685161062926233368162298769392520893198418898000637070943298173059367071814605643687215529932257102486131660849147328658298923737521648759195949419614928592034442453967906092798778140637457590391664159180274037413471498306602157382851167848351469252063365523774850353106409174702173072731542987654190819142919055636247401374056699782619785293854873759773021153543766272920987021383326535627873106830916064347546278035344522501513276532238842392064918621656324411323060997671171628259852120769921738419292546113657398295795046402055427507666097968839766558947783993598859906995911686645922262145792317937501352374004755620945251012381460264020433195395506852315555859698335797457020711387523403792204845577972981515419823869614425901318354322008816537277427845590439939109439303807553333448073367999263777155006074113635605932782432593377558018032339553322818475240709417004955623468455974880299521226822243208676270899928191613402720406767298911657276109955651006894919697767158634989794295560651709617883918004249788574758336002914105480607616569583538568946802957902989943191930487552498673824802144198005767462657296702835998508107268658866752781781016031058363582925301920562498408243007535464757783843226036307999726425456010879477911884955970737080022127110433310413738280816016295298203705742704889118487010342675545405916791246276454972687405482615416745353058717418152)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [90258610055884614992733472136802659052877637401756,35569520432581857262750,739398533577806791275967040437327128116612287328861628,739398533577806793934423032007158873924226407889550805,14996783918364470607397726090285589818369011310977401798976098441780929597132313116159]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 130247848011714432056978305580489882208348494090361607048526519005287762417492448589495059090197345479291314047071442647573853640050761650877336015072662108614402351430197859467019673481939800182958983389172909061590015124104613136308612578709171114059182904906380410049430219386811084552547531422348336353123690055045210318157007662542792267738726908536441513092487662129747958986585917499902653755334922093669556318739085509391124739110403016234117507404016960720387557210287182953054652536288809860165926744051690923113671331985162037682102550918540712254792152106118686157387181002231282422249172233390420050592185198135684720233516925464230865037815840393945223894991458193906792622097033599222605689152578535017647492478067520842376397674698280540432966362483797294269170667522398085408930675247544923753604205827942002356442454081408775116887922420676371877944349528734282489569196648064630217742319347540389233138935498987144227123323208327799725880212537570428183689788894574292481175595131468275115679484291036351596765746267022793041735795009441292932894321716615096602009628629308695737270984386430294554514601694256001124392634247162141180369897009742226395858180883516593087438042686611129582968976893342579909222089146002339845213068789339981858695676560030631052028125502386962627089218839350967375076119698185353252268834944910328362192948180225592690280033759100465781010823332409806336370001504256228441118630643432086958838058428261699065288040983818894666318626490038987679145574076591742557306231031060869206040490202561393232304671082932045072313191990387837300363899266516114911732606019179079701101464026008731561849525532189123713035526804910243360345526261952842144368986613298515048968681398171262287616556391485589200551748779265988044319061889893250798225033511864901778579110292360826669775799889528028961497733348915182852516269608111985018059297773806286132542348605303622624726450118673705412380511870642415227200800799285610804029624604548260085641858953677859254432835877266604726053317295068834356750405551365054064675691254722328111702416310755313050652046933314941533610237856560286062698289464499569351468313365114665336847478015479392194132083790007550981956623566532389610720582196080977643608367786972662347317507810202037997365965067029345937646046866831533057396609126306416891786314693648867370357625970469533625053598369792695706068021940854547360320010167976439863181022440276172958211684001124272847098759127434612457979062265781410307010892328759841049674956177558626404404696736236136750745160415395713408459339119048044986910025651084594752896968700103708270971185553715761940175433947915919301202876272031299069149083783920078633607044914093913128410253081242932)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [302267467199971058545212979,120899075936034176599932513,120899075990083970003451490,11017896735337477416105160172949543341414858371,4594091676043067012,2535592586705838553247386484362,2831105750420137349337870557037143697826240258980722368248248160759469212661890705,295012731510395413407612562,295012731618618168333975187,254557546984997085940683361704951365275,3369077396246773462,50423664653801964511786239631686275754518773517418678654516964,30992789678531565876379086517944038,302259497341694941020897000,2232423148458667239527538471885413352718109,229723062631014259792527142,2525689059749898885415436730152,730409567400444122463061064125240246448780064972521261,5983515178338118287055944031747310577106702048072020442926,51428270746472421459902280836857608387330129815993983030968111,51428270746472422173526127189837548916473114540741551222341424,49017054426647156729438757622283649778671664216252244869168945,51428270728511297087924149423593423635663369645932400044064562,51428270746472422173547910579855064886090395764761205612134195,5983527151690326749199067092554016150119998710797776633652,49017446787415274464338095203107553760824681692356336717578038,5983527151690282120478101415435302605255340579299378773815,49017446784420291877182255103154827519990796979359004845063992,748377999994423353413341061316460935560163527190560569,5983527151690326749199063198331372248999277312925529718586,6130712577781683817797499262360202285706487196449766293307,5983515176144482852707793460819527999558314984961884471100,5983515176144482852707792973952562200983422509292672958269,5983515176144482852707793460819527999558314989361004724030,308304569161698425573064513,1556416847421572173646551079329155858091458118059495261777426593789818804779136337855562825551,223675629015303966124064596,49017446769451591750761868754946740763577857859604229867355989,2684468667889663833,1911606726310196729210108231514,309517775202462680950521692,3675253993133490013,218837564517575226173603686,1393956765705594215512980292943359434473325,411425156286624487240003701107928309901404472484328487873483292591,232136929161034048628244404,4660951430341303260766176627253724671375884908692290528942225101271579099358287272604115701977198137508282367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 322366284974121535535851805047713272008294743128130470817327270410243554050948328317713516517368569276027307421062065393358926465459234343435037999845004850936866778084544164420920790031223193581879568025587200457173632334390868168827027795561290235936062737669102402382990602144514878209687019825003970520990142625190795595979662393980815571797776112068324950534692836797881065536958167051659491446846390400825507125004407107349940453883343826063247872649400230586790525875369743953014208085000547164662497353261110892343709788501464679346419887818325016437492740889147206051768400376621459652618180707627264088031724604972868203060179377661098462504378974945343672459276911678747586176729219664739530845244521922891909151213776528754651268259658272356939918280943575320602506150388185547607593864980438533948348676758285147967037411198464432814850886424974218917923601183017344412224092763272578809993795362951871112152105827062810091296079564486046208761671202670958892294595440373478862933235413188131474520614580352505899700295118545078580040878952504186349162558444480554057892455252590632999019220125179814690794118094949023847842740692087374194827069230405901624316909434082118452465161660284996626299516696517698558912077678681539438725779953083363922586709165053668215794923257213051875761195148225726416577891539252001248007060105878255916563707580777589380843867115593094088646351611688792964010590037607704172699435242635141330531902337053243922584066660496634114194294514752931855754617111468766303764946026655603086701496216757775154497950114011741347781077125077963226176236806461843580228123835213727646865657914439294450216895844401868918612113387515986579413928201650652299718471807071974801702842501180405264632636608666123682070526094391200696732530542477560861505983315708666913353514509146683070712718985337316351535902443689886619557402364522307991027030024475829201069463343183431363807692484797567633003053861104484806165146313642709233191611456575568866803851174430144898186034469516012055374587711203766140461624182199156864557775081974434390183151898863042450058829423515503201352659040310030873064133601263182468051246294306788917790482704629646398604524886357502958359907461973298436828808024514171674947131493706370194694676895583793307997033379104075059718229438463452246548341468433747071318680836629227192002134335468296478105465266403390559558069509078404513715837425600233817968859156203192898630320799582318672430571582726581241154320911224838446701843301541905694727628073367051682357140964650027711094178797345868430936973130558221862316289249221144454106416035583933317966288191080175636188840656105741877744911801311750851422126395688316143305711368225112405950105963329778038761973522855519476816229481219979203209441306420267180779281164594433899819327460278560493445779723396683878096222675571355403070469713797231642123570127373461155157530723511872646139475308134480853132202294345111254225515131962636117789301389351718449572819696785061604943471158438252244371965)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4341982467162587149,2720497454436794452,930964861716930720564104907504117656496488217524846684,309520579431865049446629470,3723874771756449871246980300896,49017446784420291877182257096996821197364606335069595265581154,229719520333741153487634533,4161768112786194534,295005647204103770776125545,696982703330828645150346840363058431246456,49017446787413447230435923010608817807217436458176324412817529,401549718731814245378107232118113831498404364215026080534653485179,33264419554140552963861178661978236,2525689059749862854419394510973,89161324145539429629448631121352162886773581463678,418007174663052839171800054568071856868505157952869048239684239489,1911606726310358863199840780418,49016956322977797343059199624941212324870310611308085242675332,49016956322977797343059210258765178604197293841764567485431942,49016956322975604822928926673747608914207648990371363775496328,2535603467922793871792566583435,3981454775251779725,3909566506004529294,3909460952888262800,3909557724138586257,2684468656881680531,3404862071351427222,3332804476239757463,3333035376365944985,3333035373681590427,3333000191993856157,3333000189309501599,2756530665877553312,2684468656881680546,5983515178337895214237842723647395365371582171267218718883,2535567196016494986795332616358,3405128181887942823,2972595670350184616,3405084197127864489,3044796200899723435,3044796213784887469,24795396734090349035696,22433925125939932348595,4522139643713372340,3441027209422127286,4017487967631130809,51428148128862181631816626117341278759403083118196280177639610,4305718350764523709,4017487970317320384,4017487970315485379,1822462948319612202672417620167,4629977519638986954,4629977527156228301,309513052259448694551625934,309513052259448690256658639,309513052187373504032686288,51428148128868027638365949729014093498733948250274903907811537,50222797458137083680307617087883921153412117728371356837265619,393664624672980,3441027207812301015,3441027207811514586,3441027209423044827,551988661928157,3440890868369670368,3440890868370194658,3440877673156919525,3441027207812038888,4233759698275746025,302259497161586142177214698,229723652836803212342018283,228505427822304283287535856,228505427822291087000518901,267204780931648221076177144,285334240503047353600983289,295010370147111172987044090,49017054426647156506365939520975549863459929096375440067444987,51428000991331326386964088657139793105303769973708451463741692,51428148128868027816815480752504916603501735419283665090167037,5983527151690326721968498395532108788057108479178873684222,268409573888082164520534271,268409573779986977370620160,309517775202462693835424001,2900529283440001284,3441027206738297094,3441027204590289161,3440890865148444940,3080589700819730702,3188794839132422417,155537607316069944116486389462314467606,3441027209422651673,3729294964137345307,3188794843964326174,4305718350762688799,288952310179846366577508640,287752387290181791840157985,287752387290181798282608930,229721881805248148834566435,4305931677227499812,4305861304722604325,4305958048057803047,4305687561752756522,4305958044297543980,288967806904047753592553775,4305896471648223537,4305861303111991602,20771554662042018423106774143877427,4305896475406647605,4305896471646388535,4305953672291434808,4305953663701500217,194659490793035626886119740,309517775202445088764477757,309520136601859309996359998,309520136673969689182355775,309517479982482315373723968,24795432762900789838147,170160331798357776193913308014047150406,30845982844473566052680,223676071791196132978901323,3405128180814594380,194659490792965258141942095,3405110588628549968,2900654627765567826,2900654636355502420,2900637035579523414,2900637044169458008,3441165773926580569,3333052994590622042,2900637044170572124,2900654636356616542,3441156977833558367,4017696894975230304,4017564950893379937,4630107283754336610,3441156982128525667,3405128185109561700,3441165778221547877,3188794843964260711,3188867424616595817,3188920201175384427,3188867424617251181,3441139385647513966,4630212836872175983,3188867424616661360,29517979400753062625650,3405097392878207347,2792555040958529909,267204780931709796948558200,3909566506004595066,3765451322224034172,3729422548558627197,3621327334833537406,4197796886451732864,3981615318176514433,3693384928871465347,3693393751003251076,269622632606906276981490055,5983527151690059047660000107335387393520220702494577049992,228496573277049315358851469,228505427822304281140052370,19311171596151813776082063695724949,34535385730980857168279,214004665090040764055339418,2594387858308448670,3711282790689391007,2594383459725001121,285334240503034159461450146,285334240503047360043434403,309521022117658833593450916,309521907705524752689807781,2535586532924921348221964861865,309520136673969680592421290,309520136673916904034288043,309519841453954130643534252,287759176700890805498823085,295012731618552189046374830,267204780931709793727332785,3675247370293920179,49016956322977797075384923028124914441456723414900847674311093,5983527151690326721936596923633270807107417109732145414582,227304030166014491901706679,285332469507516692287603128,3441165780369031609,3404994014357373370,3404848875601019325,3404862069740552639,3404994012746760642,228505427714204695943627207,3404862071351165386,3404994014357569997,3404994012746498512,223676071791196135663321555,223676071791196135663256022,27303361114261061026266,4630116081994842587,3675377153470022108,262366420385347144805695967,262366420385347147490050530,3909335605878342117,3909584115639271910,3909460952888328680,4269685155697148394,4629973125887443437,4629977527156752880,4629946733313409523,4629977523935003126,4629977523933954553,748377999637567852823884499017414542922250978421817851,4269685155698983422,3441099777190347263]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 255448814619576948590967463309570964087630726611977219559538362519242835700238823280651292426247003168470735067039364511264032847468685184034913932097132082082079006333097814173165016624994079151532059699693732957123466408296898935908519285302949184056638996928990061724882838913504698262280250806988101987319260641752028579295713131867523262348383489677504477062014548666474554367006919694935025387185220700051147842509312796945216866531390465732677456060109065853521953965587277843103361855564937230648737491765809539218929980460914167444117382770005618251426604943111728662550105544296991313220571871816969951672159002651866787377449032958591474558740330255793753847900711240009439720613957431689603445105660319380196020377795108967257477580788134819591581114258483033703943501582240302867009156836561236005519934636960014775141183196828520960739038610078983336661058564440722747888095821385828949273385841949598696659415743188262543937303573529083847367957232439159891759448320860802377137361264611615565071690669893781247374237217243447959294775728165645481442685249968348608127954271414506173421730372971281711289389581205159723414444321596474562956481180047381142572676285797170781708124513960273848612820677480843883551955101781170283022533744389425511037849573767111251571172450403043485145761806778080232409504887831231967431508420904564276431280069904369324375251532231954569642636207240551210548227224867362321787733665064123442250886634188597993175778521129157922756158179233258114762989092317748178304545765571548549779317015495775874215787453314235111482650480276080064904204875672804274233653388700827138030386582193420967821562036591204230710107366487215503568741796848521956634588640908618659642076732902304622467037321824275719242144622153520540895974132797957977437559508021898010470173488703723979126459790909250100744488041462413654043273067146648922670873778268184468880672412476602887898399779567439661413574531295661678197410376508170831996149203678533432188245653574525882258568970078796345450415525367714832802871259091715927561413481114046842799880725447335295984115425461306832459831887567931824526712670907369268143074688640186229266484815648675431163639955102962876972603304649361339336190009965374160885868360925111266469079918860811160357888061589529689542084583062488537190276733757801804256544210495945568162871215799880580379546903571079019574648843564563233269584578665866530806814644737560990307378583454832329613758706000168545297909138263394816070054719097260554716432856841592619607797865004292136817022253482871119442369154606653433832977686961539376662563121063719453289024898727724901274448454725483533228197785678078751965250153901017372826254725445575497620748320667730818081524954706383798360316098731234322400070077238617818556185258936023024451353803892908721520661597886841233100419150132902527462081960294242039064662172811833934985447126241827737303541851060288918970976370436136553226662686259497200188312796648794802158250009613715332392448236477066588021528081683325332109787208502395132829564747873588781655126920010413703822694956398742114181179587566885194767435405429589546448353161021073581432697469939585961370422104141558100388210056805166292736643093647633749808572677610173930300983487160508498509186964844098297333499229444944120110956434010018872605441242311023235812551049854155658724167010858640309407598727800095656288122083863278478866695500808643399378255048344465291485424276260160388144772017536098072604681534718271379598822563180100231495978595382684588417081367712261376117727233228446699855635555592608063393684231864409000670451608596839760)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3440890867295928832,3440890867296453123,3441027209422914052,3440868874915889671,230923574501343532229313036,3440890868370457102,3440877673156395537,4630120480041353746,3441027206737773076,551988664091158,552017923555863,551988125057561,4630252435397296666,4630252422512394779,4522135245129925148,4522100060757836317,4630252435934233118,4630252431639265823,552017921393184,552017923621409,3332804477581902370,4305817321573138979,34535385691398438568486,25237794139170550497834,34535385691401659793965,34535385691401659859504,24795432762900790100531,2720497445846860341,2720497454437581367,3008628865952596538,3333000191993922108,3333035376366010941,3044800599483171391,22286315170952791147072,4305940466877284929,3621331733416985154,499205662720580,3729418124473877062,4197601170697634377,4197796886451798602,4630186451814728267,4522135253719859788,4269898481625088589,3981632903652065871,4017696907860132432,3981641709677199953,3981632896135479891,3981632903651672661,4017421996933464664,4017666091199185498,4017666099254084188,4017666099252249182,4017666099254411872,4017564948745896545,4017666091201020515,4017666088514830949,310712679785004508343485034,4629977527155180141,4629973125888492144,3711282790689915505,2756535063924130418,2756535038958846580,2756535047549567606,3765464516363567736,3765460118317056634,3765464525222462075,3765460127175950972,4197726517707620990,4197726517707555456,3044800612368335490,4197854075820393091,309512757039468324679860868,309513052259431098070614661,229723652944902799149253254,3711405951026446983,3603317335175971465,2720363305428271756,2720497454437581454,4305878894226129551,4269658764196856466,3404994014357111445,3404994011135885976,4269929247278514842,516831403262619,516831403197084,4269929250501968542,4269929247280349856,2612402256549462690,3729299388222096035,3729299388222620324,4269863273359622822,4269863276580848296,4269863279804301994,4269863276582683308,4305808519037665965,3080829420392891054,3333031001673384623,5983515176144482852707793460849249441276424711942584582833,49016956322977795781838239721040359057727609212932174558184118,30506952683683298844723240940552888,1881896164923706841170562728636,32911261507815740490430,208701858448072649331527969200734651071,20771663609227956093685394266276544,32026574447594496017090,25476598186909184560250471853769412,3289472255572657076914921126966634112407987509888535312928143173403335,2282725274172023886972876328379730122772875441308715531380653719773870704236085962,1709704233517105578662106442995171943432908,25476598186909184488190675033965261,421298184022894535601284384891338357588217294703523357146632602322,11419255707056040893447286419326240565765128916,27303793582970590905047,3404987431515079384,25152079633250167951996918132884186,5983515176144750554208310481381041698222017760157485679325,51428000931463831739132427858355588213518461508151909408490210,220752746230995395084362510676770819386082803879337441602616846059985563468649,51428000931463834415455981238459953599218294704461876187546477,5983515176144482852707792973952562200983224313517888684914,229717601331723198111105910,30993413601521029469472809687663480,282921554708838234358563706,4521897732362552187,421298184120974250217325915918395056647430777782284793359492891518,51428000988336709175152227794499391462611168676649558176875395,766339490232427210590618439223979040448831256431444872,49016956322962815300754612526289384464549457078134219018781579,282921259560937452515378061,1897358344356518598887946118515020758096704958706238016777534930873582151730643859,5983515176142921789640903194906882253210679532862892327831,421298184121016157315542351188998736994375679155688570422922494875,24795396734090349036445,25476598182064921902456563477431199,14005907968678642374657981965327813658442384288,18287651050789317766623762421277597601055032225,401546906197834109987308574278925121695553189070090375358663541669,904026463938810491707183427022628987773834298867794855,3008767404686164905,11151701217160700615814212806314153318207112109,51428000931463833568016774658554804193658278034866504800846768,401546906197816154709522964846285326527220781850141249798562300852,49016956322977797342901306610575926687120626802147978764010424,1393963410953444261827167907325766538380220,411425156286624488336263793466993260338561918852714770599859110847,34535385691398438568897,49016956322977797342901306610575926687120627306551137029505989,49016956322977797343059198960164697653174214176295618375238600,49016956322963180765464930691614844158845692093771691093574605,170160170093738539136098843215262860240,2416686261895963906239368676307,546557326683116193742225985214053597257879530123654016460661846195308586753550213827797028759104669008891,5983527151690326721936596923633270807107417109732145415165,2535592578735746076725031683071]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5682964620390181729732023613597476981752791291562608170879634948058010054943000618213862444021714730577419626836329102534627222614307412178309269150575192693418312843775887536965048475091976685604067698668830040485790386653867962717979400451039525207696386189802374376771933831568754303309825753177501297708335716036836159688388941122601024032383140891309396728807563183082238330689560661455615173358725701355735343446650714834722623704052758350511863156243153720782685020411812691351989697241947144639727741416534694129074118133719743746885043095116616083460950292280971671734655225938149269154368529804416116255393995722778185055774315773382041030230500910834523868687532531008671165583454307745176372266461785064078774943957004728235541233564608257822147758073537390209746856214978970214986335760422545450984797267447082010395191140731826821863481494426868227505437162160442802794273478010234552313827542695319856428281122471150758599364759872601878476144500472054798654622507510249683918657860887271847689479347087666314268288376413148080386556629935949409286955259987766294731076503741479549743598478696702348432586111077609411124267590481416984792151179809421050515493244593743363192668186349399318048047173034050540082223683961586680650075926993807545360428523071289794460870955254158783871467596491878365889899165107328885200700423633551717718330770345059945011005640223521842990889571768730380560798157542388710794242386424274120045963462736293913785608534915620614916042376691710352809724313702197369618865514257705122679108958480347088791982318199956351822913236317574289861739277266394180734750373573568572890898936145104635782510033497888749758742473873841770117448131513108299678187573962260702161346609717833664373033477744021774128760639399123071057200581591202195651970346526079361003771657924433680268707000324450554242407264595487308691956330305251403890281751294077156587152263049933706067690415573081117306876267100696873542032997909503500542627183464225027420490151373607340941447894095549957107759142957678313251774818935017823040036385843788631182801128353269520409427323888349846518117699057439917797943885872460473474253977332190204639153687501110057985986973788653155980264071117879285385990475452103945248741132506305254693308453634829964956169808849889459076410310237388663171596101503008592081352032915486662929410344670825195860231493845559887130312846334933356342416557398897595757433506552193048695531121468260618570806796646312293472463313106417535086198154928081237689261161090769171242601204325302290033695603065555581415635911364207235060811419152071962316212631586767487418733483128123164417643627726825965482110581047730057783529356534882003185872363033126967175286269773874714975412698884511241419138943124856297103447974063947521800415776184431693808726513823054350637366759782192761601030295505134187159724404530003633486466166800594588961620953924783006295129506713154964457025232325474181358331411200902012839399872022649367112212634143188906899628503595191128892283755241759963123722206226647544893132707828220748595344373868997203661452383828357824664798023167279486142000046464935279244173507790083306522011320470095049606120177655277896121579556912200332687014379796098052913332411494522172671855337693216739981831698268696971785969298952908594369826254729250810112065624564584006505209597)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2535523666421118062492677784577,19148892524370049631392208384967684,2535588959040701918089651307528,2720497454437581834,69061662046190184176186545216447507796380005352459,2535585328722621186348775064590,20771326846014315668791144641119247,2535603467923658741049421612050,17607013427296508956954656413598742,2831105750420137334521298304422361127029883378033214367477199466945503976963884056,2232423147809253759747949811689700572742682,29517817290953390507036,28383270450258370926383930607972936223501243645687634276040022520828445757,34387469458657462338624,2535588959633159713592530453569,177730839609255547163624515,51428148128860719773035227867144382974592527560870005067138123,229723061982438738307531852,1881896164923742905151954240592,227300783124642770018190419,180151642745614766271546452,930964861493596565605001497168629137781083881967731797,49017446769451591750778202308558945809824099840760954741507158,309520136673901510871499863,295005647204066382814266456,29517817290953391621210,2684468656881681500,1862084280032356804901777851489,401546906345013538440473990631082538410570763807627730275986752613,1862084285049006488624959997033,24989562852800868305889691612628077,5983527151690326721935932147118599111010982167625163588718,2416744296533897946716294497391,30506893262560675222619929460884594,625340748738381258834189038542460877949704334465448235643033273460,3119722547176363657377157432554,1393952112677739308835643495182450819908864,20770930647160613069199925780563203,5983527151690058786322477535539975757552087259401979610372,730409567400259007524767744324737377488005919081940326,730409567400259007524767744324737377488005912371053957,49016956322975970153644210203148613967169496406053363171378571,3289472255573024878837154077956454922536281243018311979918389639300519,5983578036792922874963629367385229817030991103902176167371,4477444661390527253854167333307778580493809849960253117384468871207645440668590187943120006125031256839079423]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 4122818186221443253229286941587771846572223719289463341443798951036316375352895309156350306218540902388105623700482354243752756371618321306322922458562786533394662212881746881274823135274184312515157172075145783345621364452769839412639980604951338717938102066502120059593630409418427050913250893497323598930820801342254379937381151845537072489452932566320809040238622791901888384685120333703906193494969488883103891171321221124524819376745731607069183461438946195523414393374034868700087259152925339412744570751915927514830872664119416881176949097455359944525276919902543998810765148016863970015168645205235269096954732017481594735222853526832271181145946795626288546519409746231336168252884338490549691231934368301610237893710606939676256969679551072527298261705944910293320370288705043935067570353456770349202131110704249461618335694382018780959693746003719102568150441084864554618487715237557843283551917978979313263809665646136571082642744477240908585047425183647278039613199192997872412646457094335444340376661260138025308503961305599688343631302274553552924024473837758334471739933197214749259245743973837250413718445612059836130931565686322123203927835958888519244066599935301924530641993181902474603867990285316837999166198483611978390438279841607181386585654235005474058187100066515329644523467777550091328329904041540109854325161244437736959022297116414499213234188832256234365461496803546023514017799578024879756361999670703864664904675006624054635749032557116709190137922463949241348981037013626375349456000880149468404048314908151072080781901802577680224468577286926562764194195793204665754239208717177712880327308227473498996972148333329223463421886853729371191730685591443461137158529765675874642912315888288909886097826189886226233066797800975035073268593768506517695440187596187903793225066759780109297994802185482354461455685398219871714016889675386893406410356092759316330814966918091577822648409588767846456285387373889249484087029093258671237822939558733034904565674914517626936218123848556322950141971246018172706440417117130083247019450260251098472946462636448344269461080738054264848369114521791196692846220053036446714714655666988678745103375877262222339035383971486963771268389635284918921917769319161214086857458231949333582422970932716844209320239536646284278641370817770048620721624078593924168164200577849133731447127763966989925977803017489666502013766889497918156162495481188824615153875727858269439980607518265912856748730029931566387926303566713227606935462902006442516133126326903499509588905252515574677561088498892578549495502859172332124332818400961580122539392486778929939469265148563250406888172485682852079966167286415710320905693241373971915783774113511535108333965775869382710149882689614330050131212894464024374421006082519427977743129656993708462569172772911988997438467729581724528101454961962150461518456585292359009838623729111636246291245095354184419745012440271119118981732609722398001747073021)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [89161324145539429629488250039640793150391346710093,1203320871385814162893594057709058897397332,34978954355660457264726,51428000931463831739132426528884114378047833720916753991517792,2535603467922793871796862076684,401546906197834103044818876126321661415806269056258114361926534935,3289472255571651649075460523252924573268033281374406551390751049041694,5983515176144750608653489188810434895651479836641140328275,20771544752477517619692218925729620,5983515176144750679432221508365635296033398182448928311272,220752746230995395084362510676770819386082803879337441602616828045587053987828,124842946804880889784450610054406504001658251792067502234306370284365243705399044863870975]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 947284037518030538666739399500582169032688258956770746919325568838935069683259356557233412157050589516723467610364045716373281632726741533910739765894088394741429690277176572290320732006777222427209314131205262282298934787250677380862937205081946278158103771538294391339690888274388523750033013917127969175439678808385808875829193107504336675631794696996432588352215410190546357321469651027607233509576229323316054884870362306408679915160994890354770957240240316120445518201529456012858734105009481615807018467308185975541747966736015879957333567620640208338988574326936356134069625379770104378788686082887763304560365603019292512468646679393655181777083722126824116676667911509799672910829981844216084898071921576412366540344465170313054582597572351254937320459769208825678843621066879645769469215569904980888548759813861391915212203210216957397904011815086224970137272689408345983117347631515860464560372430088838103066768074091725969405416783418758495355467869052588525182577068881872584538103120838802819652517345111478354896511331959150616637233585586837423883983553058357662882105010175978220245222229049646944891705972816828149233813962247632173536674161717163476331372848422733691936918888956150024540173929523830303396630862604245575673928495267820541687665004580536759343563692814717138701926562798258566764125105272832863805856154386737984426380962186878917245052970126220268080663964110949206626974859287404286311948831508765963167639459777986041223204190329319108182780756368179586666373995717445804106932408402867434996971807776440242532399887845048243271384242992437334383889719427894486279242556726608156373873311637611916395384816046231436054960153484331735895066058532740538496511489261825948779451377922304254790779019634206187183962467165852115556984428202591248319360717002450161738705318267177618245558455246313545465661285064921226412858943845660711470652571646646970787036601570101761388375593437614166270107117043088764697918443415164927329947014713565601297949829923539074104784635407320284640777985681988492120898463732875866775726413253966598347218025521094524361177140389841020187397608158280788898335230036458958975948387184695698003866216976656279717866329194723147309753372394239557798976138996962312707683358949368004896406436411214719969304690368041762957492752989924349130870950734478907762832184774576346940759048304086338779488135145627705203003621808873371940248427920334107886267228409661721780706655185136212777003597529944484120642543293668975388440873941457648040180544350707728157376089901584380636232730661640113763628773246767985553198343873375597629323767944645155117280756240792737187936571470580022966456384916192032176749376528560860364205824135223967082052486349306826989081672749322932749594028329878864126746379112025307980785175954177)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [25475320552990240451914939197474870,2535596210824948373963807279160,206049730578229280672846980363557881965,2367208559893173670125339953266,3367435082362934448275235424484,2535588959632727137108580518174,1897358344798230365082943984443811910907969487197079668695663925070708984312154401,2535569612686678029574960335138,3289472255571651649075460389399450726675162341166788006294704865855825,10883950701359793655943389306959142462837147995,9244779436511348947555292360749444049354013621153892321642,309520136601788924071299512,401546906197714376830688717670226674084279325193799412530501568953,1043083779988929108166327473101143814705378830656027691562721067884339191896790860579797387720,85080896363045942512174709269613955532,49016956322962815300727389936935709387477257158063728842688987,51428148128860719773258454431182023654113429445397135859042780,401546906197828126965248359837486417446156654323927183588802349557,7871627507454605435535994774630134083984212567526499863037,401550924082490959711730988744772295525946590026546379350600501759]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 184975757264662273669157341657808122060877238654980825166584267880119055232044961712541169246267206367239593344804627246027149628273679894501094962422105546556847780800316728437090409771221864874422329185598884637131187731369503936880484116827532373822791222964150983793079652342295179202024246772289235501312268123247578457468814555660368744178643158515647796537891722915028910799331421544551549389983256836921535007702528323416673397708104943290492688571692459872751923282410902253589113110721359546917515886026301487256495222490490126743527967133054402650518525535813673663170512596164866296903109059143075884536504292354581595026371516046177604527461716323913359373400709274005689724725402683669433921146066843511364342084732846707149240749939096520878733479093323891020460598962355749840560036353289219090277521356464990670519546872255322129901854540512494399375920002566507763664614139157654818021017230484391610964755807122428124052088194924096706411291316452719829912308561826591010145825690973881141997910679268021292861329536614988302245659720849127522807606826672288183346301689639344284400665624171521754421776162886653836071571604677888631694056106688732427913524293258246723396146565837845182707653272302413404405520683360781418291689590923180043608174149463370432023129030650238463413814529611959112307773671760289791972406621178864541165870576817267470609909157259086100836262794479306895864063845607449449385271043340267516883945545229649449942594509715973155271311821534002684886556251639310275912895210538236705243231067834945778194225356193561239443603384624701943842693636953835495276028258072967086147588041768412289327081403496632425217022413306524637091858062611973148221594095178968563507737259682834089085531261044773285330561218815869714023959831608623920287950763455546892155839721827506120238243549399822268157132490137007624540800850939920812009288977748134279665481880425883620766951080446741660069403005748032447284329352127236891987639037391586375051090862443418515501063530844975128876194707762273074007851819957758912875226349551956393283753438498697386954572524023111489004788230799426113180409322338585173179851600984953766167995558565108719837271862523619019299435233161368316220158000766836318870483252674616401653976136689840378663431690903749451492931683549291053546571737224250736460076169507242044242838339985429609472451196605959233450496040758008589033079568985776496869742443904276950202882972223879873116642094399063782488448888937768532804438270533441653458751624001974048161651555064113707594757902723588853792524279645380872242497848268015355882323011480454002849081883880106440951702565788105828161119454025374334214096495261545782592977929506235350449495305439065887035813968404250287655763575637896796535873572486996517516723856044543628741043429853291240027183198240558533987686233948725766646150168969480)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [4165713308588105945930426824199386380724647538513389943679198298032655,5983515178337894952900320151851983729403448741368760814096,2823695056709030020637510620004805831206440210150308714924018427657965419386292772,4139814153767620153341456894501,413070660843945679396198008548044710853137430697022129608254736941,222465963794555176677165623,35274390524226546748033,28272842535039402423189202021667984762055527481328727657440555755528702598,6155232501684809914174645779614098828969659637792645237417,3050464404603828827519419239122,204719042229119257209067372012783979219,41524357297012333224935311690208583427440470890098258537990970681808833236,64484544258393669616035403600968763525032364821201152180669162,34830839625847099542289,5983515176142966402034292891578937772141422909847403154246,6155232501684809914174645779614098828969515518200348855168,208698694075220725545703741108014205825,102820924292,112547045232173291310914938691307573117677523094407,288965445720975649736772488,2317687330217467204192226003849,421298183630551724587453948974402526156587554457120325292237179787,3451274720301479727820422749998305494274765246112730011102560134286221,2535523668783165995058103536526,51428000991329864528182690407348634647877182663188654286883728,34536232504485276044178,158861893953037905714242434320496479124,37044989691937402342293,102283266966,2535530923517810612423181618072,3451274720301479727833210978642269223403163415270635928572108831902619,170161549357012704612460995600067218336,204719042229119257061493419423107566497,8544942334621611339761983411506038604635476790436549610203126725822569564149083722112882002807765,3383874853633603131340065106229944044708841672785763438342173279308799]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 63827292965954582432640118625556539021844701696953568054533035621230477095471195503768826778650727918999973686904873397392025452220304423728801033414523512468907589513495729928868121265288477087092016110605423219229353369272165591518822904704330221742880232322044302265561602437907159107455694028724998920292588573796276731842907599873654959831021634017978282193582046882191126983359629640062384459708431778750420079889972220913147587410797233040279597771305647347380208425214285045345673931779573715411989830043485626165252611835118336348787224038154824702978724831016672266323934425126212225424839097081733003556165989262080906403007145848381764462215704168699710755425633153246046641405075347906576833674958859393134084299688585997136736211630157705475201352869380414971044076845369189922382275989560500085664858268988616943403332948448439947586646085630823785512598818180660760355216489033882027141217894015776328068007272817641858122822586453532965493054441784593159913480449359558206892869609106329323415419236930486227506202385467981656400807658649996126717025320500925585947022500895057844363093093557465183112825719233913512198840935801672022240412124612764952353067034065682730281903743324598960345119872248036512340174825599693413634063149926027617545553519432767489780117149405494228611854252076064307069675983763184199948296729651775282598490663167781736620184058563918329900222091446891321821098941343911051047108050233440655321219102127162354645266201171180678641017639333726240737924385981784577521985057882429362726317838570557176804975170152861196536401712079005245912126538490344334815348539188113553900803757000938386994505358057164173727701983220372350236878439950783960926835261198069921368835499411951241162637919016255913556498046328661667712118112897294223938797973371238304129070754696503280131540372511632417182785123650970922862568263976923843005977223449847597611202785130308794019227706985707021380960820900489945198877254170036495401044191145096195553184715592665481287241498380903091655039293839270086569297242635032862062477486547727803800343618847232532267001843527344082645951673129869920386676799839475766426555023463684549625970225625540214118575691063805963801152890329198276738435207406441375104089835535903009631611078716311111035728888920933627527060556906070411971997246185390827723800207231206474740241371510003040360139462702292911545451618119850129671818570523356794311961718455109286465231079814672730184972991892526088671993093565841122483750785443390555942322403936002909326887739252425267792879682021419415120400486404621154174080395169451164978493468788474500581363329264183694970134850804420182588012716207578501108969888704919673759190041280135528485907014151966055871537258883135288777241159852939822592530157752480159409101733461038280639891000472376842338167805924756894833160738108782580803537442893722629829716048056350410099447570228)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2535588959632709263450243615767,413070660843945694743660176951628586952608657271420256406039612459,3109852876785516261938761747500,421299389471627016383291484036993178961309428437927273294256327726,3675291376528837679,294996201173923191072836658,51428000931463833478601456336541908024022911725252425215298776,5983515176142921789639573966911097337337937866385924214096,2290135967883239083426651016737012389429713829838690014846641475455875308699176331,401546906197711382943692599174103896705191829291382647353410244024,61873392536109866790995385591205446937524874883988160633195973,401546906197711382943692599174103896705191826044737675982019677677,2535588955500530504548247358958,25378009763041396408459591098728144547141137997655219823512547836762224343764572229108,3119763660248158960297195818485,7181536936628081772861282191551364370730503674,2535523666421118062494825795067,284079416267008941899159836138499783597948489160511747522347787258902910782975]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 7540927827698512950245515976034911114377276817934208870865845729233644330317971360485065242361647681041671757240817743646216582129315665284976400406221427784513732952915320174640487029603793008639628514769064106829328819939746709716472140419192944666776534613847730214023195209961230353368615402900967388398290982202291400900098638272126594659487340351957845274966527425246971205735181664364064261849235448599567747727759640896386413663278362905530220232867972492994085235415176197193575768661366971948999074625246219600943918190333787340675499431639354332671429087913646444967444404533674426318343896395076170308389099089984399711914711879376998691797434756451365843627943870808789263339907314665429183408514664185198374676824047435768292305183321188041439375335224702669612448551117011347565557957187601385199624706735604505661498772344491039546881115409105738919089500300102929942611990118607865169398320059800635867062834035718498048755413678790360886620704300337196789885797056964111839197487718390155932265899447533652493118633623560338640254426416356294296167982270298474823123593921257595450356485036940385940067852800554263242198560396122934779451034142960995972197806092928702172265572323753770121151079213096083952902515763707067159364805024954643427274135382488692045638467159616549040459883042327170334689984039736125663537103066019892541737235815359022933653277943366250962130092209630267317923939870420710242604105004517036615345342902970137238403481182811673774601573245775670319711569136056398182759467861553516792669517167822952480001143440497184444109336656322085021227429081181272930849895059196003909782968309895259069851755162254885437711735652897085105010994338546312723589107427015375190303655491892454512207051909565623258336232228466350968798672035420878124644932435996000386197142182201383164105717599349885914057053451285929286845474296243169024969725356267229120711167154407169068957757213929824075415535337130723408629316989109242898297252333208679421927639125088640642447301015643934651370711886032546521156338854648995980608810191914985398085648991265251484114214100416707024831386351736027028142545976810682053479036127494466553098074283968476807417603143992573547818437066726779472353099472060722345879418708654660227287432234115270619017715408899062759630779727955300296577662138096021423819838876273009892692486747463542159534277480286855058065953849577366037871560482142520373755616433606539354085129675538372560377379806021436992150245673925400240005901367592790095195203555658947852591775993924787157523710085963674269449283304050253717678080630534945630698802798102565045753417599246072163938206332035761362548886812603205814840874713162181686354365519184564656556160760160039228701420137947503759779808019984872000038344819383355394269343266491746494)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1881881655748592841849702403898,730409567400259007524362056507702311686759991575760733,3765457927076237266,89161324145539429629438727601037879844575193780182,26947356717642970309202225171186465142460520806863743443674306120338296792,421298184120974250214872599815670787039624964504063769439026204635,3188858610537910236,84415876716961412427884176111985217501,939954558733694300769418977357644069906983535499988962,401546906197816154708720138019138224094125495548847446277651091427,2535588959040918117274539839461,696941492394576847197334719088890018090983,28272842541621420505171856078445495237210002705001428678582333670731730934,314317084546931723197874615396545608686710678433030329975339438076,19269237814278664000506409689896235964925235199]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 602537935078961324955313679647140704345362079098494091627902883379636744918069102476010609142802538102579174255439704458106800302969137266387394782045580124566053585774156119804801829876479581317107720203457371763881111759385064850996311120093791978618212991882853264480270912394860828503471106498251194761959088440046443528586831210593291428501545951055328100305768301791100678221765162440644124995327150540028704858333531593428623302597124062604316382426821922902012931504877613833930354842735623242666459889470833624075921577237587241573855781491468747028855095257761587732628651765448517849367149348639231225990301872425031219329178040385293094357633441034968555537709362827650247850862479029519030852858221613097358093220283591614880110896373694665284344176163028780637752891832142333413922504625835698840422815909591173337712326949111744944748760793357448456671307892527985732073509729087237136128549702159465762848379516880544554529015229638268214830314245982284665292524590558364771842981863679131680059248570092993168239284307685033035594686390002523270506415467359622172198393938994435085945588866086862200222559793279580176439161117517971783670296911514035591640880643013229451263729377268333641997821343577386063807572787931733083999502304992419584237600945649731612772117545000492066216065856340208767838373919185497061882069169127582417829476053621326813178086035670154746274999883472265839661010088740033124940272685605068166593032594492335554135116384387636839605974159544302420359893535195136801426368195981613167699858415825087539473054960291775693066112034781791952345815449834655565807772469714441845205049278326087771953395655763335080351152209994092480120841005946685664090029406386680243255391413340146654473631222143051492253956177577866039596912361532280746907239621944350241891315509887212915966386633666708710841631051732352201378493500803740942533987135191902175228289334864740511283560025376045579918370571739352765676322007411711482596781256280937442690901687410607045455471218725719507104261000353129458984291941845796516101234726458622844891132119601178350992260737715273738732453386240254559407350890700565482942340629003403549619802252028051240888068271515517647178522065400094415754178785867908763035325983993858826107082215075678488718711197281170810694543010795792638086984514485073379135452659047636910233744006190234309166357102780626410634179055710395078309273865594857743561272843845107428536633945479969864644468218313939903367122298789288869751591039394298432601041164575370367054102644296274919769695085289750600439709133092822183941501314198702984936910277537598186754363647301069271917492206270048349644114018507224045331274579580947704341598874185803255655941386065664618041625453011475166828343924998085656813118962480130465430178622814731141594777233102473832)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3451274724319021057760236337700866117742267884599828119627102201761831,26947356717651005048541202758192759259340981484261040238446199438706659371,3097890724022913791184144122709572659598217133633725070500600781344551155675353171,26947599375277386180964701568238083659403411893236043955612116315139919984,49016956322962815300727389936935709387471501611758949984292991,14006555869632711227569907245027196160460476544,28272842538333223728448931226012830363384736918118085448568451718211096731,3138931043004267146539885868558419523968323892216165486760,125622431453288615953561247110061871282,50222797398269590861147965561408498916832414460854362069455028,295012731618618142562111669,2535603467923370332549165502646,35450820511836637091870006430144719599892452537765672401204712518519279806,25962752021863400093087530717991103,401546906197711382943424924889530738441138316527812743986383081673,3050464403865959064571037176010,5983515176142921789640903194906882253211418160587055485136,30507051718885703715301507660009684,2786710343902712725871093041016490702426070904420085705613299081682563225883693276,5983515176144750461650175341499588899908930486372840427743,2476167837597725522666743877858,1808406497123788495037495452698191996724888459920947866507932572884397026335183122,44215152809978762990677700075650505004337710256411,290411796147174664305983331028761300773337217915507604093106729353520155119933,285341175325743610146017600,11419266602073470573962859063873631278196511044,25151386377154547522457341328347461,3289472255571651649074729683231280986385918447501449527790371540488519,401546906197834109987040954430226318606156476873629053448499417418,2794063140243796513225589664381165887341535508473751630830723653459460283763183959,15543159544303619745878778189874628591712370937982106946659036974119602732284223869281,220752746230962478364596653986862082573172574746268777075857110312160154538351,23192418307442427962527074276885358525066649643674157630409304397444111518894434210182,3289472255571651649074729817035753506797643167230542523856013927305631,3289472255571651649074729817035749518870207476117217636746501488038349,401546906345013556709289069660094098630794234197512182081830965713,401549919402904362209637769768800525567920356680378257967191871956,401546906197711382943692582834568515070777097539354878730484765180,253892933046530587659297551529978941949,2535588959042305417278016377343]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 416803528363917271902882238385132170560284782503051089994327890665842010249450674799929724117415801850774987631823528272505144150205511025005069350949309357133380688862677046217517144454511754893034113571788305614379287182694639012032202640799726824214275886339960353738701510732329679174561362685953100577938758302107378489956066299538129878919228157199129419084749963951682300706715037859625118924317452809756784842523125343456101674664473354964198429697532918036687822214190017887160858999362192217708403322775862932537453136490634582104315153148636485802644695028523849114815319514610271816587820284318159303932781327255843910167216226584366451096521322222026922181813156333833615403489573914389219929609548832633926296499976875288186022801380801405562377394243464993947756909111812397689915512210783625699891451058065305191108857169441577537998379960912892195841781838930395448576059491877577422861003613763014837370807163904315965877746936049975935261840127708988800276637241039864266397994227842071284008719494445841487974164961778692620051202110608023078450971289942812531778231301879340226758184493094574349402132840827951634970492636443687726143859978953124831365935000095116125300202198783669948304474298687345848888473007455721200317878785193260127414982344771788458126893680229039336375017420475776035951439658803387230620836882308236707578953767464777422451027791012295313043320836851164854329966571177832165665304056904408925500759321611181530998802680834310579807115494379752803067147731183615950611170239872193232309837265010788357065732330116583619984013463715573757593728251064496779723775139821353955730145794088734583211424614394185749169717099568915703210808737059265277271984542038795485789911610648980838995726652003806897631004021309009805890272480753831216377786795004228259202904415406328469407893408978040617268380668266212515308126926029457258215197250012301195038075204058363671252828017960121772749854352141042766134750990809139771815425588300862703471554623998623620945131833577712132968098443669566885265841459180333956816713069591035111243271540099982205364407249903054285047401693351849703338520604914446532700044428173208442338742307315609555315898565648519523837203952791036480292478919470422822190835915482669969392921629274734984030254727807071233568854498825797898310237259359849536094765989718970578648611795049014040287542478301446836192943115847543985245782567153890169645601993834579997180561230964740803349849048884985265869865627978883347038174334695928703457504879474885461455884424381740767873785357251378789146704270803477979238689362868450222776579078858746149530415097432059275042121107291376373726209049654715973230148054656399467016569022873756612927549695034817240483105024154999483678192308307467645830889833178573673897221942967485177002775897845531843549434735610761336525819790920867202881623756417425196187768)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [5983515176142921789637579394720956417571274635832477012555,49016956322962815300743723490547914433723499589578211793490510,14929309438116340506527470846693968,63279169007873885021254397624514186464107017125854396243956310,401546906197711382943603379856433092018117152117779200182039007838,3289472255572534375493773869044568728721928606126702204942365701886598,3070322220855733392577748816520,5787364724550333973612140017004199885478034094836012634780,8631870975360497286130380581360671057534839874160570061474,401546906197711382943647997683706835458908753870016351740997063332,284465176771251369599472243601946104490,25962752021863695313032711385404075,3289472255571651649075095013990118000945938233711128492570321882108600,2238261112567596923539080604656760099991086336243194408303560890054355739785220797,281703477394408096768479935,26947356717642970309223178354607046663746448732493883328545938353154872008,23193396611294506605670574651853793997192228751612824384582821650664752549485605737171,1676988607523698393455331857067281700606680,401546906345013538075009269423216857482953183678599575686735647449,2476107382894056614918649959131,25962752021863695240970715811205852,26947356717642970309223180547394785887059029018180731531035745356100850427,51428148128860719773035227867550120301976495807667684760277757,51428148128860719773035227867550120301976495807650088279266049,115098963622114290957009255160314224250896265270043,401546906197711382943558778363377331302171377497265751921817211757,696982703330798934585419080196375429763978,696982703006072368314323423970137694262155,49016956322975603529382242037191579695007906929026383152599983,64481527956934623697836649403619835537410537358376383091266510,41524195501131230059907290659627063829579847951327687098208640548136211411,1808406497123788495037696368993581678217774672649676282496961882049308530467328992,2371642740326466671080568635907885315969571832373648500242135845516146005307741153,121361198482789326194204035800002096450027177588541174358230777186561496089568403331666943]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 70259694706019080862786871559276487116876997104362890646366701634794582201138348043260757062712613194638055936495603805993387512841016130062581569399367647079643741572658483736704699853445031915169912378448049897767090207312884313502902471834255545406095740597089678836043616136102382788326813493685424091437829796776822776360187416808523542936988536430964292126147972677921754312034769172937557103067742197250692751572699286914198134394804908606219547161610922745826368332101772095965594002953618992261066516967943933819500397578118630998024634172813147465069428926738402978315228683254028388889593741778098581449163849284354741827593685323756821421508314868437126624371937733593574920943066193245408476711420842411289053645906571360201788293720051975072750774465595525083240358348672814868611433783127199056733429999390485746449897986366088564702156769883587722221969446848247033455665952837530121924033154264289051289925163020609465353098254089294967792132658710145783868041702515476743405796191024329182788317253852675849605928601822677950668300459811108719622850287204123319071165081870122334418176803537433593202587322101878858924794669860282663530570074750374736008014606657011981189217551663592474441414055341479789724552333190144818943340879018333053999020575443728018582375902441255368137514679766773995818419964161967213311768719102243348970749043026380678169165441739571332138647335841813721865303769917974414474383598218651967146520556283000825131736343004280084133898160523912423076794802775574328309444766491924509656726974701295624379683326968777813799315465680493655907427084331168546119428726648032152855387134169973190221440530209443122433101346524800374524934915747598110676094319486820210343067139807590596378401995597224337002696591692707841653042945495248086631056860393435131635543304114117815546690887800260999849980025397858284069849948657110959581736003546972048681069539437553216007854864069384900766556910751113944901008585427071055063199289635930586676814756058598940481579830982352998235961769405185073436840714109059953639756265990880968666168437550325608342889779606413478116708825287061381330960756956616315024671114094855209547375050842033592500809651273171954363386214953406812376553633103979511445630679204666380291833443229982925529190833311943095311187030187859956663871517931291137315690579232604332693215668961017138716507036059097908340426528745035959825629040927270538841410838271293026981761028008254033830858565964098025167122624286856181377212622376398945134649076358699675666029050006317826210827187899838071100826723597647184875014567202683252831789257825295304884153162818956436302625301965514395040340460718996836440522273339160342790069618740742911781676710470908850793907898208053195213345198004792273113269680752406195762147826964190100729733606758344569469027094379871904238603492539439862012750080589201488146346942260)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [34075715863324363482611611899810853,51628868186996207084638240009677279218781509445161014851982423,401546906197816154709433761865491204034654638534076596999812994141,262366272811394557813642334,3289472255571651649075095237062912177042639095130208954335413303956642,49016956322975603529382242037191579695007907613586720652448952,20771544757311302274575918110889159,379969740166661409203901514744956719061798627578099338186362962121210427528448,5709682303023148663088691133232748903168726274,401546906197816144112699343104221605256695572399922061030743528862,21991167318555901973921,5983515176144750652209632154611319175673904630137449534883,309517774986151357418853797,401546906197828129522340996379473686789689850175171692105154090449,89162127059518079595422930888229362955247265207768,15543159560587324114485652297753242740625200275886368578009728877967223916085960955356,1897358344798230365082943224221251875730523651431453496101380561372769969574434273,4139933847164813947007695345122,2582550353860837203427491691273009941849587779990538685355977866501798557165745114291715374162175476126819166228208080383]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 9794339220310793681943539949681715656837281692210440466597300142181471933315611731913219647940253465065093868929460263798626450166115363899326348732965302690478704222137932587752555960133010185652128619697332049486995646197880669236009379712937008399585772319698058712047505401369880937110996058893614936580981140583273320233556797818156543353684621785372544615806683730324524412299252572994031815483176575519638458105440152378434289064333660766174734009659199945466190343441004859233249021719282862987545938744962607846279936264966182209699131532704592489213171789558330192817015971285587402808830186411374430700357111508852432824301638337666512226525579981091095177978477945402164195207356847488133879555327695925469261196897521003230311717045399404640416596251061381574346481131155143812905907192382626744017937181959770741107575764650428817220816734352574626701144818825411195452420533751051348750445801212739220519617438770292835885424579783195383913414098611709383703181127975256955352298249887914377612510052291482808145536127583993760520115452100915836800470584820509338230302356167173728527861975540062884960384378824508494702469701725924640848182090684741730966269213029800343092145705813361850706829898433560479104792803448874975214521490773528650525422833609554350597661642172835249760719694952967648318635444406780543570678612976216747779257229681159448095205918441481112909149350470117585983133843102997079256460954983276931556580256549024308867348197604482789307823285966199909552673316505069729953781219313836415141326886679595004180405023664306859583029150447693124680573882225147698468208754210148339892894106355867421578688301049283529037255302771736086335476873243013742176264442558571900770825608404639810694526223225532763085045271038999089437313929503788120845718333622604967575382974307583454288017233155918896482896025334983248502209931109799341886615100380031961040317461447859527340143842358742757396181726555571383663195253204626378684709238409232761563455660120086227169142019929641155718367849550391705470570630239375297604692328984857186594290957898496745460725329088721916281621894121406893008799367927027416238609602849516637416934011407850591632339708090116210503117149086725376148826053822943074878065572197606695197738130872787865479690916706644915546603288462498762353182084619440408144212853312914497641676828097545811589556826139137055523979889625664522953797789332719345280198623982080267054490216879176520139929706302530173046155240606024866081612855163019803534056938736258853652439406614776545700536491292238682871968774008971009177902834875897683624869573525277418116922805348288387646058566046590891824704568368566084567098885674704452423478186379802711252566808702382525158920513744671292736329503531894425649386522198152843791876098057603293011561164636726353324775779579055900664)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3451274723917678913470380909196026396639329549765326642884733395981887,1043086765506825347272475534029604193101067760394494349117934030667594182719421983710518367854,26947356717642970309202225171186465142460196169467841245551016578296764027,20771247559810670703081429056575144,1897358344798230365082943224221251875730523651431453496101380561372827145789691566,15543159560587103150759470892820495365984449752526466715514234458473897683338834925234,573441373021964206860944877911770177524736793392405429704607802756525260936918678247113134490719787865848,51428000931463831739132427858355588213518461508222270636480252,26043228021892487259820856322217727,2347403937116210759795708221195,50222797398269590325930080796267806192591208282959149827806988,2535586537500866821995699328897,51428148128860719773035227867550120301976495807676480853301161,8337697723321364617859797833532951315279452077259712255918,730409567400449566980931789237135346159456769775949814,1328619227699976994541074915127802147264506,50423664653801962816918700221170887751471456705671924546459646,220752746230931212773156295043161825954318197344931186827799641332584702466047]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1877402928174797686989255687384782364673482021334084537704790471108290567359175352973759974124246953688125423963332410986043275074702823932429803423195815631417164533779077743430736470666746402657421204474454838230615575680329156200391117439735609961216441321155834600269164594894580268217252076839039604292805096048200046495098382591995019465114912167270833894177650246093769843364379748416526416176470708349862057860441542631005838074911029516732799003279538363535924432470823010991423595761286825443247970625897962073670922951650569087666582419504855035338152262354657696736840222607357794511807567999515416730147546049888287939306350748694113484655547181635701318297368565650898498621323323857104874427329770737094953648959485104668060698527240281829258923796739655013832465114973919125821639534823140544847426975247230423655146639409041763302128281873946190065600736385940865554431799073003689265481756009031399508637959840380816074555926992367906770079825747062302847299880910863009840265357646798010329758324359244297895848384094019299399577638585641118823065031429895983391543996210399412135640887803320150306543557526225451773712202846767584974462931826160056063669682296385348287084460489072506787205471647215234952347980471981629963129501810314201002934366360506509440288226382531039241003899353440755269541806244878638779086930060608735075819534916537051403965205173295452655767798087278369618296313282546408136488595505452496037890252720948977259167874583461394251916948351239977622455410544049925694589485561500019230995113930767846458019766204078564948520509123922175903792901895066719931064759191532116775328800652050447137249488148285326386192309181270041448624525681878268727049946752160276813320432489937061049776036978972678617342828215828989502993216336103306399955765292771446455447172155076040750810351735649192977369961990566514363846365472963517834941329365568995246921121354160972930767263332777409120025969054787509777375090908762238102322846142625184712399298661379607166267496067987099960185640081713196393342341619410509513941724062853330909547463343647408567376620581861929910922026156061572754290538603918899964595647576167213767185544740676276988898059058551607649243943463818839486896428554333021443813080777805654432462470672323066678439274898053970767099174007467589784144251334957318736010545721020230872851709731329682846501047967671250116996702242503298848079644056952298826821352046802192396571286179151653004127405200973790542498621996909536437717642254721380136856409638404711471186836145272950463937260479727979522771169638267653743220559489859162402798634419160127442382815691433800048664623459862169821710864717186508545536611532837156278658417841309591917558725269589512064470809898238520098037418624451696966600200811806897439077559155556878441898571795065436007887952146441747936901672520)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [35450658709371907288439903110629962671202958839672284545480324088542976105,84415876716961412427884176114132703361,26947356717642970309202225171186465142460196258634587350590201461363104122,730409567400259007524362056507702311686733603296696823,994181985666939347998876320281356746811843689105663808846450128612929338169987518279164287487]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1783462905371635659228204173178963846905885192222150899275156415846147947543844908887155509192287505388218676609673788177908739164474950205488249074299725559804477780504951181899239196943746352344489878971254318876102320122922887242275006383471378075483068926461502534700445950432481022891632628713188841198653751156141690829045730592652836318010799992039513321773413299075853028148797525493923912973948584203913598620612187759805661203537501203091475464059589660563327656309369525410307519900407296980931943057949646483798388688048138304538912749497586065289524338901961081503973382958793987424914359034912796907376529930144337414993049936208668232657868789579129601265701525629868039885645203573738472316128273085884477193046040947076517795822564570986733338516070211667523898725101183064053582869294961074936586102637979358772012691059172814343336723344486871808391419156999012905585338123458786124339239669098302868395292740507654032954402769631353054930825819134420256575721423568757890954733705077303435281843813762802182930762745584638484538167557155546978975071857159629489787255726134008937532028237214691717718689639771079566190982173343800555650692490517242555160285816936262814923694377354479531292771924329436697253890806063601967543171358461684067162037868324881690076782389299891206190600251341647944884283726006416417777165744134291217014449379743883871350603984747006497597866516550286867112459172771477492212809353532517518890998688796537946676813593264584853381716237813056548798243587343728105083393663615950345576263957292594011154411724285012449241478789021457099447879481824978408076194074793738348581666119222229722784297545986373875996006631463304137950363121042901301737015713061770365779467714690392950643231888462762858361378172095594497268544285963012455797458203032748884854199885755096529050344997322848272037615917070026480877505084290070519446693715198973804961557627906685044167154492031196126761939046780106141530757056037999314099656022662063160421981622182926005649169900791023171756507006395431736496829411332860627662196442571547878828713725164311085376784331785480326861218485913648438434192439484533357731700465608085803162451290577583547840949979783581191045400411855215067933367444248838939170380344456734902542974876947167867739716153589018753645603525891479882151387205332415401703178074645457757589964749936876144322311517677360189392321445321423306308342749932937866600688225521870622794479687272418406743509997039277882039626696902322547771950298303235259892565687407879052464969202580194708949849245551347820647104259053739236242360027413628968756953582677121747862027374190129587298501705566751587453340703272596823550468246869566724183318236021432628147519800109465750239342213231462495151571932887720485613695992166368921313035513664447852)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [25475964284228668315065507451951622,49016956322962815300711050401554065069221943589750202690361875,89161324145539429629438727601037879844570093509404,730409567400259007524605475144387849841572153152953281,401546906197720363506859946256445317304971711218021984060880903109,302259201455001486794644423,280460913532275874592180990773940857872005236352186728292727164064171868216266,139949308749822101061003533833106374730795984706519,2831105750420137334521298304422361127029883378033214367480826687720680784330152923,302259201454988291581369308,2476107378319264084638681160669,6130712573030955904778440523330535531477090821151040396257,49016956322977065031019574934195255107769187523235716778613741,6130712573762063655146461628572981658435456520745512786928,121360287856746095935639547150649129095424849201011431286859167506434059456783423730801663]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 9341325577859600321135672333535646601109463199744706718134608605094717105618509485451907367068480692315067648462760814402248162031032397145332951827021205657876984134406038129036892408827500213691364370413853448420187468197561101687988663008064311012691339848838593747904836485071322609220160885374144362564031000747991778744574872633988461618391779543752066588065771569494718360697022577367813427830893494292357858772611124046628463861502398930506455776850000077371458978583196252871395509608218686469497432447171570379291869005917026996844629130999963899467742641195634307358076845525240333933735247753122758303052096537454812743366276156873297912939767546616095297663261969092547810076269892716836627985605385887780231935151179893041462941775484420894213929158765678047918733428839647064333379360042555633679191621732039770201854944548584091252999422092221642693623806936615150901605354447760447092605072630387280032399658298545176165004588184558780298869727561673110728222909517628904024600060996725748211714630623692245215500104041345612975244047853022145352143573560165515153522304590286230178423785570141447421277531385653743291169317775312706135730952935657774134735822411116537842522876294508013012098778234032715563707321424163458349788687432631931295802977247751301601482679853473968035140676812330952273580151601887185397793359082085387719543182150832236119546693067554994518795499429427888858293529831077857370618124063930249581047727190893396576597991986335646068376114193095101251916549471525135292816567075651471670491611182305104743581134182189982097487732659266584156788708664460476882699110568443554885164901073613903026440022746256341463399235227389253912417297241861958478628913104035388373804218853821550751114464147583433904980882589027929384604066712760215486701787373984821084138677350518753981961371092234405550059798358379926487134412179269450687065573630397718738260083652414673544100175651334432918211886121468492182734667790680610061586645860140592843010335411346265459164884333176672489621184439518082912292820983610949449431120240592818287381143516721323962922147518557878586598278820714375657610639856655789566703252587485111067003320601939393319858221602962569126697462148652344493199186038041795006332150724647017015986960134716632165538809725533199293337656103084065789555025609591012920664171847930966746045184801155310823639156732280639837962656572028827596712836727602097327279699288382473241841959572628576362429634522138388838447762215691441117557371668687496030112858367864186395423954982647338977818878743959789395929979155293437177211658864794266168853896798579742741055486526167913587337186523975889814558623312777312440533796650627040278619417379479425356952330948163163105105215154394043929734324074129672571964630546780441550142683733557699285118206815002868832980173420)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3109852876785516261933929290775,3112712111445290264198361233328574124921851506009762975647543603041114989148429430,85080896363033853696772495933120109740,309516889542451198296054957,220753298478579118867058829286885767451091264664529526274477696548624120339639,2476107382895281602813387758859,3109849250450833332205639359793,10883950701359793655937344677861069316963622226,3070360906481564695563203173716,10883950701359793655933716572182589125145058645,10883950701359793655943389306959142462837153110,75532071595348685872261855919916170823263249839343640532409739,626986253295702464876344002277841090312856088305533163783236541854,5983515176142921789641567808904774711147888146687036677542,302253149427737035877080487,5068871520330517992780342528942525135158824214342576264534914866535855,340167645485989207155061493649771350921886296634268862741353239400045446356410,182569493880355099348229563,213996399507530666741194172,3289495295851022298137089070102255781905377630441314581002564251082190,3464754693635054924997655131264857110077414121201412183886053038284273,413070660843945679396198008545385524665100425773726227901979745779,386678785364405477392578991253598752200614144371137309043585439470976427207149889804130215972935924061824503285112319]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 49870730374249344744080079135767376849243326040898235123026591613117451549463809431940741271281612727356962946163114000309139875097941748565271959231834008220965487869822148552190193683305957751905843810361240067668474573721591448596315844422173653961095146523222609418134290385113183732739303890251640392106430277659933183812050037409909899613685361551248518973274032534607174002842291509547304562861073682507350432485906408598276510225416589802889252310142544383083693532176111571181306957490143624353408836613081727326108911735425167660609432217509232844311556958079276050820543093955590547543096996031112054570177305427605320335415078427931884023398358467980556275050923015511723845401809596031946250062289061569603964660636284916905981340485549185076639311336160693229588009485677602665848837827725064996350034929189398682404015054827525379375632291467734452699706079828368196700238544701155616911161630873433540763215166101839390673698077377279086004707381623080534740667710076965245953474059341026838313798806066814352070803131385949673930900947052500385058414764918299608244136205138171903935419315188686832198332676657914517419873142807063381366446189349974437350133072896417102774254268193398950845409473490650261618014669403883349584488793975587335173070315858991004858828746111999990511538916784396946722575402555408662539182337703683205280872659913045374108389422284434767420989863182868848500731415706680088806691316104263846546202190309697870554294491473227734145016223308133889981001971719981226985780901343029579888212958756658142494082381093945169901303460188201667189574837702865366465719951502378564922566480261675404316898229117833353559717260745168648893185682296096272931367272149154956529299065915407263658939305398006123046933482952136609222741036138805566078494402461610382920438742838616038362410839543627495828263215768731435248654553421398037622561751865146336440598994970983518527130122327039900540551098056487891981668671217514622862751116458006659547035905167517996322905222756042840934514419286586298725777727438606672810211059360916801869797574091183587020643325456298864253574521250289041081658325486982432649917769174725380614644804825038729404748590505582272512097263640045724542974595271187962136067136784537456072557960811383661257207431689944249552294118855701252128521560399472005718971236561150487395907418447980191761862135217245532160009359756096881693559768590113015051788169694882356450204028987767923752168150952783442151636326379596559405730669586347629907634428643995370334697171465000422114143090081333727555676601795806653524171650304052185174089177083187293197138366910572522092537581388389923933351304951696757366767424343490703846649844470468206191329832012694562400145952670404418565036717504234674775029885168071647226369333141696378322289603410958591462055735647587492059426562574145)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [49016956322975603529382244031033573372381716969308308605165158,401546906345013538075009269423216857482953183678761705273052552858,769330087110343657785284128550719520162596092570951324,3109852876785516261934466260637,769330087110343657785284069118716859203817273297919646,23071490688882663343228354959613497654874170518871958299744788816199854442286087593650,5983515176142921789640903194906882253210859712036654210785,41524276417172331773015938285139510336587490520924257392690719321479896832,286549955481165002611777320,769330087110343681711550510026440731455358739487317924,769330087110343657785284069118716859203817270882000823,2416681420731043986461926252473,954245009922278291386147213972548353177545146148403964636730516510859887849435265147009993798412151644159]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 382802566696221269159658492114004631120127537416119013402754770451751895659551332177164580840775673867293586739026521684569997834104846507271809114213453172993417628309909605017034168934260041896467920488447655584840178191115636819240140177960820537692342802509619263765536698165450211967928347426643547390827255510835963632003135901740810595265478147585794904761147497686750403722029009075075725921822683231980705284509256720851070348140493503983039934209647220926724302541910205513212889740543428658278869366297222073611933282104810283188686725632281783202853151011292045248310326551558246239428565468694472889470115920934117628380580467766446480003853012298155094324728193020296711866227416787350026878874195139639988573198880056850678956504253194832705339470589218212734309100655077832444459974071406345812777183774930160875607624484589759277896442169255166148154783314956982876331351515007173767899623726976216687240516572612229540676468884783173038282597739637883256499193067327171104717643995804945714476758503858934144452775941338496532462978297418365722811023172626112348399844667792673458289235965926557554987568463752889392330405052999760188825768338564336372091239805748422057004608916285520207339057310739764306082996962896723888001698186889164718026441013414824165401630320429040886882545024127581414217620935289629243889357599679136107815873638386792257195283048135193196593660921177783391708177125851724783503879403627449590328389832015189926373896057217779712120760010300270280332460118904676723475904070480738625853036882919976036240678375644799253804638507019125345041901603006087239740398149004960193174469098506240393071803153527820456991689671840323266085889727643895273365225098250149214454421503643597581196716153012080705572789046168494634309183272267116103780878893315003161207475839443155695543741532279647565998912676510253750957313542772790413130084122247932066725281929345644881933686964666795885755792323810586078262300257552800309101620433591792372252309103878813077635828947765700704503669183853406579090587131172658676720712246745492771069309992888960117060857521583077880138928666146811337132239143318403922189000455591000088406298534103298136654434732276324430314844375547520616957221651749372155877029284768429530091232699280264131994861102144988210428772354662093794907382681685174835265466274738739538869356906176002152202580125290622230245813774464438603377354610260351038094763667895189136016453629939691061832136295133201978240934395776626301965354191801214820593027127388989433383697310099048639673639858495474158225650242624925742223685920963963946810599051583213022991949625824465323179070725983161889468498683829374952007720547054249946799824325673342417924396522465207578260252132714564192615354047078648616)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [26947356717651206774000231634955803244297820101098163975920557436942868513,93912364149211872288242684218593366602028474622018,76536407873010554794475586215556773719831064782419291355930704,10883950701359793655933717310106415070733853040,89161324145539429629468440581160587836734611317105,579266621133387489653849863310588931799181580421861194035775857010,75532071595348685872261855919916210440972612650043197262586227,628631757853023670918498971461063785071623205277672684413955006836,506864420611254423799031219280724209049561581897329761704890786165,89161324145539429629409006159319770192370142732662,89161324145539429629428824080723596817778827256183,89161324145539429629428824080723596802383248548216,89161324145539429629428824080723596802374658613625,75532071595348685872261855919916210440972612722127179579580794,89161324145539429629409006159319770183571902226811,89161324145539429629409006159319770183573512839548,579266621133387489653849863310588931799181580421861194048660758909,64283505285535753943468121273041225053673747848186504628068737,64283505285535753943468121273041225053673747848168912442024323,579266621133387489653849863310588931799181580126641213670199058820,57052284086370297703529291857505993342327818332392527609094533,730410663883631082353181893809115086298843239293051270,64283505285535753943468121273041225053673747848186508923036040,89161324145539429629409012204391752259457963188617,89161324145539429629409012204391752259466553123210,89161324145539429629409006159319896299743893971339,516737447955181660051961039823909252803935703072936279374700667276,9318303298032004517826274124871115545646419756339633774991,7699988006877625883399859582981610486057276615353772728721,559520566445533017147990233122559425209009134320583366721391223186,628631757853023670918498971461063785012198455286295955435493974419,61873098219147268530155178134529481149893394728471125608554900,76737275128542928578918331477099478469896479954081804282945942,401546906197711382943469575382583208809641503284369460064374677913,526610475299108896304890849468753715639695342372343874500237517210,506864420611254423799031219278065509579891630324090733579725627804,1137488195560547426492465103133680506530793124690583967,63078301752341511236811650369129547461417932504020536277983648,5082351493664093312677675768849869978774489972362235862763082018120099,5983515176144705860159778280183977558166040884522685227428,5983515176144705860159778280183977558166148984107881652645,421298183630551724589015012041292305202267502229106688189063422374,89161324145539429629409006159319770183563043856807,516737447955181660051961034373409612609795299958163528683455701416,516737447955181664436555290910358898282941734462323384332051210666,618758730509117409041031213356711232420324309045630277572862337451,9318303298032004517826274124871115545646419756335607243181,4233113173648848159145664838237464598969841317050637292695999878980014,5983515176144705860159778280183977558166148984110029136303,75532071595348685872261855919916170823263249839411811327074736,526610475299108896304890849468753715639695341486882148966011429299,41525220035056959478126362577326457237256179715889915827403713180202885557,341072160674291566555858113327779038982118375049836962670698207795165214466486,1897358342810500457260593040756180247833341734043984190061732303963500178125545911,401546906197711382943692582834568515070777097538904496777515164088,7724507935531480105133593135416015432995122393720235680185,526610475299108896304890849468753715639695342372181744914457878971,345593963674333170717931921926192156342158837559751535560708571893336483226044,51428000943439378876346890147282193401566954312823709576913342,2416739457730827779128292958656,89161324145539429629409006159319770192359942185440,5983515176142921789641567808904774711147888078515705143804,11419277491106777867689944841206182661902524927]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 5206608989517728817252897406658422482008454684789220684709721351968328510914204776128797210124048304623856584187326510131696420512487979025672843015136470956546890689919088818441110950104763418421282543143932820723177683463596945700981750132685218897438571558979998401509242274403155656732479944094460810205661006517113807259604672144923224121493154442365734204122268041103004599599513171631831432947852611148625980689034381325333400993837385735937599340697514400151426555765471536810092998340578005759153085241096941840494546236796925318213393233652736543502247253622689631089521475388446426677527912901893295612448647443424791392387302414786637861395903825522249809765440567689505365277988954025593669201165930837039422915652938505426696952306385728500287630925075502398001242392244383377697080504352999492713507868336086038310397219164696057409133800274053408923705306758471096744730234113625290467876395020966883979446831076045978679962246980339920451488771771904116858568776299885619357814090731405858574488555362124462362545409609524714804554665925180119237606606224925559673499637698000653068195374731605130873170858752676977581493530474806940242812867117725091675189098833693125652911439805281149846997965810165824421998123024658100762922285677234040608206852114335518377680761611241614856231080595149623829847575422076134718356091502752431206968307070561489111460181550248617071597641941349841849335956303084715804597802170390723935771668952985027009453851331540478598351430848065214882510305587441873057658718990771311593748259360171267079317281228961769006252793597525894412977072803295357318905546288089701992499495949691787377493799929825328316251713734332516558301068549736610605976790491906275453665373222448757279787332940106739170686365057768844196596429651945483927971670720894101196613405749253162530994195283902230712537164974404340566553034619285799824051362477554882191527239323267685882575217051332723168752949846039217477379631010185135255353845705900331690122724547140073636079173228669555422947820352406831791110919737272773244772261439840234159765212899234242613302537767895171209761845426604623448685517122881788635224091762181891405945324905497220092389779166793086842009853667438758009644562028978929873922768455532861670880972769324676274723402277359679889832485146944611198294101241084607568099941419621836306005506969865543429305780932627100061399034542080189820811666158799287510375274216675267663193611180652698118687207762343978917082661524072029556578564424981134314919250663142842166061538901555827537992806929435968816253969843011683100801264215758036785164980826269270630252025206996234950144030313754012207833013168294099500400050290685485659146019038343567534624476194915440965801486496955808621180488562072224366811603380653757428718855698428547790040678445410307417444463421266395769796068501460890624840926514698453491091696042533055654583653873591313299778620586050699009747650003120710102610496388891912719636995004911585814016695011832713118220384495451764887787708)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [459633710785060,5983515176144750652210296931125990871770339642598411395621,5983515176144750652220930755092270198753570099080654152230,5983515176144750554208975257895713394318452702249166496295,9220223583416587630891339833974141946199199241853949895210,9220223583416587630891339833974141946199127157863042966059,76737275128542928578918331477099478469896332217986433881661996,61873098219147268530155178134529481149889115029796228636271149,61873098219147268530155178134529481149889115029765440431350319,302259497341730125392994864,302259497017435767850230321,229723652692652838015033906,9220223583416587630891339833974141946199199241845359960627,61873098219147268530155178134529481149889115029796226756928053,63078301752341511236811649703785353101781652826935250498970169,63078301752341511236811649703785353101781209942930302698349115,63078301752341511236811649703785353101781652826935253988729404,7699988006877625883399859582981610486057330667344856998465,2416686261895405459885574742594,5983515176145598113194283542750318507798903412505457910339,6155232501684809914174646266481064627544588142258875720263,6277832144954081022843313947523450947627405582839749468745,730409567400259007524118578457147556839369493040783946,34681896691124915364427,559520566445533017147990233119900725739382704519590333007149032012,559520566445533017147990233119900725739382704519590302220823454285,559520566445533017147990233119900725739382704519590333017618309710,516737447955181675397817570895454666215281168383864302237276627536,516737447955181660051961034373409612609795299958307654870405931601,68300850396183229632323026503894131559982649983976789322424914,730409567400259007524199797230873098323418992979403350,5983515176144170707610559331504284692476960259837824787032,5983572049020357809440839582188181900672875600187447239257,63078301752341513110085152697199046020081474956332052897522267,222460947144871453495026269,63078301752341511236811649703785353101781652826941848105706078,379620269830417386161758815,516737447955181660051961067046498606479012779700074923159806992993,63078301752341511236811649703785353101781652826941847568736866,9220223588897575914922323719440264073366807205195245609574,401546906197711382943692582834568515041050818789368835935763882600,3109936301521596900923434525289,516737447955181660051961067046498606479012779700020875562473939562,508509925364759026602835305688401576584527975937147240545862476395,2535513995014723259655119069804,3070237592653150582284733637229,2535552680640950998165506450030,3289472255571651649074729638613454377094206357116999397801410757059189,89161324145539429629409006159319770183563043857014,4152233333647396239761663748325912654478472235614951199399925452104312,1393952112677739366869100441164483960562297,5068871521134183356922276691810893195710312445908366350627591546659450,51428000943439378876423140646808864464959915377915964118983293,63078301752341511236811649703785353101781652826935251035939454,892812569174656,58145434444992562619009,58735730255351268270722,59326026065709973922435,59326638665224956568196,107117273733,108191343238,3991254102435333423181805806216,3832797777406804747994717905546,864225266852492,475121130313705348586365582,58293620997097221677711,109265085072,4090301396164705704361229640338,748377999994423353410988281963963313695284582939550355,49016956322962815300743723490547914433722023309618160721650331,618761141553704935682007545069421901983671649184724623049769280157,346498589614152392758997825099749786383207946046370956486708083958277053801120,34346541096353762692822050524684663328249323058811383350579899450105193123,231611126074002730112663967800445785611635523061471981019781831203467108999844,89161324145539429629409006159319770192362358104891,730409567400259007524118578457147557415834637216703487]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 645416328835963980668323454095716029616302360372521526140883461548150049735128533329243108728624345537781741021146994930066383667960124973304016110616983513427049069222530229522372541285689024450021578126372877599750265876721632551663267981006380847716200947061678188249901316371636201427503924941406300855137216554529243649298627629462808557998726575717290045771244667240270945538687236130802116881325482115911490957576888716670018039429329091774768193193294974754303809537480377009182293461331680812805282160789541504750200089876486777165673446963493042474753750459134273012628711664352761700830500266288382474573406061766976485749579801184891143648679891721486639392497975965348305919933701021666888786607518598808407794040490453775581184018435587677117435177544427763011253896947358377269413234794222539607764846447744206731558916734790732681358792640938339604799949867020570617641843039608635596654040748218338509814229999253428966286847609359128253555643431643200989750584334995389235939940776580693986486189112506413912553562315921365566694322064670890857116674133698817214737607429830708879939634525853775264621200536058436573814293763428932821422121204062847442726143265895462066187870399342757358221629630763109839750662918252694220739130210834419009588440446515263353985587176883877352131918359822090669424733113996020585240609989203992769226287443670481167429980211898152697870364792891265868071560758067509032412278881310610635270274581364459799048915500997272346141288037174387802008712164512200903681400479025613630781839861732768326543677432218151137771532697153113865950911983726516811278401409108036604313002135376808794726478603733613357529124632021050379759094440928497924686464285339880856564035602523223600368237155343288860192707588994971993506766697035288052121140044363730851232047575529124801777373987028213711694034613484489009484392174588095142575832871268637107143910608344933413668868027685794687876459835351179883689496557125977848891588343788003860823130501845012525743238060000577179285571166193487192217041683449764908343330906648810659927417618242777003860170846260384546616650431959306420747113672154532647828383729821706970150056122566709401058537568096846174095245695690315944599353112995096112870932482697289046030026230834778886793123163302393832845186671228758479359977426367586582569814672074688262230026810086609389148349096009547908623067365780741321803658383540483309461195678310165614726838865274761601556760018468408912611387309091395906354120906680784533411629006729324814865346218807210252766459287883662121850890237176768523127515268496638570251225919210910865155283758403094261534368055697754866459523237380566394197081904409417627853800576005505282032330089739541633300727753170272451309876758732183824464871290822426255052369666765016978953398759875010295184019289163732742098108666791060519283597377979242746826262546947973286774418904188910790869333901441447593393053535325921161933705779066022791081106378539119229720019250080585644164633453880264626107166895958567132035046333568550982277808431384842583514113488611699471106488583975855621050624366903946143851470136579697165237)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [10883950701359793655933716572182589134808736769,42076335202290848499851346100703918610691446803928218691082792029706445838,2416739460830547430605557752847,51428000931463831739132427858112110162963706534643021336470544,20284727257123847419544352668967953,421298183630551724587944576271763241028801171720248418284191278102,26947356717642970309217192044168164567313912809796508630929377284458472480,42076335202290849946640884986320776168437585885647035523082558964765746224,220752746231028305175582500576463212968251593344708287266577086673422614717499,49016956322962815300738278972677179418306166521935510314411070,49016956322977795781838239720796881007172854707747075298092105,89161324145539429629409006159319770183563043857505,3289472255571651649074364263171452549486509577542250649897178896458909,5675470320341407513873606847931114201330976198370552480545092603405612,6277832144954081022843313947523450947627405593837281666357,5983515176144750461650175341430260629602676255439146902871,730409567400259007524118578457147556821339700563207514,4233113173648848263906834067972511153800229010297227146747901169821025,401550924180546726160426732273949148399167789368549051489149969765,730409567400259007524605445422946131731847360470246908,343784712280000106369642158479308739029086349648206522289003887730872999142911]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2877165634902155126926729531780001490602570431071677446516207181431701360277716595051205151954753119104416825662750169692507102278035115473725237393754862569661096357266731334766125766923771907024426012705758793590218915135575373721265242725758993931282079095690502983325658605251041329654603839326807829135608606932450125380002967571359553004041396880849398103582910754497117507318476794258161208343309235126205408043349667974883476814734964631120239030265498892057361093965019537305801459761070482654176165286772761857207899438552548435495434820138487363989785966078787257116050874027978750950722965654319033351424721761548660218761686471717733953066508009572007004082597668116215637639032690426917245781207974646982567860181360917482382700949054423265413511382808831571797137554966716500851490803121294624292235383154634890777153002982836282181488903771439891578185150719403147611923217425825505807336031412169377381418296729680532112380870494072409705947911866899466731357127522925844912737656608622715375268472879864814872186278362836028057974010621037623436195159614101713473103180293990730132681934244837259503601348431304974422245903414098758673711013155048087783674807972037508120585115266603256281151078408607267611313249306625278106713567281674913563251483288726447371953640050260479725420157357956406049971176950874432972650253780923344785299954854077906126866409983538559325205532580171585383364284391695938138089145835460689881595488968034380971153415239303854635402674607421718976503738987131452301089023854232559898027929378409326633361846094700229563511265701904656060048044225072983410176780123698095658588614044685193852100635063211224800597117505652948815006405152416245528554840465511943733057859170862864273437881756659827722966761858403007268787405128330163184738576875383744498362926677309884543615866919547457069036892211428938349770063869561375338411821702943744871248218603929013877080982945476494603666672471314282252669265206438543788281907237314236965864086890801335891235918672981550367479884369835416498057198963749098485425920018068332187691209730728642949678139678963084424499630732098548110100136993057915394354538916573343853714368926641197298817273870742606226672611023607300227909526183970924977350991606968052916269552250954340609711807208540097341629750973935418358781025134254896815723510445939253756632396357635979278860204120629394913607220543019432994198505549219547778692167419117057884741041633126238985811220161628753595570600978684659431018100768785897837263939617798583027095160778506115106347557125391344319274304510471952149651744103557038464917024404553816912538543162882269978846773631456984368890538790919063047853481119740818836882803094522234702057824751201236656537507229816803419135658477403140856779158951831061691137638523300954388474604921945102561971773807316162328694577121285209604746671893737431288645424184417992868239504)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [89161324145539429629409006159319770119791369446935,5136271386998394592267009799034798275863234292038144995163104479209002,5983515176144482852707792973952562200983296388704112666403,9087599114311101097405150842480437,5149751360331969912164343574203588015107201052915079901671560410228537,9318303298032004517826274124871115545646419756328896358202,63078301752341511236811649703785353101781652826928655039915906,15254204378746530808671068377507719,89161324145539429629468438161980728971169551542198,4192673253648122199453664270978222166544464206418396970886662879897535,9220223583416587630891339833914717196207065824565543233494,3289472255571651649072536984695035809309795190311673788039543844169711,5068871520330517992780342305935073149852592797775729722561937030440959]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1994559767160898173122854585699322356458436613736142905718062726042196850557571654061648385506217462923665799531055881380160286980832970023692056422153155233807617203955075857232684781423774643390916940083668153165357406935206903746728965985308632051003610915422792985578120648285576589473691124468178925352337552662758508120178669197018896181236738110079724282944758986107099531026228122071271637096114235561861803665036855287490707327897622838885710419730660293381077251031016211746346149977159153235352005168255982861987890289771894320047292935340797734010910544810387930776612541823030464836135071424268310565711155062975313887458909494352254038226535858773617457175217270751864140924845784001221422415924269892209112349102104981200565339410459694982683332821795897652969155342750508284387472230674115756571748275574264544877604501017764390800748812525479409716231264525945996582555776462042192138542479834068372883464086558619991271400598132741308154476749264846699111373061219063441472137293903307920700181857824891334338689887564969773557789800928547329584133039631046426381072983071771943438973138843646172434127972278405501062987159035335944401400068458236843768956447548549043878932331554009815890612785978946073885921627755949733490167430864950288410438594268662955302539516764709928492482737410120099756207744091616697135332584952698063427738537633428631510052247547265763479692430379272560840131011567038920990283198025338123722376659803682776303589438488138919654775809401806313029328167494623964239183804205387945885080701039900796400347006938987444968067142439119098188558748878315174914867079532832045205259087817686900908066137382029032135807484334078914906508814634905102867142993445584652557063403792826157084066452562324698508855203523317243235013856452769842795524203268730735885874488129643007824373525592157309005124610690023521292899755119984978406744783203831529840201839131551751235093803548434261315712289420689814356920907644162591677343969786772774782467704254622518012310705984551278811624586122582753025938534250915519317922603638857212545326920903915973409579422466322879257347348572492543411086253201717439211214510268651100248401538106443634876563288253803057301226034415598113253642707586714378452630421399157939097351635965710107093756641829925474363446835474152039159610258326830574387716868686839896099783796060794534001502406170310149548625746421946485897563185683483054945461495064148043232998018426192079054002785052495210265422846898613283993020015562270414219285831216328518006124901469242698728376729676088500205579896781303917393794179332549769970867502911815518442351470658837886853266592947131136475205946923801626066520063764708426259409023330133616848514338847038999567956401000258994111030697665901184238590148786104487967879128592631105688060951124281289265935791475256360946898300)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [49016956340944035409547029294274778655754121868355463816341528,5983515176144482852707793379689889584951633269373885409306,6277832144954081322320377106097866477522108395749297285153,49016956322962815300738278972677179418306166702130074018048038,618758730509096434665569150920536467052926991644802057906749892721,20284727257123404697686583639730313,10883950701359793655933716572182589122729142482,9220223583416900173441040714930158043098038103705801124054,748377999637567872097690437904740657345158394139306202,5983515176145598085971694189025712948382259008773737605341,751371154990821522726397249326301834417063983282317659,5983515176142921789641567808904774711147293592372191881640,4246603025232512392133408919244954659758817916169405701619875310397869,5983557083243591317768393138814817784213431298165029398961,5983515176142921789641567808904774711147293592372460317174,1897363773435836896656943989682622975359419603191049353698092109247638639817452031]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 72352211053185271629301806404272797494829209732332755787539218332193107514759802142982408443640330088901281760414910336254320091878308681851833130976553935606361427303201983508520904891942025898825485739728749584784431731161515850066751348006163102662587156709713855477721178393687158876973101231090951169676466672879017273224156195247561336301395664165734411080405809646891624675075466878367968959060549824368738577238743174634485668114224858375944690255119344099922443697885572672794854765719197577144940749558415374162680624972359929965615201375543446131504262775622700324426559146121647032273624330281451001640423220233535557256780800398431112960288247458139191321163507647951234391970022017984400947838554714452234141437686304828926107743926103676221498900185994693628356821578067163697837409419368195201859755509915629311064838602821005855608014866272425724064931451509534870765956978446440991757684629904478874470862754314687816273170043249864159402390371108845118082879570542361110804558880011977066158993551493941257767363435182028869068181346932817583488729428320249421536844727165313970739779504487841047028308017054168471500090686579833167483210187707625718639082047032707404720477342852226728702059481421698397742432520745565313200192409269646456769295327878617046470412918695785981045807106405435772046771421658779175514153760206576100393728019772298582171009030060010231702427111059147544887184517577380241433249364527362273468634075263587928955664693361696371617835065971315670014733839654945289626728743746988446016548367082947450472448091696166823230949750284305421243215065253886486437884573975647117334180166667519106318097656152506492366633812395378269415736592451571041721004402789770587593620085091160876752241596144262135852207377895718224398136415431575924314982295749770689789647079650759096729065262906326098425735184517343838978706873779422650537500303596464055639681792980335016180892319550921764518710552645211009114780190725390332811934573961750981618337204221478404329316085087936969935830926133168766015758972494844477807869594284573524595666079244214030613804653849377918696172288885035131125791905022263442383595396878066424390395951320164426785891246971735329689298426115650425787543239191555476140589201409380854339606198381703989292264379132691703383454837967230007999021084104901146595094540597239244635816304698523549023845083806734362487542053890832892853340190426988372005910014506605011578049584020938667247361084559931331035742263421342539468844877852177976814569263965930448934028032548853144155910146034186491186094600774213400140138768180252124182218630322083154234457108589756274863855936832170097143770156212113445226598977479985312903325579272675876651570734201621241995445522515428447303688094945526127267708442316217503834475921940833864429950994216087994078376307557860)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5068891271607950833128564251987688773506472431945720825238725413759575,3451274723917286546717047836145910085036569572559189745767237425228421,10883950701359793655933716572182589124608191194,421298183630551722396405744121761437926475681662319776119070321373,7552868434954500552997458268375180804429823612035672238834,3289501879074455116159519526138117563588329644147218685648853256825609,89161324145539429629468438161980728971172235897840,340167534977125033778670073366188715437593666759680718864998218056778212371455]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1617690827322283103771841816006359827949466888124768400417434490360831153584015012921012639403864339084533890653594162904577703163044172320977887629191338325299411289470518896946364617150094911548388068457998135609467975263667873423814049377376654392963602776002998549969810196878001984206029911429903981873966138115244344290486180488241073871789764990887050252035473415579948149193288834234270980972696672196726060633813741580280268658877194641733859930895986007614651028010220193075657366216727244130801469761533441174377502823846738548508764763398205393673359385656689760111204457381890649829520965381311447890663506005765153542180496316545908288399234756498498988878632948585705140093959778758475026868792047622278879871655162398392394241847085951170273763339884249962185271637205385587657282643721850271095334603840097270307746066504161229581452745559314135558513064600316915775373204407311529259056615704982957486596156411245112513736561732507486490857995941390173432876777075986859257672867422821722970349050733395524681193005478777385510859924916860881649869902972135089353852778165795718120334872342317769916946624303312611146460721444261051591505292198027815447555043067427588573221611603402438040015145928823860057889014308766096004991017205416602517631865418251452381891021275740867005776174765766412274051468825004582240065560272506044914397045798055499812174344956312650320570068011475102829733445737763077865905444057653805630810453201341420709931957513312314365691132526107804515786113235013037209606321287005797504318150766521563508847326525023932959532618431960116214642075515968718188125781100789760991432037527208723079101843007563596725679265269777939128164825512562586922865024942391898060472262599907404417530111030069754339873006194372269218740506661421849303836010190125659146883105455367642519933162907899110197436636006217712206945852348395176852884187617217252045287730841737907372560847555504330656671945977003613770769841157636692096937848264905692382004850325154799888295144751155885067839598054751830313326404989683282885312198703023701322286909204632526933408022586205852294283026206159976818012264751326600052046619708211798976487004236652009326410629210936325996671081081339183220684486433573423698189285856485134203519039002452379019948536109265748852384618958648543824781687741751557572182406832598228597206277670645005943686005401579566333801208329955747004449376335885785559871877256305082829570571896891161163192811676373557265893229294683666561210311270383265383232631905757672937892256713308855298690714950685028506821785087284856192162438082153637975023939090896822019711776302875245543408439933793410833852266814794124460995179017449153166911897053901911439493582634447923354111564843342944721979665693184573454332224803215786899950365172934405994387917177464793)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [1328607263349584186515346261252757460544931]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 420 s46 27648 (Replay.Compact.unpack 420 27648 59193955872374678250802479697375503037972079983139112650387218522032437975356814915245419642951052929343766440949796233719426737712284384200946594199894987380089608716032915717290569108197211931014294724703416148155511940633390905564458930669095085617332295496055092624940672091717985159547875109524605216469922723440933461267148884095695344743924684947434539212417795906659579081704394443130667708373125138764691290941559230622527791727292665213734747337673174702161262845036722716893703633630545760213664689587793026195683592212670711580083452369318109425619660755411577260752544739507988179544198659173091289799431436209104628555484051906255482775770561835763221879589349234324979570409288659292696391939979426805103146092523654907529403724049712904088766157310320626186187822196836460338806857883548609227828447438130026538341613933243230789898042234221721070955463330964790914978821091403423022823025948000986817540656196733386667854500663331344037030835034999813616999326455767976151031182712120686333280713515638158769276354636927542744098985828667248802568176299180308863389601576025963797576411962555713446132323119616374526236195970726510936740204975037259340277652866247027152619289616201443340095792222392015641227350468023191264889841538737330237571239070399766072953809333445254289639572411379491854485260804618449118054036778839481503756384605582204171250566834499926890823163621215274365411963648532188511861459137947181515334099771461753815797665649941653234654664756361963559512618108601722857699469451109650745639818017127538707697911705989153184288216051292228534138571361585549806072772309210600729677141724374037282483231584173789381286589416303058624748767572817450755327002373096416942946846096658190846159816281652476000464417099546008721775059605572721066499213386007964187239095646743665392193527292823247048746042511163904038819262836214544839667274818570244631566108604686982608186359592105298716666436081046152464410378758165154689449365021727123689675737149900774944935610898742626287501952911966100776904633996125422752558906266619070157255604445905633524933180016828784872601107095233820540771009375116646145312608151277740940572756123062129089037816735461765638942494157865939054237544749119870408742630160817380389879918095948154690607808627355624520987118751171281772)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 28269553459348820504882712846605805981084345649420733183800770987684790272 := by
  have h := step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))) 28067
  rw [show get s47 28067 = 28269553459348820504882712846605805981084345649420733183800770987684790272 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have bit4 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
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
  have choices : ∀ i : Nat, (28269553459348820504882712846605805981084345649420733183800770987684790272 : Nat).testBit i → i=29 ∨ i=100 ∨ i=109 ∨ i=112 ∨ i=121 ∨ i=147 ∨ i=149 ∨ i=210 ∨ i=218 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553459348820504882712846605805981084345649420733183800770987684790272 : Nat) < 2^k := lt_of_lt_of_le (show (28269553459348820504882712846605805981084345649420733183800770987684790272 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553459348820504882712846605805981084345649420733183800770987684790272 : Nat).testBit i.val → i.val=29 ∨ i.val=100 ∨ i.val=109 ∨ i.val=112 ∨ i.val=121 ∨ i.val=147 ∨ i.val=149 ∨ i.val=210 ∨ i.val=218 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
